import Std
import LdltBym

/-!
# Rust/Lean conformance oracle for `ldlt-bym`

Emits a deterministic report covering:
1. seeded LCG outputs,
2. full-state scripted traces over the built-in demo level and custom ASCII
   fixtures (movement, jumps, waits, blocking, crumbs/cheese, win/loss,
   power-ups, timers, all creature kinds, friendly rules, reset),
3. seed-independence of game logic (the game RNG is stored but unused),
4. bounded exhaustive action-sequence walks (all 11 actions, depth 3) on three
   compact fixtures with FNV-1a digests.

`rust_conformance` produces the same report directly from the Rust crate;
`check_conformance.sh` diffs the two outputs.
-/

open LdltBym

namespace BymConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def dirStr : Dir → String
  | .Up => "up"
  | .Down => "down"
  | .Left => "left"
  | .Right => "right"
  | .None => "none"

def kindStr : CreatureKind → String
  | .Cat => "cat"
  | .Dog => "dog"
  | .Squirrel => "squirrel"
  | .Snake => "snake"
  | .Hawk => "hawk"
  | .Owl => "owl"

def statusStr : Status → String
  | .Playing => "playing"
  | .Won => "won"
  | .GameOver => "gameover"

def cellCode : Cell → String
  | .Wall => "0"
  | .Empty => "1"
  | .Crumb => "2"
  | .Cheese => "3"
  | .Shield => "4"
  | .Speed => "5"
  | .Boots => "6"

def actionStr : Action → String
  | .Move d => s!"move:{dirStr d}"
  | .Jump d => s!"jump:{dirStr d}"
  | .Wait => "wait"

def posStr (p : Pos) : String := s!"{p.r},{p.c}"

def eventStr : Event → String
  | .Moved to => s!"Moved({posStr to})"
  | .Jumped to => s!"Jumped({posStr to})"
  | .Blocked => "Blocked"
  | .AteCrumb pos score => s!"AteCrumb({posStr pos},{score})"
  | .AteCheese pos => s!"AteCheese({posStr pos})"
  | .GotShield pos => s!"GotShield({posStr pos})"
  | .GotSpeed pos => s!"GotSpeed({posStr pos})"
  | .GotBoots pos => s!"GotBoots({posStr pos})"
  | .BitCat kind pos => s!"BitCat({kindStr kind},{posStr pos})"
  | .HitBy kind pos => s!"HitBy({kindStr kind},{posStr pos})"
  | .ShieldAbsorbed kind pos => s!"ShieldAbsorbed({kindStr kind},{posStr pos})"
  | .FriendNudge kind pos => s!"FriendNudge({kindStr kind},{posStr pos})"
  | .LifeLost lives => s!"LifeLost({lives})"
  | .LevelCleared => "LevelCleared"
  | .GameOver => "GameOver"
  | .Nothing => "Nothing"

def eventsStr (es : List Event) : String :=
  "[" ++ String.intercalate "," (es.map eventStr) ++ "]"

def creatureStr (g : Game) (c : Creature) : String :=
  s!"{kindStr c.kind}@{posStr c.pos};home={posStr c.home};dir={dirStr c.dir};sc={c.scared};rs={c.respawn};tm={c.timer};alive={boolStr c.alive};fr={boolStr (g.isFriendly c)}"

def creaturesStr (g : Game) : String :=
  "[" ++ String.intercalate "|" (g.creatures.map (creatureStr g)) ++ "]"

def cellsStr (g : Game) : String :=
  String.join ((List.range ROWS).flatMap (fun r =>
    (List.range COLS).map (fun c => cellCode (g.cellAt ⟨r, c⟩))))

def stateKey (g : Game) : String :=
  s!"tick={g.tick}|status={statusStr g.status}|score={g.score}|lives={g.lives}|crumbs={g.crumbsRemaining}|bb={g.biteBackTicks}|sh={g.shieldTicks}|sp={g.speedTicks}|bc={g.bootsCharges}|bcd={g.bootsCooldown}|mouse={posStr g.mouse}|mh={posStr g.mouseHome}|md={dirStr g.mouseDir}|la={actionStr g.lastAction}|cc={g.creatureCount}|creatures={creaturesStr g}|cells={cellsStr g}|events={eventsStr g.events}"

/-! ## FNV-1a 64-bit digest -/

def fnvInit : UInt64 := 0xcbf29ce484222325

def fnvStep (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * 0x100000001b3

def fnvString (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl fnvStep h

def fnvLine (h : UInt64) (s : String) : UInt64 :=
  fnvString (fnvString h s) "\n"

def digestLines (lines : List String) : UInt64 :=
  lines.foldl fnvLine fnvInit

/-! ## RNG vectors -/

def rngSeeds : List Nat := [0, 1, 42, 0xC0FFEE, 0xDEADBEEF, 0xFFFFFFFF]

def rngLine (seedNat : Nat) : String :=
  let seed : UInt32 := UInt32.ofNat seedNat
  let r0 := Rng.new seed
  let (r1, u0) := r0.nextU32
  let (r2, u1) := r1.nextU32
  let (r3, r7) := r2.nextRange 7
  let (r4, r0v) := r3.nextRange 0
  let (r5, u2) := r4.nextU32
  let (_r6, r100) := r5.nextRange 100
  s!"rng seed={seedNat}|u0={u0.toNat}|u1={u1.toNat}|r7={r7.toNat}|r0={r0v.toNat}|u2={u2.toNat}|r100={r100.toNat}"

/-! ## ASCII fixtures -/

def WALL_ROW : String := "###################"

def oneRowMap (row : String) : List String :=
  WALL_ROW :: row :: List.replicate 13 WALL_ROW

def map2 (row1 row2 : String) : List String :=
  WALL_ROW :: row1 :: List.replicate 8 WALL_ROW ++
    [row2] ++ List.replicate 4 WALL_ROW

def openMap : List String :=
  [WALL_ROW, "#M................#"] ++
    List.replicate 12 "#.................#" ++ [WALL_ROW]

def mR : Action := .Move .Right
def mL : Action := .Move .Left
def mU : Action := .Move .Up
def mD : Action := .Move .Down
def mN : Action := .Move .None
def jR : Action := .Jump .Right
def jL : Action := .Jump .Left
def jU : Action := .Jump .Up
def jD : Action := .Jump .Down
def jN : Action := .Jump .None
def w : Action := .Wait

def repeatActions (pattern : List Action) (n : Nat) : List Action :=
  (List.range n).flatMap (fun _ => pattern)

structure Fixture where
  name : String
  map : List String
  actions : List Action

def demoPattern : List Action :=
  [mR, mR, mD, mD, mR, w, jR, mL, mU, mD, mL, w, jU, mR, mL, mD, mU, mR, w, w]

def openPattern : List Action :=
  [mR, mD, mL, mU, w, mR, mR, jR, mD, w, mL, mU, jU, mN, jN, w]

def fixtureList : List Fixture :=
  [ { name := "demo", map := Game.DEMO_LEVEL.map,
      actions := repeatActions demoPattern 8 },
    { name := "open", map := openMap, actions := repeatActions openPattern 6 },
    { name := "wall_blocked", map := oneRowMap "#M#...............#",
      actions := [mR, mR, mU, jR, w, mL, mD, mR] },
    { name := "crumb_win", map := oneRowMap "#M.################",
      actions := [mR, mR, w, jR, mR, w, mN, jN, w] },
    { name := "crumbs_partial", map := oneRowMap "#M..###############",
      actions := [mR, mD, mL, mR, mR, w, jR, mR, w] },
    { name := "cat_lives", map := oneRowMap "#M.C..............#",
      actions := [mR, mR, mR, mR, w, mR, mL, w, mR] },
    { name := "cheese_bite", map := map2 "#M.oC##############" "#.#################",
      actions := [mR, mR] ++ repeatActions [w] 25 ++ [mR, mL, mR, w, w] },
    { name := "shield_absorb", map := oneRowMap "#MS.C##############",
      actions := [mR, mR, w, w, mR, w, mL, mL, w] },
    { name := "shield_timer", map := oneRowMap "#MS              .#",
      actions := [mR] ++ repeatActions [w] 55 ++ [mR, w] },
    { name := "speed_timer", map := oneRowMap "#MV              .#",
      actions := [mR, mR, mD, mL, w] ++ repeatActions [w] 40 ++ [mR] },
    { name := "speed_boost", map := oneRowMap "#MV...#############",
      actions := [mR, mR, mR, mR, w, mL, mL, w] },
    { name := "jumpy_boots", map := map2 "#MJ#..#############" "#.#################",
      actions := [mR, jR, mR, jR, mR, mR] ++ repeatActions [w] 12 ++
        [jR, mL, jN, mR, jR, w] },
    { name := "boots_timer", map := oneRowMap "#MJ              .#",
      actions := [mR, jR, jR, mD, mU] ++ repeatActions [w] 12 ++ [jR, jR, w] },
    { name := "dog_shield", map := oneRowMap "#M.S.D#############",
      actions := [mR, mR, w, mR, mR, mR, mR, mR, w, w, mR, mL, w] },
    { name := "owl_quiet", map := map2 "#MO################" "#.#################",
      actions := [w, w, mR, mR, w, w, w, mL, w, mR, w, w] },
    { name := "owl_corridor", map := oneRowMap "#M.O###############",
      actions := [mR, w, w, mR, mL, w, w, mR] },
    { name := "snake_patrol", map := map2 "#M..N......########" "#.#################",
      actions := [w, w, w, w, mL, w, mR, mR, w, w, w, w] },
    { name := "snake_danger", map := map2 "#NM.###############" "#.#################",
      actions := [w, w, w, w, mR, w, w] },
    { name := "hawk_swoop", map := map2 "#M......H##########" "#.#################",
      actions := [w, w, w, w, w, w, mR, w, w, w] },
    { name := "squirrel", map := map2 "#M...Q.############" "#.#################",
      actions := [w, w, w, w, w, w, mR, w, mR, mL] ++ repeatActions [w] 4 },
    { name := "multi_creatures", map := map2 "#MCCCCCCCCCCCCCCCC#" "#.#################",
      actions := [w, w, mR, mL, w, w, w] },
    { name := "pickups_all", map := oneRowMap "#MSVJ.............#",
      actions := [mR, mR, mR, mR, mR, w, jR, w, w, mL, mL] },
    { name := "zero_crumbs", map := oneRowMap "#M                #",
      actions := [w, mR, mR, jR, w] } ]

def traceLines (f : Fixture) : List String :=
  let initial := Game.fromAscii f.map 42
  let start := s!"trace {f.name} start|{stateKey initial}"
  let rec go (i : Nat) (g : Game) (acts : List Action) (acc : List String) :
      List String :=
    match acts with
    | [] => acc.reverse
    | a :: rest =>
        let g' := g.step a
        let line := s!"trace {f.name} {i} {actionStr a}|{stateKey g'}"
        go (i + 1) g' rest (line :: acc)
  start :: go 1 initial f.actions []

def allTraceLines : List String :=
  fixtureList.flatMap traceLines

/-! ## Initial keys, reset probes, seed independence -/

def initialLines : List String :=
  let demoKey := stateKey Game.new
  let openKey := stateKey (Game.fromAscii openMap 42)
  [s!"initial demo|{demoKey}",
   s!"initial open42|{openKey}",
   s!"initial demo_seed0|{stateKey (Game.fromAscii Game.DEMO_LEVEL.map 0)}",
   s!"initial demo_seedmax|{stateKey (Game.fromAscii Game.DEMO_LEVEL.map 0xFFFFFFFF)}"]

def resetProbeLines : List String :=
  let g := ((Game.new.step mR).step w)
  let r := g.reset
  let level : Game.LevelDef := { rows := ROWS, cols := COLS, map := openMap }
  let rs := ((Game.new.step mR).step w).resetWithSeed level 123
  [s!"reset_probe|{stateKey r}",
   s!"reset_with_seed_probe|{stateKey rs}"]

def seedTraceLines : List String :=
  let seeds : List Nat := [0, 1, 42, 0xFFFFFFFF]
  let acts : List Action := [mR, mR, w, mD, mL, w, jR, mR, w]
  seeds.flatMap (fun seedNat =>
    let g0 := Game.fromAscii (oneRowMap "#M.C.S.V.J.o......#") (UInt32.ofNat seedNat)
    let rec go (i : Nat) (g : Game) (rest : List Action)
        (acc : List String) : List String :=
      match rest with
      | [] => acc.reverse
      | a :: as =>
          let g' := g.step a
          let line := s!"seedtrace seed={seedNat} {i} {actionStr a}|{stateKey g'}"
          go (i + 1) g' as (line :: acc)
    let start := s!"seedtrace seed={seedNat} start|{stateKey g0}"
    start :: go 1 g0 acts [])

/-! ## Bounded exhaustive action walks -/

def allActions : List Action :=
  [.Move .Up, .Move .Down, .Move .Left, .Move .Right, .Move .None,
   .Jump .Up, .Jump .Down, .Jump .Left, .Jump .Right, .Jump .None,
   .Wait]

def actionIndexChar (i : Nat) : String := toString i

def boundedLines (name : String) (initial : Game) (depth : Nat) : List String :=
  let rec walk (pref : List Nat) (d : Nat) (g : Game) : List String :=
    match d with
    | 0 => []
    | d + 1 =>
        (List.range allActions.length).flatMap (fun i =>
          let a := allActions.getD i .Wait
          let g' := g.step a
          let seq := String.intercalate "." ((pref ++ [i]).map actionIndexChar)
          let line := s!"bounded f={name} seq={seq}|{stateKey g'}"
          line :: walk (pref ++ [i]) d g')
  walk [] depth initial

def boundedFixtures : List (String × List String) :=
  [ ("bounded_win", oneRowMap "#M.################"),
    ("bounded_owl", oneRowMap "#MO...............#"),
    ("bounded_cheese", map2 "#M.oC##############" "#.#################") ]

def boundedSummaryLines : List String :=
  boundedFixtures.map (fun (name, map) =>
    let lines := boundedLines name (Game.fromAscii map 42) 3
    s!"bounded {name} transitions={lines.length} fnv={toString (digestLines lines)}")

def reportLines : List String :=
  ["bym_conformance v1"]
    ++ rngSeeds.map rngLine
    ++ initialLines
    ++ allTraceLines
    ++ resetProbeLines
    ++ seedTraceLines
    ++ boundedSummaryLines

def reportString : String :=
  String.intercalate "\n" reportLines ++ "\n"

end BymConformance

def main : IO Unit := do
  IO.print BymConformance.reportString
