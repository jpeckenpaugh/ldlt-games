import Init.Omega
import LdltBym.Types

/-!
# Formal model of the `ldlt-bym` engine

This module mirrors `crates/ldlt-bym/src/lib.rs` and `src/level.rs`:
* fixed 15 x 19 grid and ASCII parsing,
* stored game state and seeded RNG,
* mouse actions (`Move`, `Jump`, `Wait`),
* pickups, power-up timers, cat scared/respawn, lives/status,
* all six creature kinds and the deterministic friendly rules,
* `Game::step` including event-log clearing/truncation and early returns.

The grid is a function `Nat -> Cell` indexed by `r * COLS + c`. Positions are
natural-number pairs; `Inv` bounds them to the board. Creatures are stored as
a packed `List Creature` of length `creatureCount` (observably equivalent to
Rust's `[Option<Creature>; 12]` + `creature_count`, whose live slots are always
a contiguous prefix). Events are an ordered list capped at 16 entries, which
is exactly the observable prefix of Rust's fixed `EventLog`.
-/

namespace LdltBym

/-! ## Grid and position helpers -/

def inBounds (p : Pos) : Prop := p.r < ROWS ∧ p.c < COLS

instance (p : Pos) : Decidable (inBounds p) := by
  unfold inBounds
  infer_instance

def inBoundsB (p : Pos) : Bool := decide (p.r < ROWS) && decide (p.c < COLS)

theorem inBoundsB_iff (p : Pos) : inBoundsB p = true ↔ inBounds p := by
  unfold inBoundsB inBounds
  simp

def posIndex (p : Pos) : Nat := p.r * COLS + p.c

def updateFun {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

@[simp] theorem updateFun_self {α : Type} (f : Nat → α) (i : Nat) (v : α) :
    updateFun f i v i = v := by simp [updateFun]

theorem updateFun_ne {α : Type} (f : Nat → α) {i j : Nat} (h : j ≠ i) (v : α) :
    updateFun f i v j = f j := by simp [updateFun, h]

def countCrumbsUpTo (cells : Nat → Cell) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      countCrumbsUpTo cells n +
        (if cells n |>.isCrumbLike then 1 else 0)

def crumbCount (cells : Nat → Cell) : Nat :=
  countCrumbsUpTo cells GRID_CELLS

theorem countCrumbsUpTo_le (cells : Nat → Cell) (n : Nat) :
    countCrumbsUpTo cells n ≤ n := by
  induction n with
  | zero => simp [countCrumbsUpTo]
  | succ n ih =>
      simp only [countCrumbsUpTo]
      split <;> omega

theorem crumbs_le_grid (cells : Nat → Cell) : crumbCount cells ≤ GRID_CELLS :=
  countCrumbsUpTo_le cells GRID_CELLS

theorem countCrumbsUpTo_congr (cells : Nat → Cell) :
    ∀ {n m : Nat}, n = m → countCrumbsUpTo cells n = countCrumbsUpTo cells m
  | _, _, rfl => rfl

theorem posIndex_inj {p q : Pos} (hp : inBounds p) (hq : inBounds q)
    (h : posIndex p = posIndex q) : p = q := by
  simp only [posIndex, ROWS, COLS, inBounds] at hp hq h
  have hr : p.r = q.r := by omega
  have hc : p.c = q.c := by omega
  cases p; cases q; simp_all

/-! ## Game state -/

structure Game where
  cells : Nat → Cell
  mouse : Pos
  mouseHome : Pos
  mouseDir : Dir
  lastAction : Action
  creatures : List Creature
  creatureCount : Nat
  score : Nat
  lives : Nat
  crumbsRemaining : Nat
  tick : Nat
  status : Status
  biteBackTicks : Nat
  shieldTicks : Nat
  speedTicks : Nat
  bootsCharges : Nat
  bootsCooldown : Nat
  rng : Rng
  events : List Event

namespace Game

def cellAt (g : Game) (p : Pos) : Cell := g.cells (posIndex p)

def setCell (g : Game) (p : Pos) (cell : Cell) : Game :=
  { g with cells := updateFun g.cells (posIndex p) cell }

theorem cellAt_setCell_self (g : Game) (p : Pos) (c : Cell) :
    (g.setCell p c).cellAt p = c := by
  simp [cellAt, setCell, posIndex, updateFun]

theorem cellAt_setCell_ne {g : Game} {p q : Pos} {c : Cell}
    (h : posIndex q ≠ posIndex p) :
    (g.setCell p c).cellAt q = g.cellAt q := by
  simp [cellAt, setCell, updateFun, h]

/-- Set the creature at a list index, leaving the list unchanged when out of
range. -/
def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, x => x :: xs
  | y :: ys, i + 1, x => y :: setAt ys i x

@[simp] theorem length_setAt {α : Type} (xs : List α) (i : Nat) (x : α) :
    (setAt xs i x).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [setAt]
  | cons y ys ih =>
      cases i with
      | zero => simp [setAt]
      | succ i => simp [setAt, ih]

theorem mem_setAt {α : Type} {xs : List α} {i : Nat} {x a : α}
    (h : a ∈ setAt xs i x) : a = x ∨ a ∈ xs := by
  induction xs generalizing i with
  | nil => simp [setAt] at h
  | cons y ys ih =>
      cases i with
      | zero =>
          simp [setAt] at h
          rcases h with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem y h)
      | succ i =>
          simp [setAt] at h
          rcases h with rfl | hmem
          · exact Or.inr (by simp)
          · rcases ih hmem with rfl | hmem'
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem y hmem')

def modifyCreatureAt (g : Game) (idx : Nat) (f : Creature → Creature) : Game :=
  match g.creatures[idx]? with
  | some c => { g with creatures := setAt g.creatures idx (f c) }
  | none => g

def mapCreatures (g : Game) (f : Creature → Creature) : Game :=
  { g with creatures := g.creatures.map f }

theorem length_map_creatures (g : Game) (f : Creature → Creature) :
    (g.mapCreatures f).creatures.length = g.creatures.length := by
  simp [mapCreatures]

theorem length_modifyCreatureAt (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).creatures.length = g.creatures.length := by
  unfold modifyCreatureAt
  split
  · simp
  · rfl

theorem modifyCreatureAt_count (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).creatureCount = g.creatureCount := by
  unfold modifyCreatureAt
  split <;> rfl

theorem mapCreatures_count (g : Game) (f : Creature → Creature) :
    (g.mapCreatures f).creatureCount = g.creatureCount := by
  simp [mapCreatures]

def emit (g : Game) (e : Event) : Game :=
  { g with events := pushEvent g.events e }

def canWalk (g : Game) (p : Pos) : Bool :=
  inBoundsB p && decide (g.cellAt p ≠ Cell.Wall)

theorem canWalk_iff (g : Game) (p : Pos) :
    g.canWalk p = true ↔ inBounds p ∧ g.cellAt p ≠ Cell.Wall := by
  unfold canWalk
  rw [Bool.and_eq_true, inBoundsB_iff]
  simp

theorem canWalk_inBounds {g : Game} {p : Pos} (h : g.canWalk p = true) : inBounds p :=
  (canWalk_iff g p).mp h |>.1

theorem canWalk_not_wall {g : Game} {p : Pos} (h : g.canWalk p = true) :
    g.cellAt p ≠ Cell.Wall :=
  (canWalk_iff g p).mp h |>.2

theorem canWalk_of (g : Game) {p : Pos} (hb : inBounds p)
    (hw : g.cellAt p ≠ Cell.Wall) : g.canWalk p = true :=
  (canWalk_iff g p).mpr ⟨hb, hw⟩

def inBoundsI16 (r c : Int) : Prop :=
  0 ≤ r ∧ r < (ROWS : Int) ∧ 0 ≤ c ∧ c < (COLS : Int)

/-- One-cell move in a direction, matching `Game::pos_in_dir` for in-bounds
positions (and returning `none` outside the board). -/
def posInDir (p : Pos) (d : Dir) : Option Pos :=
  if inBounds p then
    match d with
    | .Up => if p.r = 0 then none else some ⟨p.r - 1, p.c⟩
    | .Down => if p.r + 1 < ROWS then some ⟨p.r + 1, p.c⟩ else none
    | .Left => if p.c = 0 then none else some ⟨p.r, p.c - 1⟩
    | .Right => if p.c + 1 < COLS then some ⟨p.r, p.c + 1⟩ else none
    | .None => some p
  else none

theorem posInDir_inBounds {p q : Pos} {d : Dir} (hp : inBounds p)
    (h : posInDir p d = some q) : inBounds q := by
  have hpr : p.r < ROWS := hp.1
  have hpc : p.c < COLS := hp.2
  unfold posInDir at h
  rw [ite_eq_left hp] at h
  cases d with
  | Up =>
      by_cases hr : p.r = 0
      · simp [hr] at h
      · simp [hr] at h
        cases h
        dsimp only [inBounds]
        constructor <;> omega
  | Down =>
      by_cases hd : p.r + 1 < ROWS
      · simp [hd] at h
        cases h
        dsimp only [inBounds]
        constructor <;> omega
      · simp [hd] at h
  | Left =>
      by_cases hc : p.c = 0
      · simp [hc] at h
      · simp [hc] at h
        cases h
        dsimp only [inBounds]
        constructor <;> omega
  | Right =>
      by_cases hc : p.c + 1 < COLS
      · simp [hc] at h
        cases h
        dsimp only [inBounds]
        constructor <;> omega
      · simp [hc] at h
  | None =>
      simp at h
      cases h
      exact hp

theorem posInDir_eq_self (p : Pos) (hp : inBounds p) :
    posInDir p .None = some p := by
  simp [posInDir, hp]

/-! ## Deterministic ASCII construction -/

def parseCellByte (b : UInt8) : Cell :=
  let n := b.toNat
  if n = 35 then .Wall          -- '#'
  else if n = 46 then .Crumb    -- '.'
  else if n = 111 then .Cheese  -- 'o'
  else if n = 83 then .Shield   -- 'S'
  else if n = 86 then .Speed    -- 'V'
  else if n = 74 then .Boots    -- 'J'
  else .Empty

def addCreature (g : Game) (c : Creature) : Game :=
  if g.creatureCount < MAX_CREATURES then
    { g with creatures := g.creatures ++ [c],
             creatureCount := g.creatureCount + 1 }
  else g

def processByte (g : Game) (p : Pos) (b : UInt8) : Game :=
  let cell := parseCellByte b
  let g1 := g.setCell p cell
  let g2 := if cell.isCrumbLike then
              { g1 with crumbsRemaining := g1.crumbsRemaining + 1 }
            else g1
  match b.toNat with
  | 77 => { g2 with mouse := p, mouseHome := p }                 -- 'M'
  | 67 => addCreature g2 (Creature.new .Cat p .Left)             -- 'C'
  | 68 => addCreature g2 (Creature.new .Dog p .Right)            -- 'D'
  | 81 => addCreature g2 (Creature.new .Squirrel p .Up)          -- 'Q'
  | 78 => addCreature g2 (Creature.new .Snake p .Right)          -- 'N'
  | 72 => addCreature g2 (Creature.new .Hawk p .Left)            -- 'H'
  | 79 => addCreature g2 (Creature.new .Owl p .Down)             -- 'O'
  | _ => g2

def loadCells (g : Game) (r : Nat) : Nat → List UInt8 → Game
  | _, [] => g
  | c, b :: rest =>
      if c < COLS then
        loadCells (processByte g ⟨r, c⟩ b) r (c + 1) rest
      else g

def loadRows (g : Game) : Nat → List String → Game
  | _, [] => g
  | r, row :: rows =>
      if r < ROWS then
        let g1 := loadCells g r 0 row.toUTF8.toList
        loadRows g1 (r + 1) rows
      else g

def freshBase (seed : UInt32) : Game :=
  { cells := fun _ => .Wall
    mouse := ⟨1, 1⟩
    mouseHome := ⟨1, 1⟩
    mouseDir := .None
    lastAction := .Wait
    creatures := []
    creatureCount := 0
    score := 0
    lives := START_LIVES
    crumbsRemaining := 0
    tick := 0
    status := .Playing
    biteBackTicks := 0
    shieldTicks := 0
    speedTicks := 0
    bootsCharges := 0
    bootsCooldown := 0
    rng := Rng.new seed
    events := [] }

/-- Build a game from ASCII rows. The Rust constructor asserts 15 rows of 19
bytes; this model is total and matches Rust on all validly shaped maps. -/
def fromAscii (map : List String) (seed : UInt32) : Game :=
  let loaded := loadRows (freshBase seed) 0 map
  { loaded with crumbsRemaining := crumbCount loaded.cells }

structure LevelDef where
  rows : Nat
  cols : Nat
  map : List String

def DEMO_LEVEL : LevelDef :=
  { rows := ROWS
    cols := COLS
    map := [
      "###################",
      "#M..#....o....#..C#",
      "#.##.#.#####.#.##.#",
      "#.#..#...#...#..#.#",
      "#.o..#.S.#.V.#..o.#",
      "#....#...D...#....#",
      "#.####.#####.####.#",
      "#......#Q#......H.#",
      "#.####.#####.####.#",
      "#....#...N...#....#",
      "#.o..#.#.#.#.#..o.#",
      "#.#..#...#...#..#J#",
      "#.##.#.#####.#.##.#",
      "#O..#....o....#...#",
      "###################"
    ] }

def fromLevel (level : LevelDef) (seed : UInt32) : Game :=
  fromAscii level.map seed

def new : Game := fromLevel DEMO_LEVEL 0xC0FFEE

def resetWithSeed (_g : Game) (level : LevelDef) (seed : UInt32) : Game :=
  fromLevel level seed

def reset (_g : Game) : Game := new

/-! ## Friendly rule and getters -/

def isFriendlyKind (g : Game) (kind : CreatureKind) : Bool :=
  match kind with
  | .Dog => decide (g.shieldTicks > 0)
  | .Owl => decide (g.lastAction = .Wait)
  | _ => false

def isFriendly (g : Game) (c : Creature) : Bool :=
  g.isFriendlyKind c.kind

theorem isFriendlyKind_dog (g : Game) :
    g.isFriendlyKind .Dog = true ↔ g.shieldTicks > 0 := by
  simp [isFriendlyKind]
theorem isFriendlyKind_cat (g : Game) : g.isFriendlyKind .Cat = false := rfl
theorem isFriendlyKind_squirrel (g : Game) : g.isFriendlyKind .Squirrel = false := rfl
theorem isFriendlyKind_snake (g : Game) : g.isFriendlyKind .Snake = false := rfl
theorem isFriendlyKind_hawk (g : Game) : g.isFriendlyKind .Hawk = false := rfl
theorem isFriendlyKind_owl (g : Game) :
    g.isFriendlyKind .Owl = true ↔ g.lastAction = .Wait := by
  simp [isFriendlyKind]

def findCreature (g : Game) (kind : CreatureKind) : Option Creature :=
  g.creatures.find? (fun c => c.kind == kind)

/-! ## Pickups -/

def scareCat (c : Creature) : Creature :=
  if c.kind = .Cat ∧ c.alive ∧ c.respawn = 0 then
    { c with scared := CAT_SCARED_TICKS, dir := c.dir.opposite }
  else c

def collectPickup (g : Game) (pos : Pos) : Game :=
  match g.cellAt pos with
  | .Crumb =>
      let g1 := g.setCell pos .Empty
      let g2 := { g1 with score := satAddU16 g1.score 10,
                           crumbsRemaining := g1.crumbsRemaining - 1 }
      g2.emit (.AteCrumb pos 10)
  | .Cheese =>
      let g1 := g.setCell pos .Empty
      let g2 := { g1 with score := satAddU16 g1.score 50,
                           crumbsRemaining := g1.crumbsRemaining - 1,
                           biteBackTicks := BITE_BACK_TICKS }
      let g3 := g2.mapCreatures scareCat
      g3.emit (.AteCheese pos)
  | .Shield =>
      let g1 := g.setCell pos .Empty
      let g2 := { g1 with shieldTicks := SHIELD_TICKS }
      g2.emit (.GotShield pos)
  | .Speed =>
      let g1 := g.setCell pos .Empty
      let g2 := { g1 with speedTicks := SPEED_TICKS }
      g2.emit (.GotSpeed pos)
  | .Boots =>
      let g1 := g.setCell pos .Empty
      let g2 := { g1 with bootsCharges := satAddU8 g1.bootsCharges BOOTS_CHARGES_ON_PICKUP,
                           bootsCooldown := 0 }
      g2.emit (.GotBoots pos)
  | _ => g

/-! ## Lives, contact, and reset -/

def homeDir : CreatureKind → Dir
  | .Cat => .Left
  | .Dog => .Right
  | .Squirrel => .Up
  | .Snake => .Right
  | .Hawk => .Left
  | .Owl => .Down

def resetCreature (c : Creature) : Creature :=
  { c with pos := c.home
           scared := 0
           respawn := 0
           timer := 0
           alive := true
           dir := homeDir c.kind }

def resetPositions (g : Game) : Game :=
  { g with mouse := g.mouseHome
           mouseDir := .None
           lastAction := .Wait
           biteBackTicks := 0
           shieldTicks := 0
           speedTicks := 0
           bootsCooldown := 0
           creatures := g.creatures.map resetCreature }

def loseLife (g : Game) : Game :=
  let lives := if g.lives > 0 then g.lives - 1 else g.lives
  let g1 := ({ g with lives := lives }).emit (.LifeLost lives)
  if lives = 0 then
    ({ g1 with status := .GameOver }).emit .GameOver
  else
    g1.resetPositions

def harmBy (g : Game) (kind : CreatureKind) (pos : Pos) : Game :=
  if g.shieldTicks > 0 then
    ({ g with shieldTicks := 0 }).emit (.ShieldAbsorbed kind pos)
  else
    (g.emit (.HitBy kind pos)).loseLife

def applyContact (g : Game) (idx : Nat) (kind : CreatureKind) (pos : Pos)
    (scared : Nat) : Game :=
  match kind with
  | .Cat =>
      if scared > 0 then
        let g1 := { g with score := satAddU16 g.score 200 }
        let g2 := g1.modifyCreatureAt idx (fun c =>
          { c with respawn := CAT_RESPAWN_TICKS,
                   scared := 0,
                   pos := c.home,
                   dir := .Up })
        g2.emit (.BitCat kind pos)
      else
        g.harmBy kind pos
  | .Dog =>
      if g.isFriendlyKind .Dog then
        g.emit (.FriendNudge kind pos)
      else
        g.harmBy kind pos
  | .Squirrel => g
  | .Snake => g.harmBy kind pos
  | .Hawk => g.harmBy kind pos
  | .Owl =>
      if g.isFriendlyKind .Owl then
        g.emit (.FriendNudge kind pos)
      else
        g.harmBy kind pos

def checkContactAt (g : Game) (idx : Nat) : Game :=
  match g.creatures[idx]? with
  | none => g
  | some c =>
      if !c.alive || c.respawn > 0 || !(c.pos = g.mouse) then g
      else g.applyContact idx c.kind c.pos c.scared

def resolveContactAux (g : Game) : List Nat → Game
  | [] => g
  | i :: rest =>
      if g.status ≠ .Playing then g
      else resolveContactAux (g.checkContactAt i) rest

def resolveMouseCreatureContact (g : Game) : Game :=
  resolveContactAux g (List.range g.creatureCount)

/-! ## Mouse actions -/

def tryStepMouse (g : Game) (dir : Dir) : Game × Bool :=
  if g.status ≠ .Playing then (g, false)
  else
    match posInDir g.mouse dir with
    | none => (g.emit .Blocked, false)
    | some next =>
        if g.canWalk next = false then
          (g.emit .Blocked, false)
        else
          let g1 := ({ g with mouse := next }).emit (.Moved next)
          let g2 := g1.collectPickup next
          if g2.status ≠ .Playing then (g2, true)
          else (g2.resolveMouseCreatureContact, true)

def doMove (g : Game) (dir : Dir) : Game :=
  if !dir.isSome then g
  else
    let g1 := { g with mouseDir := dir }
    let (g2, moved) := g1.tryStepMouse dir
    if g2.status ≠ .Playing then g2
    else if moved && g2.speedTicks > 0 then
      (g2.tryStepMouse dir).1
    else g2

def finishContact (g : Game) : Game :=
  if g.status ≠ Status.Playing then g
  else g.resolveMouseCreatureContact

def jumpUpdate (g : Game) (landing : Pos) : Game :=
  { g with bootsCharges := g.bootsCharges - 1,
           bootsCooldown := BOOTS_COOLDOWN,
           mouse := landing }

def jumpEmit (g : Game) (landing : Pos) : Game :=
  (g.jumpUpdate landing).emit (.Jumped landing)

def jumpCollect (g : Game) (landing : Pos) : Game :=
  (g.jumpEmit landing).collectPickup landing

def jumpFinish (g : Game) (landing : Pos) : Game :=
  finishContact (g.jumpCollect landing)

def jumpDir (g : Game) (dir : Dir) : Game :=
  if g.bootsCharges = 0 || g.bootsCooldown > 0 then
    g.emit .Blocked
  else
    match posInDir g.mouse dir with
    | none => g.emit .Blocked
    | some mid =>
        match posInDir mid dir with
        | none => g.emit .Blocked
        | some landing =>
            if g.canWalk landing = false then
              g.emit .Blocked
            else
              g.jumpFinish landing

def doJump (g : Game) (dir : Dir) : Game :=
  if !dir.isSome then g.emit .Blocked
  else
    ({ g with mouseDir := dir } : Game).jumpDir dir

/-! ## Creature AI helpers -/

def manhattan (a b : Pos) : Int :=
  let dr : Int := (a.r : Int) - (b.r : Int)
  let dc : Int := (a.c : Int) - (b.c : Int)
  (if dr ≥ 0 then dr else -dr) + (if dc ≥ 0 then dc else -dc)

def canStepCreature (g : Game) (pos : Pos) (dir : Dir) : Bool :=
  match posInDir pos dir with
  | none => false
  | some n => g.canWalk n

def firstWalkableDir (g : Game) (pos : Pos) : List Dir → Dir
  | [] => .None
  | d :: ds =>
      match posInDir pos d with
      | none => firstWalkableDir g pos ds
      | some next =>
          if g.canWalk next then d else firstWalkableDir g pos ds

def pickTowardBest (g : Game) (pos : Pos) (current : Dir) (target : Pos) :
    List Dir → Option Dir → Int → Option Dir
  | [], best, _ => best
  | d :: ds, best, bestDist =>
      if !d.isSome then pickTowardBest g pos current target ds best bestDist
      else
        match posInDir pos d with
        | none => pickTowardBest g pos current target ds best bestDist
        | some next =>
            if !g.canWalk next then
              pickTowardBest g pos current target ds best bestDist
            else
              let score := manhattan next target + (if d = current then -1 else 0)
              if best.isNone || score < bestDist then
                pickTowardBest g pos current target ds (some d) score
              else
                pickTowardBest g pos current target ds best bestDist

def pickDirToward (g : Game) (pos : Pos) (current : Dir) (target : Pos) : Dir :=
  let order := if current.isSome then
      [current, .Up, .Left, .Down, .Right]
    else
      [.Up, .Left, .Down, .Right, .None]
  match pickTowardBest g pos current target order none 0 with
  | some d => d
  | none => firstWalkableDir g pos DIRS

def pickAwayBest (g : Game) (pos : Pos) (current : Dir) (target : Pos) :
    List Dir → Option Dir → Int → Option Dir
  | [], best, _ => best
  | d :: ds, best, bestDist =>
      if !d.isSome then pickAwayBest g pos current target ds best bestDist
      else
        match posInDir pos d with
        | none => pickAwayBest g pos current target ds best bestDist
        | some next =>
            if !g.canWalk next then
              pickAwayBest g pos current target ds best bestDist
            else
              let score := manhattan next target + (if d = current then 1 else 0)
              if best.isNone || score > bestDist then
                pickAwayBest g pos current target ds (some d) score
              else
                pickAwayBest g pos current target ds best bestDist

def pickDirAway (g : Game) (pos : Pos) (current : Dir) (target : Pos) : Dir :=
  let order := if current.isSome then
      [current, .Up, .Left, .Down, .Right]
    else
      [.Up, .Left, .Down, .Right, .None]
  match pickAwayBest g pos current target order none 0 with
  | some d => d
  | none => firstWalkableDir g pos DIRS

def pickDirPatrol (g : Game) (pos : Pos) (current : Dir) : Dir :=
  if current.isSome && g.canStepCreature pos current then current
  else firstWalkableDir g pos DIRS

def pickAdjacentCrumb (g : Game) (pos : Pos) : List Dir → Option Dir
  | [] => none
  | d :: ds =>
      if !d.isSome then pickAdjacentCrumb g pos ds
      else
        match posInDir pos d with
        | none => pickAdjacentCrumb g pos ds
        | some next =>
            if g.canWalk next && decide (g.cellAt next = .Crumb) then some d
            else pickAdjacentCrumb g pos ds

def scanNearestCrumb (g : Game) (pos : Pos) :
    Nat → Nat → Option Pos → Int → Option Pos
  | 0, _, target, _ => target
  | n + 1, idx, target, best =>
      let p : Pos := ⟨idx / COLS, idx % COLS⟩
      if g.cellAt p = .Crumb then
        let d := manhattan pos p
        if target.isNone || d < best then
          scanNearestCrumb g pos n (idx + 1) (some p) d
        else
          scanNearestCrumb g pos n (idx + 1) target best
      else
        scanNearestCrumb g pos n (idx + 1) target best

def pickDirTowardCrumb (g : Game) (pos : Pos) (current : Dir) : Dir :=
  let order := if current.isSome then
      [current, .Up, .Left, .Down, .Right]
    else
      [.Up, .Left, .Down, .Right, .None]
  match pickAdjacentCrumb g pos order with
  | some d => d
  | none =>
      match scanNearestCrumb g pos GRID_CELLS 0 none 0 with
      | some t => g.pickDirToward pos current t
      | none => g.pickDirPatrol pos current

def alignedScan (g : Game) : Nat → Pos → Dir → Pos → Option Dir
  | 0, _, _, _ => none
  | fuel + 1, p, dir, to =>
      match posInDir p dir with
      | none => none
      | some n =>
          if !g.canWalk n then none
          else if n = to then some dir
          else alignedScan g fuel n dir to

def alignedDir (g : Game) (src dst : Pos) : Option Dir :=
  if src = dst then none
  else if src.r = dst.r then
    let dir := if dst.c > src.c then .Right else .Left
    alignedScan g GRID_CELLS src dir dst
  else if src.c = dst.c then
    let dir := if dst.r > src.r then .Down else .Up
    alignedScan g GRID_CELLS src dir dst
  else none

def stepCreature (g : Game) (c : Creature) (dir : Dir) : Creature × Bool :=
  if !dir.isSome then (c, false)
  else
    match posInDir c.pos dir with
    | none => (c, false)
    | some next =>
        if !g.canWalk next then (c, false)
        else ({ c with pos := next, dir := dir }, true)

def moveCat (g : Game) (c : Creature) : Creature × Bool × Game :=
  let dir := if c.scared > 0 then
      g.pickDirAway c.pos c.dir g.mouse
    else
      g.pickDirToward c.pos c.dir g.mouse
  let (c1, moved) := g.stepCreature c dir
  (c1, moved, g)

def moveDog (g : Game) (c : Creature) : Creature × Bool × Game :=
  if g.shieldTicks > 0 then (c, false, g)
  else
    let dir := g.pickDirToward c.pos c.dir g.mouse
    let (c1, moved) := g.stepCreature c dir
    (c1, moved, g)

def crumbRelocatable (g : Game) (prev here : Pos) : Bool :=
  decide (g.cellAt here = .Crumb) && !decide (prev = g.mouse) &&
    decide (g.cellAt prev = .Empty)

def squirrelStep (g : Game) (c1 : Creature) : Creature × Bool × Game :=
  let dir := g.pickDirTowardCrumb c1.pos c1.dir
  let prev := c1.pos
  let (c2, moved) := g.stepCreature c1 dir
  if moved then
    let here := c2.pos
    if g.crumbRelocatable prev here then
      let g1 := g.setCell here .Empty
      let g2 := g1.setCell prev .Crumb
      (c2, true, g2)
    else (c2, true, g)
  else (c2, false, g)

def moveSquirrel (g : Game) (c : Creature) : Creature × Bool × Game :=
  if c.timer = 0 then
    ({ c with timer := 1 }, false, g)
  else
    g.squirrelStep { c with timer := 0 }

def snakeStep (g : Game) (c1 : Creature) : Creature × Bool × Game :=
  let forward := c1.dir
  if g.canStepCreature c1.pos forward then
    let (c2, moved) := g.stepCreature c1 forward
    (c2, moved, g)
  else
    let rev := forward.opposite
    if g.canStepCreature c1.pos rev then
      let c2 := { c1 with dir := rev }
      let (c3, moved) := g.stepCreature c2 rev
      (c3, moved, g)
    else
      (c1, false, g)

def moveSnake (g : Game) (c : Creature) : Creature × Bool × Game :=
  if c.timer = 0 then
    ({ c with timer := 1 }, false, g)
  else
    g.snakeStep { c with timer := 0 }

def owlTurnGo (g : Game) (c : Creature) : List Dir → Creature × Bool
  | [] => (c, false)
  | d :: ds =>
      if g.canStepCreature c.pos d then
        g.stepCreature { c with dir := d } d
      else
        owlTurnGo g c ds

def owlStep (g : Game) (c1 : Creature) : Creature × Bool × Game :=
  let forward := c1.dir
  if g.canStepCreature c1.pos forward then
    let (c2, moved) := g.stepCreature c1 forward
    (c2, moved, g)
  else
    let turns := [turnLeft forward, turnRight forward, forward.opposite]
    let (c2, moved) := owlTurnGo g c1 turns
    (c2, moved, g)

def moveOwl (g : Game) (c : Creature) : Creature × Bool × Game :=
  if c.timer = 0 then
    ({ c with timer := 1 }, false, g)
  else
    g.owlStep { c with timer := 0 }

def hawkSwoopAux (g : Game) : Nat → Creature → Dir → Bool → Creature × Bool
  | 0, c, _, moved => (c, moved)
  | n + 1, c, dir, moved =>
      if c.pos = g.mouse then (c, moved)
      else
        match posInDir c.pos dir with
        | none => (c, moved)
        | some next =>
            if !g.canWalk next then (c, moved)
            else
              let c1 := { c with pos := next, dir := dir }
              if c1.pos = g.mouse then (c1, true)
              else hawkSwoopAux g n c1 dir true

def hawkPatrol (g : Game) (c1 : Creature) : Creature × Bool × Game :=
  let forward := c1.dir
  if g.canStepCreature c1.pos forward then
    let (c2, moved) := g.stepCreature c1 forward
    (c2, moved, g)
  else
    let rev := forward.opposite
    if g.canStepCreature c1.pos rev then
      let c2 := { c1 with dir := rev }
      let (c3, moved) := g.stepCreature c2 rev
      (c3, moved, g)
    else
      let dir := g.pickDirPatrol c1.pos c1.dir
      let (c2, moved) := g.stepCreature c1 dir
      (c2, moved, g)

def moveHawk (g : Game) (c : Creature) : Creature × Bool × Game :=
  match g.alignedDir c.pos g.mouse with
  | some swoopDir =>
      let (c1, moved) := hawkSwoopAux g 2 c swoopDir false
      (c1, moved, g)
  | none =>
      if c.timer > 0 then g.hawkPatrol { c with timer := c.timer - 1 }
      else g.hawkPatrol c

def moveCreatureByKind (g : Game) (c : Creature) : Creature × Bool × Game :=
  match c.kind with
  | .Cat => g.moveCat c
  | .Dog => g.moveDog c
  | .Squirrel => g.moveSquirrel c
  | .Snake => g.moveSnake c
  | .Hawk => g.moveHawk c
  | .Owl => g.moveOwl c

def respawnTick (c : Creature) : Creature :=
  let r := c.respawn - 1
  if r = 0 then
    { c with respawn := r, pos := c.home, scared := 0 }
  else
    { c with respawn := r }

def contactAfterMove (g2 : Game) (i : Nat) (moved : Bool) : Game :=
  if moved then
    match g2.creatures[i]? with
    | some cc =>
        if cc.alive ∧ cc.respawn = 0 ∧ cc.pos = g2.mouse then
          g2.applyContact i cc.kind cc.pos cc.scared
        else g2
    | none => g2
  else g2

def afterCreatureMove (g : Game) (i : Nat) (c1 : Creature) (moved : Bool) : Game :=
  contactAfterMove (g.modifyCreatureAt i (fun _ => c1)) i moved

def processCreatureMoved (g : Game) (i : Nat) (c : Creature) : Game :=
  let res := g.moveCreatureByKind c
  res.2.2.afterCreatureMove i res.1 res.2.1

def processCreature (g : Game) (i : Nat) : Game :=
  match g.creatures[i]? with
  | none => g
  | some c =>
      if !c.alive then g
      else if c.respawn > 0 then
        g.modifyCreatureAt i (fun _ => respawnTick c)
      else
        g.processCreatureMoved i c

def moveCreaturesAux (g : Game) : List Nat → Game
  | [] => g
  | i :: rest =>
      if g.status ≠ .Playing then g
      else moveCreaturesAux (g.processCreature i) rest

def moveCreatures (g : Game) : Game :=
  moveCreaturesAux g (List.range g.creatureCount)

/-! ## Tick and main step -/

def clearScaredCats (g : Game) : Game :=
  g.mapCreatures (fun c => if c.kind = .Cat then { c with scared := 0 } else c)

def biteBackTick (g : Game) : Game :=
  if g.biteBackTicks > 0 then
    let gA := { g with biteBackTicks := g.biteBackTicks - 1 }
    if gA.biteBackTicks = 0 then gA.clearScaredCats else gA
  else g

def shieldTick (g : Game) : Game :=
  if g.shieldTicks > 0 then { g with shieldTicks := g.shieldTicks - 1 } else g

def speedTick (g : Game) : Game :=
  if g.speedTicks > 0 then { g with speedTicks := g.speedTicks - 1 } else g

def cooldownTick (g : Game) : Game :=
  if g.bootsCooldown > 0 then { g with bootsCooldown := g.bootsCooldown - 1 } else g

def tickEffects (g : Game) : Game :=
  g.biteBackTick.shieldTick.speedTick.cooldownTick

def nextTick (t : Nat) : Nat :=
  if t + 1 < U32_BOUND then t + 1 else 0

def clearEvents (g : Game) : Game :=
  { g with events := [] }

def startStep (g : Game) (action : Action) : Game :=
  { g with events := [], tick := nextTick g.tick, lastAction := action }

def applyAction (g : Game) (action : Action) : Game :=
  match action with
  | .Move dir => g.doMove dir
  | .Jump dir => g.doJump dir
  | .Wait => g

def winCheck (g : Game) : Game :=
  if g.crumbsRemaining = 0 then
    ({ g.emit .LevelCleared with status := .Won })
  else g

def liveFinish (g : Game) : Game :=
  winCheck g.tickEffects

def finishAfterCreatures (g : Game) : Game :=
  if g.status ≠ Status.Playing then g else g.liveFinish

def finishStep (g : Game) : Game :=
  finishAfterCreatures g.moveCreatures

def branchAfterAction (g : Game) : Game :=
  if g.status ≠ Status.Playing then g else g.finishStep

def stepAfterAction (g : Game) (action : Action) : Game :=
  branchAfterAction (applyAction (startStep g action) action)

def step (g : Game) (action : Action) : Game :=
  if g.status ≠ Status.Playing then g.clearEvents
  else g.stepAfterAction action

end Game

end LdltBym
