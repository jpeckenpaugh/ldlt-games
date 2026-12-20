import Std
import LdltMines

/-!
# Rust/Lean conformance oracle for `ldlt-mines`

Emits a deterministic report covering:
1. seeded construction via SplitMix64 (including clamping and goldens),
2. every `from_mine_mask` board with 0, 1, or 2 bombs: construction key,
   observation, and action mask,
3. every action (Reveal/Flag on cells 0..65) applied to every such board,
4. scripted multi-step traces for relocation, flags, cascades, strikes,
   shielded rules, wins, losses, full-mine fixtures, and terminal rejects.

`rust_conformance` in `lean/mines/rust_conformance` produces the same report
directly from the Rust crate; `check_conformance.sh` diffs the two outputs.
-/

open LdltMines

namespace MinesConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def actionKindString : ActionType → String
  | .Reveal => "reveal"
  | .Flag => "flag"

def actionString (a : Action) : String :=
  s!"{actionKindString a.actionType}:{a.cell}"

def resultString (r : StepResult) : String :=
  s!"valid={boolStr r.validMove},new={r.newlyRevealed},hit={boolStr r.hitBomb},term={boolStr r.terminal},won={boolStr r.won}"

def boardKey (b : BoardState) : String :=
  let adj := String.intercalate "," ((List.range 64).map (fun i => toString (adjAt b.adjCounts i)))
  s!"seed={b.seed}|nb={b.numBombs}|mc={b.moveCount}|st={b.strikes}|ms={b.rules.maxStrikes}|mine={b.mineMask}|adj={adj}|rev={b.revealedMask}|flag={b.flaggedMask}|det={b.detonatedMask}|term={boolStr b.isTerminal}|won={boolStr b.isWon}"

def obsToken (v : Float) : String :=
  if v == -2.0 then "D"
  else if v == -0.5 then "F"
  else if v == -1.0 then "H"
  else
    match (List.range 9).find? (fun n => v == n.toFloat / 10.0) with
    | some n => s!"E{n}"
    | none => "?"

def obsString (b : BoardState) : String :=
  String.intercalate "," (b.observation.map obsToken)

def maskToken (v : Float) : String :=
  if v == 1.0 then "1"
  else if v == 0.0 then "0"
  else "?"

def maskString (b : BoardState) : String :=
  String.intercalate "" (b.actionMask.map maskToken)

/-! ## FNV-1a 64-bit line digest (matches Rust wrapping arithmetic) -/

def fnvInit : UInt64 := 0xcbf29ce484222325

def fnvStep (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * 0x100000001b3

def fnvString (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl fnvStep h

def fnvLine (h : UInt64) (s : String) : UInt64 :=
  fnvString (fnvString h s) "\n"

/-! ## Exhaustive small-mask enumeration -/

def masksUpToTwo : List Nat :=
  0 ::
  ((List.range 64).map bit) ++
  (List.range 64).flatMap (fun i =>
    (List.range 64).filterMap (fun j =>
      if i < j then some (bit i ||| bit j) else none))

def seedBombCounts : List Nat := [0, 1, 2, 3, 5, 8, 10, 20, 32, 63, 64, 200]

def seedRules : List Nat := [1, 3]

def seedInputs : List (UInt64 × Nat) :=
  ((List.range 17).map UInt64.ofNat ++
    [0x0123456789ABCDEF, 0xFFFFFFFFFFFFFFFF]).flatMap (fun seed =>
      seedBombCounts.map (fun bombs => (seed, bombs)))

def seededCases : List (UInt64 × Nat × Nat) :=
  seedInputs.flatMap (fun (seed, bombs) =>
    seedRules.map (fun ms => (seed, bombs, ms)))

def goldenCases : List (UInt64 × Nat) :=
  [(42, 10), (6, 1), (1, 5), (7, 3), (0, 0)]

/-! ## Digest sections -/

def seededBoardLines : List String :=
  seededCases.map (fun (seed, bombs, ms) =>
    let b := BoardState.newSeeded seed bombs ⟨ms⟩
    s!"seed={seed.toNat}|in_bombs={bombs}|ms={ms}|{boardKey b}|obs={obsString b}|amask={maskString b}")

def fromMaskBoardLines : List String :=
  masksUpToTwo.map (fun mask =>
    let b := BoardState.fromMineMask mask ⟨1⟩
    s!"in_mask={mask}|{boardKey b}|obs={obsString b}|amask={maskString b}")

def transitionLines : List String :=
  masksUpToTwo.flatMap (fun mask =>
    let b := BoardState.fromMineMask mask ⟨1⟩
    [ActionType.Reveal, ActionType.Flag].flatMap (fun kind =>
      (List.range 66).map (fun cell =>
        let a : Action := { actionType := kind, cell := cell }
        let (b', r) := b.step a
        s!"in_mask={mask}|a={actionString a}|r={resultString r}|next={boardKey b'}")))

def digestLines (lines : List String) : UInt64 :=
  lines.foldl fnvLine fnvInit

/-! ## Scripted traces -/

def rev (cell : Nat) : Action := { actionType := .Reveal, cell := cell }
def flg (cell : Nat) : Action := { actionType := .Flag, cell := cell }

def runTrace (name : String) (initial : BoardState) (actions : List Action) :
    List String :=
  let start :=
    s!"trace {name} start|{boardKey initial}|obs={obsString initial}|amask={maskString initial}"
  let rec go (b : BoardState) (acts : List Action) (acc : List String) : List String :=
    match acts with
    | [] => acc.reverse
    | a :: rest =>
      let (b', r) := b.step a
      let line :=
        s!"trace {name} {actionString a} -> {resultString r}|{boardKey b'}|obs={obsString b'}|amask={maskString b'}"
      go b' rest (line :: acc)
  start :: go initial actions []

def traceSeeded (name : String) (seed : UInt64) (bombs ms : Nat) (actions : List Action) :
    List String :=
  runTrace name (BoardState.newSeeded seed bombs ⟨ms⟩) actions

def traceMask (name : String) (mask : Nat) (ms : Nat) (actions : List Action) :
    List String :=
  runTrace name (BoardState.fromMineMask mask ⟨ms⟩) actions

def allCellsRange : List Action := (List.range 64).map rev

def scriptedTraces : List String :=
  traceSeeded "seeded_42_10" 42 10 1
    [rev 27, flg 0, rev 0, flg 0, rev 0, flg 5, rev 5, flg 5, rev 5,
     rev 64, flg 64, flg 255, rev 255, rev 63]
  ++ traceSeeded "seeded_clamp_200" 9 200 1
    [rev 0, flg 1, rev 1, flg 1, rev 1]
  ++ traceSeeded "seeded_zero_bombs" 5 0 1
    [rev 0, rev 1, flg 2]
  ++ traceSeeded "seeded_63_bombs_win" 1234 63 3
    [rev 0, rev 1, flg 2]
  ++ traceMask "mask_single_relocation" (bit 10) 1
    [rev 10, rev 10, flg 0, rev 0, flg 0, rev 0]
  ++ traceMask "mask_flag_before_first_reveal" (bit 5) 1
    [flg 6, rev 5, flg 6, rev 6]
  ++ traceMask "mask_cascade_flag_block" (bit 0 ||| bit 27) 1
    [flg 9, rev 63, rev 9, flg 9, rev 9]
  ++ traceMask "mask_strikes_shielded" (bit 0 ||| bit 1 ||| bit 2) 3
    [rev 8, rev 0, rev 1, rev 1, rev 2, rev 9, flg 10, rev 64]
  ++ traceMask "mask_strike_survive_win" (bit 0) 3
    ([rev 8, rev 0] ++ allCellsRange)
  ++ traceMask "mask_full_unwinnable" FULL64 2
    [rev 0, rev 1, rev 2, flg 0, rev 64]
  ++ traceMask "mask_zero_flag_win" 0 1
    [flg 5, rev 0, flg 5, rev 5, rev 6]
  ++ traceMask "mask_max_zero" (bit 0) 0
    [rev 8, rev 0, rev 1]
  ++ traceMask "mask_flag_reject_reveal" (bit 3) 1
    [flg 3, rev 3, flg 3, rev 3, flg 5, flg 5]

def goldenLines : List String :=
  goldenCases.map (fun (seed, bombs) =>
    let b := BoardState.newSeeded seed bombs ⟨1⟩
    s!"golden seed={seed.toNat}|bombs={bombs}|mask={b.mineMask}")

def reportLines : List String :=
  let seededDigest := digestLines seededBoardLines
  let maskDigest := digestLines fromMaskBoardLines
  let transDigest := digestLines transitionLines
  let scriptedDigest := digestLines scriptedTraces
  [ "mines_conformance v1"
  , s!"seeded_boards {seededBoardLines.length}"
  , s!"seeded_boards_fnv {seededDigest}"
  , s!"from_mask_boards {fromMaskBoardLines.length}"
  , s!"from_mask_boards_fnv {maskDigest}"
  , s!"from_mask_transitions {transitionLines.length}"
  , s!"from_mask_transitions_fnv {transDigest}"
  , s!"scripted_traces {scriptedTraces.length}"
  , s!"scripted_traces_fnv {scriptedDigest}" ] ++
  goldenLines ++ scriptedTraces

def reportString : String :=
  String.intercalate "\n" reportLines ++ "\n"

end MinesConformance

def main : IO Unit := do
  IO.print MinesConformance.reportString
