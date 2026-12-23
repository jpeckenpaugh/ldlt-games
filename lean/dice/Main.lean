import Std
import LdltDice

/-!
# Rust/Lean conformance oracle for `ldlt-dice`

Emits a deterministic report covering constructors and validation errors,
golden SplitMix64/die/pool roll vectors across seeds, sums and accessors,
scripted replay success/failure/reset/iteration, and pool/script capacity
boundaries.  `rust_conformance/src/main.rs` emits the exact same report
directly from the Rust crate; `check_conformance.sh` diffs them byte for byte.
-/

open LdltDice

namespace DiceConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def hexDigitUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

def hex64 (x : UInt64) : String :=
  let rec go (n : Nat) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => go (n / 16) k (hexDigitUpper (n % 16) :: acc)
  String.ofList (go x.toNat 16 [])

def fmtU8List (xs : List UInt8) : String :=
  if xs.isEmpty then "-"
  else String.intercalate "," (xs.map (fun x => toString x.toNat))

def fmtHexList (xs : List UInt64) : String :=
  if xs.isEmpty then "-"
  else String.intercalate "," (xs.map hex64)

def fmtOptU8 : Option UInt8 → String
  | none => "none"
  | some v => s!"some({v.toNat})"

def fmtDieOpt : Option Die → String
  | none => "none"
  | some d => s!"some(sides={d.sides.toNat})"

def fmtDiceOpt : Option Dice → String
  | none => "none"
  | some d => s!"some(count={d.count.toNat},sides={d.sides.toNat})"

def fmtDiceDie : Option Dice → String
  | none => "none"
  | some d => s!"some(sides={d.die.sides.toNat})"

def fmtScriptOpt : Option ScriptedRolls → String
  | none => "none"
  | some s => s!"some(len={s.len})"

def fmtScriptStep : Option (UInt8 × ScriptedRolls) → String
  | none => "none"
  | some (v, s) =>
      s!"some({v.toNat}) position={s.position} remaining={s.remaining} finished={boolStr s.isFinished}"

def splitmixDraws (n : Nat) (rng : SplitMix64) : List UInt64 × SplitMix64 :=
  match n with
  | 0 => ([], rng)
  | k + 1 =>
      let (v, rng') := rng.nextU64
      let (vs, rng'') := splitmixDraws k rng'
      (v :: vs, rng'')

def dieSummary : Option (List UInt8 × SplitMix64) → String
  | none => "none"
  | some (faces, rng) => s!"rolls={fmtU8List faces} state={hex64 rng.state}"

def poolSummary : Option (Rolls × SplitMix64) → String
  | none => "none"
  | some (r, rng) =>
      s!"rolls={fmtU8List r.values} sum={r.sum} state={hex64 rng.state}"

def rollDieAcc (d : Die) (p : Option (List UInt8 × SplitMix64)) :
    Option (List UInt8 × SplitMix64) :=
  match p with
  | none => none
  | some (acc, rng) =>
      match d.roll? rng with
      | none => none
      | some (face, rng') => some (acc ++ [face], rng')

def rollPoolAcc (d : Dice) (p : Option (List UInt8 × SplitMix64)) :
    Option (List UInt8 × SplitMix64) :=
  match p with
  | none => none
  | some (acc, rng) =>
      match d.roll? rng with
      | none => none
      | some (rolls, rng') => some (acc ++ rolls.values, rng')

def rollPoolNewAcc (count sides : UInt8)
    (p : Option (List UInt8 × SplitMix64)) : Option (List UInt8 × SplitMix64) :=
  match Dice.new count sides with
  | none => none
  | some d => rollPoolAcc d p

def mixedStream (seed : UInt64) : Option (List UInt8 × SplitMix64) :=
  let start : Option (List UInt8 × SplitMix64) := some ([], SplitMix64.new seed)
  let s1 := rollDieAcc Die.d6 start
  let s2 := rollDieAcc Die.d20 s1
  let s3 := rollPoolNewAcc 2 6 s2
  let s4 := rollPoolNewAcc 3 20 s3
  let s5 := rollPoolNewAcc 4 8 s4
  rollPoolNewAcc 16 255 s5

inductive ScriptAction where
  | roll (sides : UInt8)
  | next
  | reset

def runScriptActions (name : String) (s : ScriptedRolls) :
    List ScriptAction → List String
  | [] => []
  | a :: rest =>
      match a with
      | .roll sides =>
          let res := s.roll sides
          let line := s!"{name} roll sides={sides.toNat} -> {fmtScriptStep res}"
          match res with
          | none => line :: runScriptActions name s rest
          | some (_, s') => line :: runScriptActions name s' rest
      | .next =>
          let res := s.next
          let line := s!"{name} next -> {fmtScriptStep res}"
          match res with
          | none => line :: runScriptActions name s rest
          | some (_, s') => line :: runScriptActions name s' rest
      | .reset =>
          let s' := s.reset
          let line :=
            s!"{name} reset position={s'.position} remaining={s'.remaining} finished={boolStr s'.isFinished}"
          line :: runScriptActions name s' rest

def constructorLines : List String :=
  let dieSides : List UInt8 := [0, 1, 2, 3, 6, 20, 255]
  let dieLines := dieSides.map (fun s =>
    s!"die_new sides={s.toNat} -> {fmtDieOpt (Die.new s)}")
  let dieStd :=
    [ s!"die_d6 sides={Die.d6.sides.toNat}",
      s!"die_d20 sides={Die.d20.sides.toNat}",
      s!"die_default sides={Die.d6.sides.toNat}" ]
  let diceCounts : List UInt8 := [0, 1, 2, 15, 16, 17, 255]
  let diceCountLines := diceCounts.map (fun c =>
    s!"dice_new count={c.toNat} sides=6 -> {fmtDiceOpt (Dice.new c 6)}")
  let diceSides : List UInt8 := [0, 1, 2, 6, 20, 255]
  let diceSideLines := diceSides.map (fun s =>
    s!"dice_new count=1 sides={s.toNat} -> {fmtDiceOpt (Dice.new 1 s)}")
  let diceBoundary :=
    [ s!"dice_new count=16 sides=255 -> {fmtDiceOpt (Dice.new 16 255)}",
      s!"dice_new count=17 sides=255 -> {fmtDiceOpt (Dice.new 17 255)}",
      s!"dice_new count=255 sides=255 -> {fmtDiceOpt (Dice.new 255 255)}" ]
  let diceStd :=
    [ s!"dice_d6 count={Dice.d6.count.toNat} sides={Dice.d6.sides.toNat}",
      s!"dice_d20 count={Dice.d20.count.toNat} sides={Dice.d20.sides.toNat}",
      s!"dice_default count={Dice.d6.count.toNat} sides={Dice.d6.sides.toNat}" ]
  let dieShape :=
    [ s!"dice_die count=5 sides=8 -> {fmtDiceDie (Dice.new 5 8)}",
      s!"dice_d6_die sides={Dice.d6.die.sides.toNat}",
      s!"dice_d20_die sides={Dice.d20.die.sides.toNat}" ]
  let scriptedCap :=
    [ s!"scripted_from_slice len=0 -> {fmtScriptOpt (ScriptedRolls.fromSlice [])}",
      s!"scripted_from_slice len=1 -> {fmtScriptOpt (ScriptedRolls.fromSlice [3])}",
      s!"scripted_from_slice len=256 -> {fmtScriptOpt (ScriptedRolls.fromSlice (List.replicate 256 3))}",
      s!"scripted_from_slice len=257 -> {fmtScriptOpt (ScriptedRolls.fromSlice (List.replicate 257 3))}" ]
  let scriptedEmpty :=
    s!"scripted_empty len={ScriptedRolls.empty.len} empty={boolStr ScriptedRolls.empty.isEmpty} remaining={ScriptedRolls.empty.remaining} position={ScriptedRolls.empty.position} finished={boolStr ScriptedRolls.empty.isFinished}"
  dieLines ++ dieStd ++ diceCountLines ++ diceSideLines ++ diceBoundary ++
    diceStd ++ dieShape ++ scriptedCap ++ [scriptedEmpty]

def seeds : List UInt64 :=
  [0, 1, 42, 99, 0x1234, 0xDEADBEEFCAFEBABE, 0xFFFFFFFFFFFFFFFF]

def goldenLinesFor (seed : UInt64) : List String :=
  let seedStr := hex64 seed
  let sm := splitmixDraws 3 (SplitMix64.new seed)
  let smLine :=
    s!"splitmix seed={seedStr} draws={fmtHexList sm.1} state={hex64 sm.2.state}"
  let d6Line :=
    s!"die_d6 seed={seedStr} {dieSummary (dieRolls Die.d6 5 (SplitMix64.new seed))}"
  let d20Line :=
    s!"die_d20 seed={seedStr} {dieSummary (dieRolls Die.d20 5 (SplitMix64.new seed))}"
  let p2d6 := s!"dice_2d6 seed={seedStr} {poolSummary (rollPool? 2 6 seed)}"
  let p5d6 := s!"dice_5d6 seed={seedStr} {poolSummary (rollPool? 5 6 seed)}"
  let p3d20 := s!"dice_3d20 seed={seedStr} {poolSummary (rollPool? 3 20 seed)}"
  let mixed := s!"mixed_stream seed={seedStr} {dieSummary (mixedStream seed)}"
  [smLine, d6Line, d20Line, p2d6, p5d6, p3d20, mixed]

def goldenLines : List String :=
  seeds.flatMap goldenLinesFor

def poolBoundaryLines : List String :=
  [0, 42].flatMap (fun seed =>
    let seedStr := hex64 seed
    [ s!"pool_1d2 seed={seedStr} {poolSummary (rollPool? 1 2 seed)}",
      s!"pool_16d2 seed={seedStr} {poolSummary (rollPool? 16 2 seed)}",
      s!"pool_16d255 seed={seedStr} {poolSummary (rollPool? 16 255 seed)}" ])

def rollsLines : List String :=
  let empty := Rolls.new
  let emptyLine :=
    s!"rolls_new len={empty.len} empty={boolStr empty.isEmpty} sum={empty.sum} total={empty.total} get0={fmtOptU8 (empty.get 0)} iter={fmtU8List empty.iter}"
  let res := rollPool? 5 6 0
  let detail :=
    match res with
    | none => "none"
    | some (r, _) =>
        s!"len={r.len} empty={boolStr r.isEmpty} slice={fmtU8List r.values} iter={fmtU8List r.iter} get0={fmtOptU8 (r.get 0)} get4={fmtOptU8 (r.get 4)} get5={fmtOptU8 (r.get 5)} index0={r.idx 0} index3={r.idx 3} sum={r.sum} total={r.total}"
  let sumVal := match res with | none => 0 | some (r, _) => r.sum
  let reverseSum := match res with
    | none => 0
    | some (r, _) => Rolls.sumFaces r.values.reverse
  let permSum := match res with
    | none => 0
    | some (r, _) => Rolls.sumFaces [r.idx 4, r.idx 3, r.idx 2, r.idx 1, r.idx 0]
  let orderLine :=
    s!"rolls_sum_order seed=0 sum={sumVal} reverse_sum={reverseSum} perm_sum={permSum}"
  [emptyLine, s!"rolls_5d6 seed=0 {detail}", orderLine]

def scriptedLines : List String :=
  let replayLines :=
    match ScriptedRolls.fromSlice [2, 1, 2, 5, 2] with
    | none => ["scripted_replay from_slice=none"]
    | some s =>
        let init :=
          s!"scripted_replay init len={s.len} empty={boolStr s.isEmpty} remaining={s.remaining} position={s.position} finished={boolStr s.isFinished}"
        let actions : List ScriptAction :=
          [.roll 6, .roll 6, .roll 6, .roll 6, .roll 6, .roll 6, .next, .reset]
        let trace := runScriptActions "scripted_replay" s actions
        let replayLine :=
          match scriptRolls s.reset 6 5 with
          | none => "scripted_replay after_reset=none"
          | some (faces, s') =>
              s!"scripted_replay after_reset values={fmtU8List faces} position={s'.position} remaining={s'.remaining} finished={boolStr s'.isFinished}"
        let resetTwice :=
          s!"scripted_replay reset_twice_equal={boolStr (decide (s.reset.reset = s.reset))}"
        init :: trace ++ [replayLine, resetTwice]
  let invalidLines :=
    match ScriptedRolls.fromSlice [0, 7, 6, 1] with
    | none => ["scripted_invalid from_slice=none"]
    | some s =>
        let init :=
          s!"scripted_invalid init len={s.len} remaining={s.remaining} position={s.position}"
        let attempts := [6, 8, 1, 0].map (fun sides =>
          let res := s.roll sides
          s!"scripted_invalid roll sides={sides.toNat} -> {fmtScriptStep res}")
        init :: attempts
  let retryLines :=
    match ScriptedRolls.fromSlice [5, 7, 6, 1] with
    | none => ["scripted_retry from_slice=none"]
    | some s =>
        let actions : List ScriptAction :=
          [.roll 6, .roll 6, .roll 8, .next, .next, .next, .roll 6]
        runScriptActions "scripted_retry" s actions
  let iterLines :=
    match ScriptedRolls.fromSlice [1, 2, 3] with
    | none => ["scripted_iter from_slice=none"]
    | some s =>
        let init :=
          s!"scripted_iter init len={s.len} remaining={s.remaining} position={s.position} finished={boolStr s.isFinished}"
        let actions : List ScriptAction := [.next, .next, .next, .next, .reset]
        let trace := runScriptActions "scripted_iter" s actions
        let collectLine :=
          match scriptNexts s 3 with
          | none => "scripted_iter collect=none"
          | some (faces, s') =>
              s!"scripted_iter collect values={fmtU8List faces} position={s'.position} remaining={s'.remaining} finished={boolStr s'.isFinished}"
        init :: trace ++ [collectLine]
  let capLines :=
    match ScriptedRolls.fromSlice (List.replicate 256 3) with
    | none => ["scripted_capacity from_slice=none"]
    | some s =>
        let init :=
          s!"scripted_capacity len={s.len} remaining={s.remaining} position={s.position} finished={boolStr s.isFinished}"
        let actions : List ScriptAction := [.roll 6, .reset]
        init :: runScriptActions "scripted_capacity" s actions
  let replayDiceLine :=
    match rollPool? 5 6 0 with
    | none => "scripted_replay_dice seed=0 pool=none"
    | some (rolls, _) =>
        match ScriptedRolls.fromSlice rolls.values with
        | none => "scripted_replay_dice seed=0 from_slice=none"
        | some s =>
            match scriptRolls s 6 5 with
            | none => "scripted_replay_dice seed=0 replay=none"
            | some (faces, s') =>
                s!"scripted_replay_dice seed=0 rolls={fmtU8List rolls.values} replay={fmtU8List faces} finished={boolStr s'.isFinished}"
  let resetDetLine :=
    match ScriptedRolls.fromSlice [2, 1, 2, 5, 2] with
    | none => "scripted_reset_deterministic from_slice=none"
    | some s =>
        match scriptRolls s 6 3 with
        | none => "scripted_reset_deterministic consume=none"
        | some (_, s3) =>
            let r := s3.reset
            let replayStr :=
              match scriptRolls r 6 5 with
              | none => "none"
              | some (faces, _) => fmtU8List faces
            s!"scripted_reset_deterministic consumed=3 position={r.position} remaining={r.remaining} finished={boolStr r.isFinished} replay={replayStr} reset_twice_equal={boolStr (decide (r.reset = r))}"
  replayLines ++ invalidLines ++ retryLines ++ iterLines ++ capLines ++
    [replayDiceLine, resetDetLine]

def reportLines : List String :=
  ["dice_conformance report v1", "[constructors]"] ++ constructorLines ++
  ["[golden]"] ++ goldenLines ++ poolBoundaryLines ++
  ["[rolls]"] ++ rollsLines ++
  ["[scripted]"] ++ scriptedLines

def report : String :=
  String.intercalate "\n" reportLines ++ "\n"

end DiceConformance

def main : IO Unit :=
  IO.print DiceConformance.report
