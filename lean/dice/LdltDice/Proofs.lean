import LdltDice.Scripted

/-!
# Kernel-checked golden vectors and derived invariants

All finite golden facts in this file are checked with Lean's kernel `decide`.
The vectors match the documented crate tests and the Rust conformance oracle.
-/

namespace LdltDice

/-- Roll a single die `n` times, collecting faces in order. -/
def dieRolls (d : Die) : Nat → SplitMix64 → Option (List UInt8 × SplitMix64)
  | 0, rng => some ([], rng)
  | n + 1, rng =>
      match d.roll? rng with
      | none => none
      | some (face, rng') =>
          match dieRolls d n rng' with
          | none => none
          | some (faces, rng'') => some (face :: faces, rng'')

/-- Construct a pool and roll it from a seed. -/
def rollPool? (count sides : UInt8) (seed : UInt64) : Option (Rolls × SplitMix64) :=
  match Dice.new count sides with
  | none => none
  | some d => d.roll? (SplitMix64.new seed)

/-- Roll a script `n` times with face validation. -/
def scriptRolls (s : ScriptedRolls) (sides : UInt8) :
    Nat → Option (List UInt8 × ScriptedRolls)
  | 0 => some ([], s)
  | n + 1 =>
      match s.roll sides with
      | none => none
      | some (face, s') =>
          match scriptRolls s' sides n with
          | none => none
          | some (faces, s'') => some (face :: faces, s'')

/-- Consume a script with the unchecked iterator `next`. -/
def scriptNexts (s : ScriptedRolls) : Nat → Option (List UInt8 × ScriptedRolls)
  | 0 => some ([], s)
  | n + 1 =>
      match s.next with
      | none => none
      | some (face, s') =>
          match scriptNexts s' n with
          | none => none
          | some (faces, s'') => some (face :: faces, s'')

/-! ## SplitMix64 golden vectors -/

theorem golden_nextU64_seed0_first :
    (SplitMix64.new 0).nextU64.1 = 0xE220A8397B1DCDAF := by decide

theorem golden_nextU64_seed0_second :
    (SplitMix64.new 0).nextU64.2.nextU64.1 = 0x6E789E6AA1B965F4 := by decide

theorem golden_nextU64_seed42_first :
    (SplitMix64.new 42).nextU64.1 = 0xBDD732262FEB6E95 := by decide

theorem golden_nextBounded_6_seed0 :
    (SplitMix64.new 0).nextBounded 6 = some (1, { state := 0x9E3779B97F4A7C15 }) := by
  decide

/-! ## Die and pool golden vectors -/

theorem golden_d6_seed0 :
    dieRolls Die.d6 5 (SplitMix64.new 0) =
      some ([2, 1, 2, 5, 2], { state := 0x1715609F7C746C69 }) := by
  decide

theorem golden_d20_seed42 :
    dieRolls Die.d20 3 (SplitMix64.new 42) =
      some ([14, 12, 19], { state := 0xDAA66D2C7DDF7469 }) := by
  decide

theorem golden_5d6_seed0 :
    rollPool? 5 6 0 =
      some (⟨[2, 1, 2, 5, 2]⟩, { state := 0x1715609F7C746C69 }) := by
  decide

theorem golden_3d20_seed42 :
    rollPool? 3 20 42 =
      some (⟨[14, 12, 19]⟩, { state := 0xDAA66D2C7DDF7469 }) := by
  decide

theorem golden_5d6_sum_seed0 :
    (rollPool? 5 6 0).map (fun p => p.1.sum) = some 12 := by
  decide

/-! ## Scripted replay golden vectors -/

theorem golden_scripted_replay :
    (match ScriptedRolls.fromSlice [2, 1, 2, 5, 2] with
      | none => none
      | some s => scriptRolls s 6 5) =
      some ([2, 1, 2, 5, 2], { values := [2, 1, 2, 5, 2], position := 5 }) := by
  decide

theorem golden_scripted_invalid_no_advance :
    let s : ScriptedRolls := { values := [0, 7, 6, 1], position := 0 }
    s.roll 6 = none ∧ s.rollState 6 = (s, none) := by
  decide

theorem golden_scripted_reset_deterministic :
    let s : ScriptedRolls := { values := [2, 1, 2, 5, 2], position := 0 }
    let s3 : ScriptedRolls := { values := [2, 1, 2, 5, 2], position := 3 }
    scriptRolls s 6 3 = some ([2, 1, 2], s3) ∧
      s3.reset = s ∧ s3.reset.reset = s.reset ∧
      scriptRolls s3.reset 6 5 = scriptRolls s 6 5 := by
  decide

theorem golden_scripted_iterator :
    (match ScriptedRolls.fromSlice [2, 1, 2, 5, 2] with
      | none => none
      | some s => scriptNexts s 5) =
      some ([2, 1, 2, 5, 2], { values := [2, 1, 2, 5, 2], position := 5 }) := by
  decide

end LdltDice
