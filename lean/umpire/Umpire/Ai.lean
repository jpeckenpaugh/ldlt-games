import Umpire.Types

/-!
# Seeded, coordinate-addressed AI

Mirrors `crates/ldlt-umpire/src/ai.rs`:

```text
ai = splitmix64(seed ^ round ^ PURPOSE_RPS_AI) % 3
```

All arithmetic is wrapping 64-bit arithmetic. The AI is a pure function of
`(seed, round)`; there is no draw order or ambient entropy.
-/


namespace Umpire

/-- Domain separator `"RPS_AI_1"`. -/
def PURPOSE_RPS_AI : UInt64 := 0x5250535f41495f31

/-- SplitMix64 output finalizer with 64-bit wrapping arithmetic. -/
def splitmix64 (x : UInt64) : UInt64 :=
  let x := x + 0x9E3779B97F4A7C15
  let z := x
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Deterministic AI move for `round` of a match with `seed`. -/
def aiMove (seed : UInt64) (round : Nat) : Move :=
  let mixed := splitmix64 (seed ^^^ UInt64.ofNat round ^^^ PURPOSE_RPS_AI)
  if mixed % 3 == 0 then .rock
  else if mixed % 3 == 1 then .paper
  else .scissors

/-- Every derived AI move is one of the three legal moves. -/
theorem aiMove_in_range (seed : UInt64) (round : Nat) :
    aiMove seed round = .rock ∨ aiMove seed round = .paper ∨
      aiMove seed round = .scissors := by
  cases aiMove seed round <;> simp

/-- The AI is deterministic (functional). -/
theorem aiMove_deterministic (seed : UInt64) (round : Nat) :
    aiMove seed round = aiMove seed round := rfl

end Umpire
