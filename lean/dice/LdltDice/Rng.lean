/-!
# Deterministic SplitMix64 and bounded sampling

This file mirrors the shared generator in `crates/ldlt-rng/src/lib.rs` as used
by `ldlt-dice`: 64-bit wrapping state arithmetic, the SplitMix64 finalizer, and
the unbiased rejection-sampling algorithm of `next_bounded`.

The crate's rejection loop is mathematically terminating but not structurally
recursive.  The Lean model bounds the loop with explicit fuel
(`BOUNDED_FUEL = 1024` draws per bounded sample).  A `some` result therefore
describes exactly one execution of the Rust loop, and every proven property is
stated for successful bounded draws.  For the dice bounds (`2..=255`) the
rejection threshold is below 255, so the conformance corpus never comes close
to exhausting the fuel.
-/

namespace LdltDice

/-- The SplitMix64 state increment (`GAMMA` in `ldlt-rng`). -/
def GAMMA : UInt64 := 0x9E3779B97F4A7C15

/-- The first SplitMix64 finalizer multiplier (`MUL_A` in `ldlt-rng`). -/
def MUL_A : UInt64 := 0xBF58476D1CE4E5B9

/-- The second SplitMix64 finalizer multiplier (`MUL_B` in `ldlt-rng`). -/
def MUL_B : UInt64 := 0x94D049BB133111EB

/-- Fuel available for one rejection-sampling call in the model. -/
def BOUNDED_FUEL : Nat := 1024

/-- A SplitMix64 generator holding one 64-bit raw state word. -/
structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace SplitMix64

/-- Creates a generator starting at `seed`. -/
def new (seed : UInt64) : SplitMix64 :=
  { state := seed }

/-- Advances the state and applies the SplitMix64 finalizer. -/
def nextU64 (s : SplitMix64) : UInt64 × SplitMix64 :=
  let st := s.state + GAMMA
  let z1 := (st ^^^ (st >>> 30)) * MUL_A
  let z2 := (z1 ^^^ (z1 >>> 27)) * MUL_B
  (z2 ^^^ (z2 >>> 31), { state := st })

/-- Bounded rejection sampling with explicit draw fuel.

Matches `SplitMix64::next_bounded`:

* `bound = 0` is the Rust panic case and returns `none` here.
* `bound = 1` returns `0` without consuming a draw.
* otherwise draws `next_u64` until the value is at least
  `threshold = bound.wrapping_neg() % bound`, then returns `value % bound`.

Each rejected draw consumes one unit of fuel; accepted draws also consume one
unit because the recursive step is taken before acceptance is checked. -/
def nextBoundedFuel (bound : UInt64) : Nat → SplitMix64 → Option (UInt64 × SplitMix64)
  | 0, s =>
      if bound = 0 then none
      else if bound = 1 then some (0, s)
      else none
  | fuel + 1, s =>
      if bound = 0 then none
      else if bound = 1 then some (0, s)
      else
        let threshold := (0 - bound) % bound
        let (v, s') := s.nextU64
        if v >= threshold then some (v % bound, s')
        else nextBoundedFuel bound fuel s'

/-- Model of `next_bounded` with `BOUNDED_FUEL` draws available. -/
def nextBounded (bound : UInt64) (s : SplitMix64) : Option (UInt64 × SplitMix64) :=
  nextBoundedFuel bound BOUNDED_FUEL s

/-- Any successful bounded draw is strictly below the bound. -/
theorem nextBoundedFuel_spec (bound : UInt64) (hb : bound ≠ 0) :
    ∀ (fuel : Nat) (s : SplitMix64) (v : UInt64) (s' : SplitMix64),
      nextBoundedFuel bound fuel s = some (v, s') → v < bound := by
  intro fuel
  induction fuel with
  | zero =>
      intro s v s' h
      simp only [nextBoundedFuel] at h
      by_cases h0 : bound = 0
      · simp [h0] at h
      · simp [h0] at h
        by_cases h1 : bound = 1
        · simp [h1] at h
          obtain ⟨hv, _⟩ := h
          subst hv
          rw [h1]
          decide
        · simp [h1] at h
  | succ fuel ih =>
      intro s v s' h
      simp only [nextBoundedFuel] at h
      by_cases h0 : bound = 0
      · simp [h0] at h
      · simp [h0] at h
        by_cases h1 : bound = 1
        · simp [h1] at h
          obtain ⟨hv, _⟩ := h
          subst hv
          rw [h1]
          decide
        · simp [h1] at h
          by_cases hacc : (-bound) % bound ≤ (s.nextU64).1
          · simp [hacc] at h
            obtain ⟨hv, _⟩ := h
            subst hv
            exact UInt64.mod_lt (s.nextU64).1 (UInt64.pos_iff_ne_zero.mpr hb)
          · simp [hacc] at h
            exact ih (s.nextU64).2 v s' h

theorem nextBounded_spec {bound : UInt64} (hb : bound ≠ 0)
    {s s' : SplitMix64} {v : UInt64}
    (h : s.nextBounded bound = some (v, s')) : v < bound :=
  nextBoundedFuel_spec bound hb BOUNDED_FUEL s v s' h

end SplitMix64

end LdltDice
