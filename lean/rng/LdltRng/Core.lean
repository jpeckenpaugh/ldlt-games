import Init.Omega

/-!
# Formal model of `ldlt-rng`'s SplitMix64 generator

This module mirrors the public deterministic surface of
`crates/ldlt-rng/src/lib.rs`:

* the constants `GAMMA`, `MUL_A`, and `MUL_B`,
* the one-word `SplitMix64` state,
* `new`, `fromState`, `state`, `setState`, `skip`, and `nextU64`,
* `nextBounded` with the exact rejection rule of the crate.

Rust's generator methods mutate `&mut self`.  The Lean model is purely
functional: operations return the updated generator explicitly.  `setState`
and `skip` return a new generator; callers thread the result as they would
thread the Rust value.  All `UInt64` arithmetic is wrapping, matching Rust's
`u64` arithmetic.

`nextBounded` in Rust loops until a draw is accepted.  Because termination of
rejection sampling is not structurally obvious (and would require a
probabilistic argument for all seeds/bounds), the Lean model takes an explicit
`fuel : Nat` and returns `Option (SplitMix64 × UInt64)`.  `some` means the loop
accepted within `fuel` draws; `none` means it did not finish within the fuel.
`bound = 0` also returns `none`, modeling the Rust panic, and `bound = 1`
returns `some (rng, 0)` without consuming a draw.
-/

namespace LdltRng

/-- The SplitMix64 state increment (the 64-bit golden-ratio constant). -/
def GAMMA : UInt64 := 0x9E3779B97F4A7C15

/-- The first SplitMix64 finalizer multiplier. -/
def MUL_A : UInt64 := 0xBF58476D1CE4E5B9

/-- The second SplitMix64 finalizer multiplier. -/
def MUL_B : UInt64 := 0x94D049BB133111EB

/-- A deterministic SplitMix64 generator holding one raw `u64` state word. -/
structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace SplitMix64

/-- Creates a generator whose state starts at `seed`. -/
def new (seed : UInt64) : SplitMix64 := ⟨seed⟩

/-- Creates a generator from a raw internal state value. -/
def fromState (state : UInt64) : SplitMix64 := ⟨state⟩

/-- Replaces the raw state, repositioning the generator. -/
def setState (rng : SplitMix64) (state : UInt64) : SplitMix64 :=
  { rng with state := state }

/-- Advances the state as if `steps` draws had been made, without producing
output. -/
def skip (rng : SplitMix64) (steps : UInt64) : SplitMix64 :=
  ⟨rng.state + GAMMA * steps⟩

/-- One SplitMix64 step, returning the updated generator and the output. -/
def nextU64 (rng : SplitMix64) : SplitMix64 × UInt64 :=
  let state' := rng.state + GAMMA
  let z1 := (state' ^^^ (state' >>> 30)) * MUL_A
  let z2 := (z1 ^^^ (z1 >>> 27)) * MUL_B
  (⟨state'⟩, z2 ^^^ (z2 >>> 31))

/-- The rejection threshold `2^64 mod bound`, computed as
`bound.wrapping_neg() % bound` exactly as the crate does.  It is only used
when `bound > 1`. -/
def threshold (bound : UInt64) : UInt64 :=
  (-bound) % bound

/-- The rejection-sampling loop, instrumented with an explicit fuel count. -/
def nextBoundedLoop (fuel : Nat) (rng : SplitMix64) (bound threshold : UInt64) :
    Option (SplitMix64 × UInt64) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let (rng', value) := rng.nextU64
      if value >= threshold then
        some (rng', value % bound)
      else
        nextBoundedLoop fuel rng' bound threshold

/-- Returns an unbiased value in `0..bound` using rejection sampling.

* `bound = 0` returns `none` (the Rust API panics).
* `bound = 1` returns `some (rng, 0)` without consuming a draw.
* Otherwise each call draws `nextU64`; a draw below `threshold bound` is
  rejected and the loop continues, while an accepted draw `r` yields `r % bound`.
-/
def nextBounded (rng : SplitMix64) (bound : UInt64) (fuel : Nat) :
    Option (SplitMix64 × UInt64) :=
  if bound = 0 then
    none
  else if bound = 1 then
    some (rng, 0)
  else
    nextBoundedLoop fuel rng bound (threshold bound)

end SplitMix64

end LdltRng
