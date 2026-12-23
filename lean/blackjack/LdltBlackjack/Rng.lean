import Std
import Init.Omega

/-!
# Deterministic SplitMix64 for the `ldlt-blackjack` model

Mirrors the state and output contract of `crates/ldlt-rng/src/lib.rs`:
SplitMix64 finalizer, unbiased rejection-sampled `next_bounded`, and the exact
golden stream.  The rejection loop is given an explicit fuel bound; the
conformance corpus never exhausts it and the proofs state range properties for
both successful draws and the bounded fallback.
-/

namespace LdltBlackjack

/-- Bound on consecutive rejection-sampling draws. -/
def NEXT_BOUNDED_FUEL : Nat := 2048

/-- Raw SplitMix64 generator state. -/
structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace SplitMix64

def new (seed : UInt64) : SplitMix64 := { state := seed }

def gamma : UInt64 := 0x9E3779B97F4A7C15
def mulA : UInt64 := 0xBF58476D1CE4E5B9
def mulB : UInt64 := 0x94D049BB133111EB

/-- Matches `SplitMix64::next_u64`: advance state then mix. -/
def nextU64 (s : SplitMix64) : UInt64 × SplitMix64 :=
  let st := s.state + gamma
  let z0 := st
  let z1 := (z0 ^^^ (z0 >>> 30)) * mulA
  let z2 := (z1 ^^^ (z1 >>> 27)) * mulB
  (z2 ^^^ (z2 >>> 31), { state := st })

/-- Fueled rejection-sampling bounded draw matching `next_bounded`.
`bound = 0` is outside the caller contract and returns `none`. -/
def nextBoundedFuel (bound fuel : Nat) (s : SplitMix64) : Option (Nat × SplitMix64) :=
  match bound with
  | 0 => none
  | 1 => some (0, s)
  | b + 2 =>
      match fuel with
      | 0 => none
      | k + 1 =>
          let (v, s') := s.nextU64
          let boundU : UInt64 := UInt64.ofNat (b + 2)
          let threshold : UInt64 := (0 - boundU) % boundU
          if threshold ≤ v then
            some (v.toNat % (b + 2), s')
          else
            nextBoundedFuel (b + 2) k s'

/-- Bounded-draw wrapper with the crate's fuel bound.  If the fuel were ever
exhausted the fallback returns `0` without changing state; conformance and
reachable execution do not reach that case. -/
def nextBounded (s : SplitMix64) (bound : Nat) : Nat × SplitMix64 :=
  if bound ≤ 1 then
    (0, s)
  else
    match nextBoundedFuel bound NEXT_BOUNDED_FUEL s with
    | some (v, s') => (v, s')
    | none => (0, s)

theorem nextBoundedFuel_lt {bound : Nat} (hb : 0 < bound)
    {fuel : Nat} {s : SplitMix64} {v : Nat} {s' : SplitMix64}
    (h : nextBoundedFuel bound fuel s = some (v, s')) : v < bound := by
  match bound with
  | 0 => omega
  | 1 =>
      simp [nextBoundedFuel] at h
      omega
  | b + 2 =>
      induction fuel generalizing s with
      | zero =>
          simp [nextBoundedFuel] at h
      | succ k ih =>
          unfold nextBoundedFuel at h
          dsimp only at h
          split at h
          · rename_i hle
            injection h with hidden
            injection hidden with hv hv'
            subst hv
            exact Nat.mod_lt _ (by omega)
          · exact ih h

theorem nextBounded_lt (s : SplitMix64) {bound : Nat} (hb : 0 < bound) :
    (s.nextBounded bound).1 < bound := by
  unfold nextBounded
  by_cases hle : bound ≤ 1
  · simp only [hle, ite_true]
    omega
  · simp only [hle, ite_false]
    cases h : nextBoundedFuel bound NEXT_BOUNDED_FUEL s with
    | none => simp; omega
    | some p =>
        rcases p with ⟨v, s'⟩
        simp only
        exact nextBoundedFuel_lt hb h

theorem nextBounded_one (s : SplitMix64) :
    s.nextBounded 1 = (0, s) := by
  simp [nextBounded]

theorem nextU64_state (s : SplitMix64) :
    (s.nextU64).2.state = s.state + gamma := rfl

/-- Golden first outputs for seed 0 (kernel-checked). -/
theorem nextU64_seed0_first :
    (SplitMix64.new 0).nextU64.1 = 0xE220A8397B1DCDAF := by decide

theorem nextU64_seed0_state_after_one :
    (SplitMix64.new 0).nextU64.2.state = 0x9E3779B97F4A7C15 := by decide

end SplitMix64

end LdltBlackjack
