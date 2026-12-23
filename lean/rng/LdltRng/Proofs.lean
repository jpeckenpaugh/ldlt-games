import LdltRng.Core

/-!
# Kernel-checked invariants for `ldlt-rng`

All theorems here are ordinary constructive Lean 4 proofs in Lean core.  No
unproved placeholders, custom axioms, or compiled-evaluator shortcuts are
used; finite golden vectors are checked with kernel `decide`.
-/

namespace LdltRng

namespace SplitMix64

/-! ## State accessors and basic transitions -/

@[simp] theorem new_state (seed : UInt64) : (new seed).state = seed := rfl

@[simp] theorem fromState_state (state : UInt64) : (fromState state).state = state := rfl

@[simp] theorem setState_state (rng : SplitMix64) (state : UInt64) :
    (setState rng state).state = state := rfl

theorem setState_id (rng : SplitMix64) : rng.setState rng.state = rng := by
  cases rng
  rfl

theorem fromState_eq_new (state : UInt64) : fromState state = new state := rfl

@[simp] theorem skip_state (rng : SplitMix64) (steps : UInt64) :
    (skip rng steps).state = rng.state + GAMMA * steps := rfl

theorem skip_zero (rng : SplitMix64) : rng.skip 0 = rng := by
  cases rng with
  | mk s => simp [skip]

theorem skip_after_setState (rng : SplitMix64) (state steps : UInt64) :
    (setState rng state).skip steps = (new state).skip steps := by
  cases rng
  rfl

@[simp] theorem nextU64_state (rng : SplitMix64) :
    rng.nextU64.1.state = rng.state + GAMMA := rfl

theorem nextU64_eq_of_state_eq {a b : SplitMix64} (h : a.state = b.state) :
    a.nextU64 = b.nextU64 := by
  cases a
  cases b
  simp_all

theorem skip_eq_of_state_eq {a b : SplitMix64} (h : a.state = b.state)
    (steps : UInt64) :
    a.skip steps = b.skip steps := by
  cases a
  cases b
  simp_all

theorem nextBounded_eq_of_state_eq {a b : SplitMix64} (h : a.state = b.state)
    (bound : UInt64) (fuel : Nat) :
    a.nextBounded bound fuel = b.nextBounded bound fuel := by
  cases a
  cases b
  simp_all

/-! ## Determinism and step composition -/

theorem nextU64_deterministic (rng : SplitMix64) :
    rng.nextU64 = rng.nextU64 := rfl

theorem skip_composition (rng : SplitMix64) (a b : UInt64) :
    (rng.skip a).skip b = rng.skip (a + b) := by
  cases rng with
  | mk s =>
      simp only [skip, UInt64.mul_add, UInt64.add_assoc]

theorem skip_comm (rng : SplitMix64) (a b : UInt64) :
    (rng.skip a).skip b = (rng.skip b).skip a := by
  rw [skip_composition, skip_composition, UInt64.add_comm]

/-- State after `n` calls to `nextU64`. -/
def advanceN : Nat → SplitMix64 → SplitMix64
  | 0, rng => rng
  | n + 1, rng => (advanceN n rng).nextU64.1

theorem advanceN_zero (rng : SplitMix64) : advanceN 0 rng = rng := rfl

theorem advanceN_succ (n : Nat) (rng : SplitMix64) :
    advanceN (n + 1) rng = (advanceN n rng).nextU64.1 := rfl

/-- `skip n` is exactly `n` state advances, with wrapping `u64` arithmetic. -/
theorem skip_matches_draws (n : Nat) (rng : SplitMix64) :
    advanceN n rng = rng.skip (UInt64.ofNat n) := by
  induction n generalizing rng with
  | zero =>
      simp [advanceN, skip]
  | succ n ih =>
      rw [advanceN_succ, ih rng]
      simp only [nextU64, skip, UInt64.ofNat_add, UInt64.ofNat_one,
        UInt64.mul_add, UInt64.mul_one]
      rw [UInt64.add_assoc]

theorem skip_one_state (rng : SplitMix64) :
    (rng.skip 1).state = rng.nextU64.1.state := by
  simp [skip, nextU64]

/-- For an arbitrary `u64` step count, `skip` matches that many raw draws. -/
theorem skip_matches_draws_u64 (rng : SplitMix64) (steps : UInt64) :
    advanceN steps.toNat rng = rng.skip steps := by
  rw [skip_matches_draws, UInt64.ofNat_toNat]

/-! ## Exact `nextBounded` branches -/

theorem nextBounded_zero (rng : SplitMix64) (fuel : Nat) :
    rng.nextBounded 0 fuel = none := by
  simp [nextBounded]

@[simp] theorem nextBounded_one (rng : SplitMix64) (fuel : Nat) :
    rng.nextBounded 1 fuel = some (rng, 0) := by
  simp [nextBounded]

/-- Bound `1` returns zero and leaves the generator, hence its stream, untouched. -/
theorem nextBounded_one_no_consume (rng : SplitMix64) (fuel : Nat) :
    (rng.nextBounded 1 fuel).map (fun p => (p.1.state, p.2)) =
      some (rng.state, 0) := by
  simp

/-- One step of the rejection loop exposes the exact Rust branch structure. -/
theorem nextBoundedLoop_succ (fuel : Nat) (rng : SplitMix64) (bound threshold : UInt64) :
    nextBoundedLoop (fuel + 1) rng bound threshold =
      let (rng', value) := rng.nextU64
      if value >= threshold then some (rng', value % bound)
      else nextBoundedLoop fuel rng' bound threshold := rfl

/-- A rejected draw advances the state by one `GAMMA` increment and continues. -/
theorem nextBoundedLoop_reject (fuel : Nat) (rng : SplitMix64) (bound threshold : UInt64)
    (value : UInt64) (hdraw : rng.nextU64 = (rng.nextU64.1, value))
    (hreject : ¬ value ≥ threshold) :
    nextBoundedLoop (fuel + 1) rng bound threshold =
      nextBoundedLoop fuel rng.nextU64.1 bound threshold := by
  cases h : rng.nextU64 with
  | mk rng' v =>
      have hv : v = value := by
        have hpair : (rng', v) = (rng.nextU64.1, value) := by
          simpa [h] using hdraw
        exact (Prod.mk.inj hpair).2
      subst hv
      simp [nextBoundedLoop, h, hreject]

/-- An accepted draw returns its residue and the advanced state immediately. -/
theorem nextBoundedLoop_accept (fuel : Nat) (rng : SplitMix64) (bound threshold : UInt64)
    (value : UInt64) (hdraw : rng.nextU64 = (rng.nextU64.1, value))
    (haccept : value ≥ threshold) :
    nextBoundedLoop (fuel + 1) rng bound threshold =
      some (rng.nextU64.1, value % bound) := by
  cases h : rng.nextU64 with
  | mk rng' v =>
      have hv : v = value := by
        have hpair : (rng', v) = (rng.nextU64.1, value) := by
          simpa [h] using hdraw
        exact (Prod.mk.inj hpair).2
      subst hv
      simp [nextBoundedLoop, h, haccept]

/-! ## Bounds -/

theorem uint64_pos_of_ne_zero {b : UInt64} (h : b ≠ 0) : 0 < b := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
  apply Nat.pos_of_ne_zero
  intro hb
  apply h
  apply UInt64.toNat_inj.mp
  simpa using hb

theorem uint64_ne_zero_of_pos {b : UInt64} (h : 0 < b) : b ≠ 0 := by
  intro hb
  subst hb
  simp at h

theorem nextBoundedLoop_some_lt {bound : UInt64} (hbound : 0 < bound) :
    ∀ (fuel : Nat) (rng : SplitMix64) (rng' : SplitMix64) (out : UInt64),
      nextBoundedLoop fuel rng bound (threshold bound) = some (rng', out) →
      out < bound := by
  intro fuel
  induction fuel with
  | zero =>
      intro rng rng' out h
      simp [nextBoundedLoop] at h
  | succ fuel ih =>
      intro rng rng' out h
      cases hd : rng.nextU64 with
      | mk rng1 value =>
          by_cases hge : value >= threshold bound
          · simp [nextBoundedLoop, hd, hge] at h
            obtain ⟨rfl, rfl⟩ := h
            exact UInt64.mod_lt value hbound
          · simp [nextBoundedLoop, hd, hge] at h
            exact ih rng1 rng' out h

/-- Every successful `nextBounded` result is strictly below its positive bound. -/
theorem nextBounded_some_lt {rng : SplitMix64} {bound : UInt64} {fuel : Nat}
    {rng' : SplitMix64} {out : UInt64}
    (hbound : 0 < bound)
    (h : rng.nextBounded bound fuel = some (rng', out)) :
    out < bound := by
  unfold nextBounded at h
  have hb0 : bound ≠ 0 := uint64_ne_zero_of_pos hbound
  by_cases hb1 : bound = 1
  · subst hb1
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    decide
  · simp [hb0, hb1] at h
    exact nextBoundedLoop_some_lt hbound fuel rng rng' out h

theorem nextBounded_some_lt_of_ne_zero {rng : SplitMix64} {bound : UInt64} {fuel : Nat}
    {rng' : SplitMix64} {out : UInt64}
    (hbound : bound ≠ 0)
    (h : rng.nextBounded bound fuel = some (rng', out)) :
    out < bound :=
  nextBounded_some_lt (uint64_pos_of_ne_zero hbound) h

/-- Successful termination is monotone in the fuel: more fuel returns the same result. -/
theorem nextBoundedLoop_some_mono :
    ∀ (fuel : Nat) (rng : SplitMix64) (bound threshold : UInt64)
      (res : SplitMix64 × UInt64),
      nextBoundedLoop fuel rng bound threshold = some res →
      nextBoundedLoop (fuel + 1) rng bound threshold = some res := by
  intro fuel
  induction fuel with
  | zero =>
      intro rng bound threshold res h
      simp [nextBoundedLoop] at h
  | succ fuel ih =>
      intro rng bound threshold res h
      cases hd : rng.nextU64 with
      | mk rng1 value =>
          by_cases hge : value >= threshold
          · simp [nextBoundedLoop, hd, hge] at h ⊢
            exact h
          · simp [nextBoundedLoop, hd, hge] at h ⊢
            exact ih rng1 bound threshold res h

theorem nextBounded_some_mono {rng : SplitMix64} {bound : UInt64} {fuel : Nat}
    {res : SplitMix64 × UInt64}
    (h : rng.nextBounded bound fuel = some res) :
    rng.nextBounded bound (fuel + 1) = some res := by
  unfold nextBounded at h ⊢
  by_cases hb0 : bound = 0
  · simp [hb0] at h
  · by_cases hb1 : bound = 1
    · subst hb1
      simp at h ⊢
      exact h
    · simp [hb0, hb1] at h ⊢
      exact nextBoundedLoop_some_mono fuel rng bound (threshold bound) res h

/-! ## Rejection-sampling threshold and no-modulo-bias invariant -/

theorem bound_toNat_pos {bound : UInt64} (h : bound ≠ 0) : 0 < bound.toNat := by
  apply Nat.pos_of_ne_zero
  intro hz
  apply h
  apply UInt64.toNat_inj.mp
  simpa using hz

/-- The crate's threshold expression `(-bound) % bound` equals `2^64 mod bound`. -/
theorem threshold_toNat (bound : UInt64) (h : bound ≠ 0) :
    (threshold bound).toNat = 2 ^ 64 % bound.toNat := by
  have hpos : 0 < bound.toNat := bound_toNat_pos h
  have hlt : bound.toNat < 2 ^ 64 := UInt64.toNat_lt bound
  have hsublt : 2 ^ 64 - bound.toNat < 2 ^ 64 := by omega
  have hmod64 : (UInt64.size - bound.toNat) % UInt64.size = 2 ^ 64 - bound.toNat := by
    rw [show UInt64.size = 2 ^ 64 from rfl]
    exact Nat.mod_eq_of_lt hsublt
  unfold threshold
  rw [UInt64.toNat_mod, UInt64.toNat_neg]
  rw [show UInt64.size = 2 ^ 64 from rfl]
  rw [hmod64]
  have hle : bound.toNat ≤ 2 ^ 64 := Nat.le_of_lt hlt
  calc
    (2 ^ 64 - bound.toNat) % bound.toNat
        = ((2 ^ 64 - bound.toNat) + bound.toNat) % bound.toNat :=
            (Nat.add_mod_right (2 ^ 64 - bound.toNat) bound.toNat).symm
    _ = 2 ^ 64 % bound.toNat := by rw [Nat.sub_add_cancel hle]

theorem threshold_lt_bound (bound : UInt64) (h : bound ≠ 0) :
    threshold bound < bound := by
  rw [UInt64.lt_iff_toNat_lt, threshold_toNat bound h]
  exact Nat.mod_lt _ (bound_toNat_pos h)

/-- Number of accepted 64-bit draws out of the full `2^64` range. -/
def acceptedCount (bound : UInt64) : Nat :=
  2 ^ 64 - (threshold bound).toNat

/-- Accepted range size is `bound * floor(2^64 / bound)`. -/
theorem acceptedCount_eq (bound : UInt64) (h : bound ≠ 0) :
    acceptedCount bound = bound.toNat * (2 ^ 64 / bound.toNat) := by
  unfold acceptedCount
  rw [threshold_toNat bound h]
  have hdiv := Nat.div_add_mod (2 ^ 64) bound.toNat
  exact Nat.sub_eq_of_eq_add hdiv.symm

/-- The accepted range size is an exact multiple of the bound; no modulo bias. -/
theorem acceptedCount_mod_bound (bound : UInt64) (h : bound ≠ 0) :
    acceptedCount bound % bound.toNat = 0 := by
  rw [acceptedCount_eq bound h]
  exact Nat.mul_mod_right bound.toNat (2 ^ 64 / bound.toNat)

/-- A non-zero bound accepts a non-empty range of 64-bit draws. -/
theorem acceptedCount_pos (bound : UInt64) (h : bound ≠ 0) :
    0 < acceptedCount bound := by
  unfold acceptedCount
  rw [threshold_toNat bound h]
  have hmod := Nat.mod_lt (2 ^ 64) (bound_toNat_pos h)
  have hlt : bound.toNat < 2 ^ 64 := UInt64.toNat_lt bound
  omega

/-- For a non-zero power-of-two bound, the rejection threshold is zero, so no
draw is ever rejected. -/
theorem power_of_two_threshold_zero (bound : UInt64) (h : bound ≠ 0)
    (hpow : ∃ k : Nat, 1 ≤ k ∧ k ≤ 64 ∧ bound.toNat = 2 ^ k) :
    threshold bound = 0 := by
  apply UInt64.toNat_inj.mp
  rw [threshold_toNat bound h, UInt64.toNat_zero]
  rcases hpow with ⟨k, hk1, hk64, hb⟩
  rw [hb]
  have hk : k + (64 - k) = 64 := by omega
  have hpow64 : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add, hk]
  rw [hpow64]
  exact Nat.mul_mod_right (2 ^ k) (2 ^ (64 - k))

/-! ## Golden conformance vectors (kernel `decide`) -/

/-- Draw `n` raw outputs, returning final state and outputs in order. -/
def drawN : SplitMix64 → Nat → SplitMix64 × List UInt64
  | rng, 0 => (rng, [])
  | rng, n + 1 =>
      let (rng', out) := rng.nextU64
      let (rng'', outs) := drawN rng' n
      (rng'', out :: outs)

/-- Draw `n` bounded outputs with fixed per-call fuel. -/
def boundedN (rng : SplitMix64) (bound : UInt64) (fuel : Nat) :
    Nat → Option (SplitMix64 × List UInt64)
  | 0 => some (rng, [])
  | n + 1 =>
      match rng.nextBounded bound fuel with
      | none => none
      | some (rng', out) =>
          match boundedN rng' bound fuel n with
          | none => none
          | some (rng'', outs) => some (rng'', out :: outs)

theorem goldenNextU64SeedZero :
    drawN (new 0) 5 =
      (⟨0x1715609F7C746C69⟩,
       [0xE220A8397B1DCDAF, 0x6E789E6AA1B965F4, 0x06C45D188009454F,
        0xF88BB8A8724C81EC, 0x1B39896A51A8749B]) := by
  decide

theorem goldenNextU64Seed42 :
    drawN (new 42) 5 =
      (⟨0x1715609F7C746C93⟩,
       [0xBDD732262FEB6E95, 0x28EFE333B266F103, 0x47526757130F9F52,
        0x581CE1FF0E4AE394, 0x09BC585A244823F2]) := by
  decide

theorem goldenBoundedSeedZeroBoundSix :
    boundedN (new 0) 6 64 10 =
      some (⟨0x2E2AC13EF8E8D8D2⟩, [1, 0, 1, 4, 1, 0, 5, 2, 5, 2]) := by
  decide

theorem goldenBoundedSeed42Bound52 :
    boundedN (new 42) 52 64 8 =
      some (⟨0xF1BBCDCBFA53E0D2⟩, [9, 27, 10, 16, 46, 46, 49, 12]) := by
  decide

theorem goldenBoundedSeed7Bound2 :
    boundedN (new 7) 2 64 10 =
      some (⟨0x2E2AC13EF8E8D8D9⟩, [1, 0, 0, 1, 0, 1, 0, 0, 1, 1]) := by
  decide

theorem goldenBoundedBoundOneNoConsume :
    boundedN (new 1) 1 0 5 = some (⟨1⟩, [0, 0, 0, 0, 0]) := by
  decide

theorem goldenBoundedRejectionSeed14 :
    boundedN (new 14) 0x8000000000000001 64 2 =
      some (⟨0x1715609F7C746C77⟩,
        [0x290210C958454E91, 0x66728348C2812B96]) := by
  decide

theorem goldenThresholds :
    (threshold 3).toNat = 1 ∧
    (threshold 6).toNat = 4 ∧
    (threshold 52).toNat = 16 ∧
    (threshold 0x8000000000000001).toNat = 0x7FFFFFFFFFFFFFFF ∧
    (threshold 0xFFFFFFFFFFFFFFFF).toNat = 1 := by
  decide

end SplitMix64

end LdltRng
