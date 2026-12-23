import LdltCards.Basic

/-!
# Deterministic SplitMix64 and descending Fisher–Yates shuffle

Mirrors the `ldlt-rng` SplitMix64 generator and the shuffle loop in
`crates/ldlt-cards/src/deck.rs`:

```
for i in (len - 1) down to 1 {
    j = rng.next_bounded(i + 1);
    swap(cards[i], cards[j]);
}
```

`nextBoundedFuel` models the Rust rejection loop with an explicit fuel bound
(`BOUNDED_FUEL = 64`) so the function is structurally recursive.  For bounds
`1..52` every accepted draw returns a value below the bound; a rejection step
only occurs when a raw 64-bit draw is below `2^64 mod bound`.  Golden vectors
and conformance exercise the exact stream, and the proof boundary is
documented in the project README.
-/

namespace LdltCards

/-- Deterministic SplitMix64 generator state (wrapping `u64`). -/
structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace SplitMix64

/-- Creates a generator whose raw state is the seed. -/
def new (seed : UInt64) : SplitMix64 := ⟨seed⟩

/-- Advances the state and applies the SplitMix64 finalizer. -/
def nextU64 (s : SplitMix64) : UInt64 × SplitMix64 :=
  let state := s.state + 0x9E3779B97F4A7C15
  let z0 := state
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  (z2 ^^^ (z2 >>> 31), { state := state })

/-- Explicit fuel for Rust's rejection-sampling `next_bounded` loop. -/
def boundedFuel : Nat := 64

/-- Fueled model of `SplitMix64::next_bounded`.

For a positive bound `b`, bound `1` returns `0` without drawing; otherwise
draws are rejected while below `2^64 mod b` and accepted draws reduce modulo
`b`.  A zero fuel fallback returns `(0, s)`; for positive bounds this is still
a valid value below the bound.
-/
def nextBoundedFuel (s : SplitMix64) (bound : Nat) : Nat → Nat × SplitMix64
  | 0 => (0, s)
  | fuel + 1 =>
      if bound ≤ 1 then (0, s)
      else
        let threshold := (2 ^ 64) % bound
        let (v, s') := s.nextU64
        if v.toNat ≥ threshold then
          (v.toNat % bound, s')
        else
          s'.nextBoundedFuel bound fuel

/-- Bounded draw using the project's fixed fuel budget. -/
def nextBounded (s : SplitMix64) (bound : Nat) : Nat × SplitMix64 :=
  s.nextBoundedFuel bound boundedFuel

theorem nextBoundedFuel_lt (bound : Nat) (hb : 0 < bound) :
    ∀ (fuel : Nat) (s : SplitMix64),
      (s.nextBoundedFuel bound fuel).1 < bound
  | 0, s => by
      simp [nextBoundedFuel, hb]
  | fuel + 1, s => by
      unfold nextBoundedFuel
      dsimp
      split
      · rename_i hle
        have hbound : bound = 1 := by omega
        subst hbound
        simp
      · split
        · exact Nat.mod_lt _ hb
        · exact nextBoundedFuel_lt bound hb fuel _

theorem nextBounded_lt (s : SplitMix64) (bound : Nat) (hb : 0 < bound) :
    (s.nextBounded bound).1 < bound :=
  nextBoundedFuel_lt bound hb boundedFuel s

end SplitMix64

/-- A function `Fin n → Fin n` is a permutation of the index range. -/
def IsPerm {n : Nat} (f : Fin n → Fin n) : Prop :=
  List.Perm ((List.finRange n).map f) (List.finRange n)

instance {n : Nat} (f : Fin n → Fin n) : Decidable (IsPerm f) := by
  unfold IsPerm
  infer_instance

theorem isPerm_identity {n : Nat} : IsPerm (fun i : Fin n => i) := by
  unfold IsPerm
  simp

/-- Swap two values at indices `i` and `j`. -/
def swapIdx {n : Nat} (i j : Fin n) (k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

theorem swapIdx_involutive {n : Nat} (i j : Fin n) (k : Fin n) :
    swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases hki : k = i
  · subst k
    by_cases hij : i = j
    · subst j; simp
    · simp
  · by_cases hkj : k = j
    · subst k
      simp [hki]
    · simp [hki, hkj]

/-- Post-compose a permutation with the transposition `(i j)`. -/
def swapFin {n : Nat} (f : Fin n → Fin n) (i j : Fin n) : Fin n → Fin n :=
  fun k => if k = i then f j else if k = j then f i else f k

theorem swapFin_eq_comp {n : Nat} (f : Fin n → Fin n) (i j : Fin n) :
    swapFin f i j = fun k => f (swapIdx i j k) := by
  funext k
  unfold swapFin swapIdx
  by_cases hki : k = i
  · subst k; simp
  · by_cases hkj : k = j
    · subst k
      simp [hki]
    · simp [hki, hkj]

theorem nodup_finRange_map_of_isPerm {n : Nat} {f : Fin n → Fin n}
    (h : IsPerm f) : ((List.finRange n).map f).Nodup := by
  have hfin : (List.finRange n).Nodup := List.nodup_finRange n
  exact h.symm.nodup hfin

theorem injective_of_isPerm {n : Nat} {f : Fin n → Fin n} (h : IsPerm f) :
    Function.Injective f := by
  intro a b hab
  have hnd : ((List.finRange n).map f).Nodup := nodup_finRange_map_of_isPerm h
  have ha : a.val < ((List.finRange n).map f).length := by simp [a.isLt]
  have hb : b.val < ((List.finRange n).map f).length := by simp [b.isLt]
  have heq : ((List.finRange n).map f)[a.val] = ((List.finRange n).map f)[b.val] := by
    simp only [List.getElem_map, List.getElem_finRange]
    exact hab
  have hidx := hnd.eq_of_getElem_eq ha hb heq
  exact Fin.ext (by simpa using hidx)

theorem isPerm_swapFin {n : Nat} {f : Fin n → Fin n}
    (hf : IsPerm f) (i j : Fin n) : IsPerm (swapFin f i j) := by
  have hfInj := injective_of_isPerm hf
  have hnd : ((List.finRange n).map f).Nodup := nodup_finRange_map_of_isPerm hf
  have htauInj : Function.Injective (swapIdx i j) := by
    intro a b hab
    have h1 := congrArg (swapIdx i j) hab
    simpa [swapIdx_involutive] using h1
  have hswapInj : Function.Injective (swapFin f i j) := by
    rw [swapFin_eq_comp]
    intro a b hab
    exact htauInj (hfInj hab)
  have hndMap : ((List.finRange n).map (swapFin f i j)).Nodup := by
    exact List.Pairwise.map (swapFin f i j)
      (fun a b hne heq => hne (hswapInj heq)) (List.nodup_finRange n)
  have hndOld : ((List.finRange n).map f).Nodup := hnd
  have hmem : ∀ a : Fin n,
      a ∈ (List.finRange n).map (swapFin f i j) ↔ a ∈ (List.finRange n).map f := by
    intro a
    constructor
    · intro ha
      simp only [List.mem_map] at ha
      rcases ha with ⟨k, _, hk⟩
      rw [swapFin_eq_comp] at hk
      simp only [List.mem_map]
      exact ⟨swapIdx i j k, List.mem_finRange _, hk⟩
    · intro ha
      simp only [List.mem_map] at ha
      rcases ha with ⟨k, _, hk⟩
      simp only [List.mem_map]
      refine ⟨swapIdx i j k, List.mem_finRange _, ?_⟩
      rw [swapFin_eq_comp]
      simp [swapIdx_involutive]
      exact hk
  have hmemRange : ∀ a : Fin n,
      a ∈ (List.finRange n).map f ↔ a ∈ List.finRange n :=
    (List.perm_ext_iff_of_nodup hndOld (List.nodup_finRange n)).1 hf
  unfold IsPerm
  apply (List.perm_ext_iff_of_nodup hndMap (List.nodup_finRange n)).2
  intro a
  constructor
  · intro ha
    exact (hmemRange a).1 ((hmem a).1 ha)
  · intro ha
    exact (hmem a).2 ((hmemRange a).2 ha)

/-- Descending Fisher–Yates loop over indices `i, i-1, ..., 1`. -/
def shuffleLoop (n : Nat) : (i : Nat) → (Fin n → Fin n) → SplitMix64 →
    (Fin n → Fin n) × SplitMix64
  | 0, f, s => (f, s)
  | i + 1, f, s =>
      if h : i + 1 < n then
        let bound := i + 2
        let res := s.nextBounded (i + 2)
        have hj : res.1 < n := by
          have hlt : res.1 < i + 2 := SplitMix64.nextBounded_lt s (i + 2) (by omega)
          omega
        let j : Fin n := ⟨res.1, hj⟩
        let k : Fin n := ⟨i + 1, h⟩
        shuffleLoop n i (swapFin f k j) res.2
      else
        (f, s)

/-- Descending Fisher–Yates shuffle permutation and resulting RNG state. -/
def fisherYates (n : Nat) (rng : SplitMix64) :
    (Fin n → Fin n) × SplitMix64 :=
  shuffleLoop n (n - 1) (fun i => i) rng

theorem shuffleLoop_isPerm (n : Nat) :
    ∀ (i : Nat) (f : Fin n → Fin n) (s : SplitMix64),
      IsPerm f → IsPerm (shuffleLoop n i f s).1
  | 0, f, s, hf => by simpa [shuffleLoop] using hf
  | i + 1, f, s, hf => by
      unfold shuffleLoop
      dsimp
      split
      · rename_i h
        exact shuffleLoop_isPerm n i (swapFin f ⟨i + 1, h⟩ _) _ (isPerm_swapFin hf _ _)
      · exact hf

theorem fisherYates_isPerm (n : Nat) (rng : SplitMix64) :
    IsPerm (fisherYates n rng).1 :=
  shuffleLoop_isPerm n (n - 1) (fun i => i) rng isPerm_identity

/-- Applies a position permutation to a list by gathering elements. -/
def applyPerm {α : Type} (l : List α) (f : Fin l.length → Fin l.length) : List α :=
  List.ofFn (fun i => l.get (f i))

theorem applyPerm_id {α : Type} (l : List α) :
    applyPerm l (fun i => i) = l := by
  unfold applyPerm
  have hfun : (fun i : Fin l.length => l.get i) =
      (fun i : Fin l.length => l[i.val]) := by
    funext i
    exact List.get_eq_getElem
  rw [hfun]
  exact List.ofFn_getElem

theorem applyPerm_perm {α : Type} (l : List α)
    {f : Fin l.length → Fin l.length} (hf : IsPerm f) :
    (applyPerm l f).Perm l := by
  have hmap := List.Perm.map (fun i : Fin l.length => l.get i) hf
  have hleft :
      ((List.finRange l.length).map f).map (fun i : Fin l.length => l.get i) =
        List.ofFn (fun i : Fin l.length => l.get (f i)) := by
    rw [show List.finRange l.length =
        List.ofFn (fun i : Fin l.length => i) from rfl]
    rw [List.map_ofFn, List.map_ofFn]
    simp [Function.comp_def]
  have hright :
      (List.finRange l.length).map (fun i : Fin l.length => l.get i) = l := by
    rw [show List.finRange l.length =
        List.ofFn (fun i : Fin l.length => i) from rfl]
    rw [List.map_ofFn]
    have hfun : (fun i : Fin l.length => l.get i) =
        (fun i : Fin l.length => l[i.val]) := by
      funext i
      exact List.get_eq_getElem
    rw [hfun]
    exact List.ofFn_getElem
  rw [hleft, hright] at hmap
  exact hmap

end LdltCards
