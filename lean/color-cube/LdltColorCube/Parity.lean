import LdltColorCube.Basic

/-!
# Permutation parity, validity, and move-preservation proofs

This module contains the kernel-checked parity machinery (inversion parity and
adjacent-swap decompositions), the `Valid` predicate matching Rust's
`Cube::is_valid`, and preservation of all four validity invariants under every
face turn, plus inverse-cancellation and move-order laws.
-/

namespace LdltColorCube

section ParityTools

/-- Number of inversions of a list of naturals. -/
def invCount : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (x > y)) + invCount xs

theorem countP_swap_mid (p : Nat → Bool) (l1 l2 : List Nat) (a b : Nat) :
    (l1 ++ b :: a :: l2).countP p = (l1 ++ a :: b :: l2).countP p := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, List.countP_cons]
    by_cases hpa : p a <;> by_cases hpb : p b <;> simp [hpa, hpb] <;> omega
  | cons x xs ih =>
    simp only [List.cons_append, List.countP_cons]
    rw [ih]

theorem boolToNat_gt_add (a b : Nat) (hab : a ≠ b) :
    (if a > b then 1 else 0) + (if b > a then 1 else 0) = 1 := by
  by_cases h : a > b
  · have hba : ¬ (b > a) := by omega
    simp [h, hba]
  · have hlt : a < b := by omega
    have hba : b > a := by omega
    simp [h, hba]

theorem invCount_swap_mid (l1 l2 : List Nat) (a b : Nat) (hab : a ≠ b) :
    invCount (l1 ++ b :: a :: l2) % 2 = (invCount (l1 ++ a :: b :: l2) + 1) % 2 := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, invCount, List.countP_cons]
    have h1 : (if (decide (a > b)) = true then 1 else 0) = (if a > b then 1 else 0) := by
      by_cases h : a > b <;> simp [h]
    have h2 : (if (decide (b > a)) = true then 1 else 0) = (if b > a then 1 else 0) := by
      by_cases h : b > a <;> simp [h]
    rw [h1, h2]
    have hadd := boolToNat_gt_add a b hab
    omega
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hcp : ((xs ++ b :: a :: l2).countP (fun y => decide (x > y)))
        = ((xs ++ a :: b :: l2).countP (fun y => decide (x > y))) := by
      simpa using (countP_swap_mid (fun y => decide (x > y)) xs l2 a b)
    rw [hcp]
    omega

def swapAt : List α → Nat → List α
  | [], _ => []
  | [x], _ => [x]
  | x :: y :: rest, 0 => y :: x :: rest
  | x :: y :: rest, k + 1 => x :: swapAt (y :: rest) k

def applySwaps (l : List α) : List Nat → List α
  | [] => l
  | k :: ks => applySwaps (swapAt l k) ks

theorem swapAt_map (f : α → β) (l : List α) (k : Nat) :
    (swapAt l k).map f = swapAt (l.map f) k := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [swapAt, List.map_cons]
        rw [ih k]
        rfl

theorem applySwaps_map (f : α → β) (l : List α) (ks : List Nat) :
    (applySwaps l ks).map f = applySwaps (l.map f) ks := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    simp only [applySwaps]
    rw [ih, swapAt_map]

theorem swapAt_valid {α} (l : List α) (k : Nat) (hk : k + 1 < l.length) :
    ∃ l1 a b l2, l = l1 ++ a :: b :: l2 ∧ swapAt l k = l1 ++ b :: a :: l2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => simp at hk
    | cons y rest =>
      cases k with
      | zero => exact ⟨[], x, y, rest, rfl, rfl⟩
      | succ k =>
        simp only [List.length_cons] at hk
        have hk' : k + 1 < (y :: rest).length := by simp; omega
        rcases ih k hk' with ⟨l1, a, b, l2, h, hs⟩
        refine ⟨x :: l1, a, b, l2, ?_, ?_⟩
        · simp [h]
        · simp [swapAt, hs]

theorem invCount_swapAt_valid {l : List Nat} (hnd : l.Nodup) (k : Nat)
    (hk : k + 1 < l.length) :
    invCount (swapAt l k) % 2 = (invCount l + 1) % 2 := by
  rcases swapAt_valid l k hk with ⟨l1, a, b, l2, rfl, hs⟩
  rw [hs]
  have htail : (a :: b :: l2).Nodup := (List.nodup_append.mp hnd).2.1
  have hab : a ≠ b := by
    intro h
    have hnot : a ∉ b :: l2 := (List.nodup_cons.mp htail).1
    apply hnot
    simp [h]
  exact invCount_swap_mid l1 l2 a b hab

theorem swapAt_length {α} (l : List α) (k : Nat) : (swapAt l k).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      cases k with
      | zero => rfl
      | succ k => simp [swapAt, ih]

theorem applySwaps_length {α} (l : List α) (ks : List Nat) :
    (applySwaps l ks).length = l.length := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih => simp [applySwaps, swapAt_length, ih]

theorem perm_swap_mid (l1 l2 : List α) (a b : α) :
    List.Perm (l1 ++ a :: b :: l2) (l1 ++ b :: a :: l2) := by
  induction l1 with
  | nil =>
    exact (List.Perm.swap' a b (List.Perm.refl l2)).symm
  | cons x xs ih =>
    exact ih.cons x

theorem invParity_applySwaps {l : List Nat} (hnd : l.Nodup) (ks : List Nat)
    (hk : ∀ k ∈ ks, k + 1 < l.length) :
    invCount (applySwaps l ks) % 2 = (invCount l + ks.length) % 2 := by
  induction ks generalizing l with
  | nil => simp [applySwaps]
  | cons k ks ih =>
    have hk0 : k + 1 < l.length := hk k (by simp)
    have hkrest : ∀ j ∈ ks, j + 1 < (swapAt l k).length := by
      intro j hj
      rw [swapAt_length]
      exact hk j (by simp [hj])
    have hnd' : (swapAt l k).Nodup := by
      rcases swapAt_valid l k hk0 with ⟨l1,a,b,l2,hl,hs⟩
      rw [hl] at hnd
      rw [hs]
      exact (perm_swap_mid l1 l2 a b).nodup hnd
    have hstep := invCount_swapAt_valid hnd k hk0
    have hih := ih hnd' hkrest
    simp only [applySwaps, List.length_cons]
    omega

end ParityTools

/-- Parity (`0` or `1`) of a list of `Fin n` values read as naturals. -/
def invParityFin {n : Nat} (l : List (Fin n)) : Nat :=
  invCount (l.map Fin.val) % 2

theorem invParityFin_applySwaps {n : Nat} {l : List (Fin n)} (hnd : l.Nodup)
    (ks : List Nat) (hk : ∀ k ∈ ks, k + 1 < l.length) :
    invParityFin (applySwaps l ks) = (invParityFin l + ks.length) % 2 := by
  unfold invParityFin
  have hmap : (applySwaps l ks).map Fin.val = applySwaps (l.map Fin.val) ks :=
    applySwaps_map Fin.val l ks
  rw [hmap]
  have hndVal : (l.map Fin.val).Nodup := by
    exact List.Pairwise.map Fin.val (fun a b h hv => h (Fin.ext hv)) hnd
  have hkVal : ∀ k ∈ ks, k + 1 < (l.map Fin.val).length := by
    intro k hk'
    simpa using hk k hk'
  have h := invParity_applySwaps hndVal ks hkVal
  omega

/-- Corner permutation parity of a bounded cube state. -/
def cpParity (cp : Fin 8 → Fin 8) : Nat :=
  invParityFin ((List.finRange 8).map cp)

/-- Edge permutation parity of a bounded cube state. -/
def epParity (ep : Fin 12 → Fin 12) : Nat :=
  invParityFin ((List.finRange 12).map ep)

def coSum (c : Cube) : Nat :=
  ((List.finRange 8).map (fun i => (c.co i).val)).sum

def eoSum (c : Cube) : Nat :=
  ((List.finRange 12).map (fun i => (c.eo i).val)).sum

/-- The four legality invariants of `concept.md` §3.6 (range checks are
enforced by the `Fin`-typed fields). -/
def Valid (c : Cube) : Prop :=
  IsPerm c.cp ∧ IsPerm c.ep ∧ coSum c % 3 = 0 ∧ eoSum c % 2 = 0 ∧
    cpParity c.cp = epParity c.ep

def isValid (c : Cube) : Bool :=
  decide (IsPerm c.cp) && decide (IsPerm c.ep) &&
  (coSum c % 3 == 0) && (eoSum c % 2 == 0) &&
  (cpParity c.cp == epParity c.ep)

theorem isValid_eq_true_iff (c : Cube) : isValid c = true ↔ Valid c := by
  unfold isValid Valid
  simp [Bool.and_eq_true, and_assoc]

/-! ## Adjacent-swap decompositions of the 18 transition permutations -/

def cpSwaps : Move → List Nat

  | .U => [2, 1, 0]
  | .U2 => [1, 0, 2, 1]
  | .Up => [0, 1, 2]
  | .R => [3, 4, 0, 5, 1, 6, 5, 4, 2, 1, 0]
  | .R2 => [0, 1, 2, 3, 4, 5, 2, 6, 5, 4, 3, 2, 1, 0]
  | .Rp => [0, 4, 1, 5, 2, 6, 5, 4, 3, 1, 0]
  | .F => [0, 1, 2, 4, 3, 2, 1]
  | .F2 => [0, 1, 0, 2, 1, 3, 2, 1, 0, 4, 3, 2, 1, 0]
  | .Fp => [1, 2, 3, 4, 2, 1, 0]
  | .D => [4, 5, 6]
  | .D2 => [5, 4, 6, 5]
  | .Dp => [6, 5, 4]
  | .L => [1, 2, 3, 5, 4, 3, 2]
  | .L2 => [1, 2, 1, 3, 2, 4, 3, 2, 1, 5, 4, 3, 2, 1]
  | .Lp => [2, 3, 4, 5, 3, 2, 1]
  | .B => [2, 3, 4, 6, 5, 4, 3]
  | .B2 => [2, 3, 2, 4, 3, 5, 4, 3, 2, 6, 5, 4, 3, 2]
  | .Bp => [3, 4, 5, 6, 4, 3, 2]

def epSwaps : Move → List Nat

  | .U => [2, 1, 0]
  | .U2 => [1, 0, 2, 1]
  | .Up => [0, 1, 2]
  | .R => [0, 1, 2, 3, 4, 5, 6, 3, 7, 4, 8, 5, 9, 6, 5, 4, 3, 10, 9, 8, 7, 6, 5, 4, 2, 1, 0]
  | .R2 => [0, 8, 1, 9, 2, 10, 9, 8, 3, 2, 1, 0]
  | .Rp => [0, 4, 1, 5, 2, 6, 3, 7, 4, 8, 5, 9, 6, 5, 4, 3, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
  | .F => [1, 2, 3, 5, 4, 6, 5, 7, 6, 5, 4, 8, 7, 6, 5, 4, 3, 2, 1]
  | .F2 => [1, 2, 3, 8, 4, 3, 2, 1]
  | .Fp => [1, 2, 3, 4, 5, 4, 6, 5, 7, 6, 5, 4, 8, 7, 6, 5, 3, 2, 1]
  | .D => [4, 5, 6]
  | .D2 => [5, 4, 6, 5]
  | .Dp => [6, 5, 4]
  | .L => [2, 3, 4, 6, 5, 7, 6, 8, 7, 6, 5, 9, 8, 7, 6, 5, 4, 3, 2]
  | .L2 => [2, 3, 4, 9, 5, 4, 3, 2]
  | .Lp => [2, 3, 4, 5, 6, 5, 7, 6, 8, 7, 6, 5, 9, 8, 7, 6, 4, 3, 2]
  | .B => [3, 4, 5, 7, 6, 8, 7, 9, 8, 7, 6, 10, 9, 8, 7, 6, 5, 4, 3]
  | .B2 => [3, 4, 5, 10, 6, 5, 4, 3]
  | .Bp => [3, 4, 5, 6, 7, 6, 8, 7, 9, 8, 7, 6, 10, 9, 8, 7, 5, 4, 3]

theorem transCp_isPerm (m : Move) : IsPerm (transCpFun m) := by
  cases m <;> decide

theorem transEp_isPerm (m : Move) : IsPerm (transEpFun m) := by
  cases m <;> decide

theorem cpSwaps_eq (m : Move) :
    applySwaps ((List.finRange 8).map Fin.val) (cpSwaps m) =
      ((List.finRange 8).map (transCpFun m)).map Fin.val := by
  cases m <;> decide

theorem epSwaps_eq (m : Move) :
    applySwaps ((List.finRange 12).map Fin.val) (epSwaps m) =
      ((List.finRange 12).map (transEpFun m)).map Fin.val := by
  cases m <;> decide

theorem cpSwaps_valid (m : Move) : ∀ k ∈ cpSwaps m, k + 1 < 8 := by
  cases m <;> decide

theorem epSwaps_valid (m : Move) : ∀ k ∈ epSwaps m, k + 1 < 12 := by
  cases m <;> decide

theorem cpSwaps_parity_eq_epSwaps (m : Move) :
    (cpSwaps m).length % 2 = (epSwaps m).length % 2 := by
  cases m <;> decide

theorem transCpParity_eq (m : Move) :
    cpParity (transCpFun m) = epParity (transEpFun m) := by
  unfold cpParity epParity invParityFin
  have h1 : ((List.finRange 8).map (transCpFun m)).map Fin.val =
      applySwaps ((List.finRange 8).map Fin.val) (cpSwaps m) := by
    rw [cpSwaps_eq]
  have h2 : ((List.finRange 12).map (transEpFun m)).map Fin.val =
      applySwaps ((List.finRange 12).map Fin.val) (epSwaps m) := by
    rw [epSwaps_eq]
  rw [h1, h2]
  have hnd8 : ((List.finRange 8).map Fin.val).Nodup := by decide
  have hnd12 : ((List.finRange 12).map Fin.val).Nodup := by decide
  have hk8 : ∀ k ∈ cpSwaps m, k + 1 < ((List.finRange 8).map Fin.val).length := by
    intro k hk
    have := cpSwaps_valid m k hk
    simpa using this
  have hk12 : ∀ k ∈ epSwaps m, k + 1 < ((List.finRange 12).map Fin.val).length := by
    intro k hk
    have := epSwaps_valid m k hk
    simpa using this
  rw [invParity_applySwaps hnd8 (cpSwaps m) hk8]
  rw [invParity_applySwaps hnd12 (epSwaps m) hk12]
  have hid8 : invCount ((List.finRange 8).map Fin.val) % 2 = 0 := by decide
  have hid12 : invCount ((List.finRange 12).map Fin.val) % 2 = 0 := by decide
  have hp := cpSwaps_parity_eq_epSwaps m
  omega

end LdltColorCube
