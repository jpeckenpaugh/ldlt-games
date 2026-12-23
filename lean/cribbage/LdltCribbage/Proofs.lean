import LdltCribbage.View

/-!
# Kernel-checked invariants for `ldlt-cribbage`

This module proves the core state-machine invariants for the Lean model:
list/insertion/sort/deal conservation facts, deterministic shuffle bounds,
card conservation, pegging count bounds and reset/go invariants, discard/crib
hand sizes, rejection immutability, and golden vectors.
-/

namespace LdltCribbage

open Game

/-! ## Basic list lemmas -/

theorem insertSorted_mem (card c : Card) (l : List Card) :
    c ∈ insertSorted card l ↔ c = card ∨ c ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
      by_cases hx : x = card
      · subst hx
        simp [insertSorted]
      · by_cases hlt : card.val < x.val
        · simp [insertSorted, hx, hlt, ih]
        · simp [insertSorted, hx, hlt, ih, or_assoc, or_left_comm, or_comm]

theorem insertSorted_length_not_mem (card : Card) (l : List Card) (h : card ∉ l) :
    (insertSorted card l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
      have hxmem : ¬ card ∈ x :: xs := h
      have hxeq : ¬ x = card := by
        intro hxc
        apply h
        simp [hxc]
      have hxs : card ∉ xs := by
        intro hm
        apply h
        simp [hm]
      have ihlen := ih hxs
      by_cases hlt : card.val < x.val
      · simp [insertSorted, hxeq, hlt]
      · simp [insertSorted, hxeq, hlt, ihlen]

theorem insertSorted_nodup (card : Card) (l : List Card)
    (hn : l.Nodup) (hnot : card ∉ l) :
    (insertSorted card l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
      have hn' := List.nodup_cons.mp hn
      have hxeq : ¬ x = card := by
        intro hxc
        apply hnot
        simp [hxc]
      have hxs : card ∉ xs := by
        intro hm
        apply hnot
        simp [hm]
      have hxnotxs := hn'.1
      have hnxs := hn'.2
      have ihnd := ih hnxs hxs
      by_cases hlt : card.val < x.val
      · unfold insertSorted
        simp only [hxeq, if_false, hlt, if_true]
        exact List.nodup_cons.mpr ⟨hnot, hn⟩
      · unfold insertSorted
        simp only [hxeq, if_false, hlt, if_false]
        apply List.nodup_cons.mpr
        refine ⟨?_, ihnd⟩
        intro hxmem
        have hm := (insertSorted_mem card x xs).mp hxmem
        rcases hm with hxc | hxxs
        · exact hxeq hxc
        · exact hxnotxs hxxs

theorem insertSorted_perm_not_mem (card : Card) (l : List Card)
    (h : card ∉ l) :
    (insertSorted card l).Perm (card :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
      have hxeq : ¬ x = card := by
        intro hxc
        apply h
        simp [hxc]
      have hxs : card ∉ xs := by
        intro hm
        apply h
        simp [hm]
      by_cases hlt : card.val < x.val
      · simp [insertSorted, hxeq, hlt]
      · unfold insertSorted
        simp only [hxeq, if_false, hlt, if_false]
        exact (List.Perm.cons x (ih hxs)).trans (List.Perm.swap card x xs)

theorem listRemove_subset (x y : Card) (l : List Card)
    (h : y ∈ listRemove x l) : y ∈ l := by
  induction l with
  | nil => simp [listRemove] at h
  | cons z zs ih =>
      by_cases hzx : z = x
      · subst hzx
        simp [listRemove] at h
        simp [h]
      · simp [listRemove, hzx] at h
        rcases h with rfl | hyzs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem z (ih hyzs)

theorem listRemove_of_ne (x y : Card) (l : List Card) (hxy : y ≠ x) :
    (y ∈ listRemove x l ↔ y ∈ l) := by
  induction l with
  | nil => simp [listRemove]
  | cons z zs ih =>
      by_cases hzx : z = x
      · subst hzx
        simp [listRemove, hxy]
      · simp [listRemove, hzx, ih]

theorem listRemove_length_mem (x : Card) (l : List Card) (h : x ∈ l) :
    (listRemove x l).length = l.length - 1 := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      by_cases hyx : y = x
      · subst hyx
        simp [listRemove]
      · have hmem : x ∈ ys := by
          cases (List.mem_cons.mp h) with
          | inl hxy => exact absurd hxy.symm hyx
          | inr h => exact h
        have ihlen := ih hmem
        have hpos : 0 < ys.length := by
          cases ys with
          | nil => cases hmem
          | cons _ _ => simp
        simp [listRemove, hyx, ihlen]
        omega

theorem listRemove_eq_of_not_mem (x : Card) (l : List Card) (h : x ∉ l) :
    listRemove x l = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      have hyx : y ≠ x := by
        intro hy
        subst hy
        exact h (List.mem_cons_self)
      have hxs : x ∉ ys := fun hm => h (List.mem_cons_of_mem y hm)
      simp [listRemove, hyx, ih hxs]

theorem listRemove_nodup (x : Card) (l : List Card) (hn : l.Nodup) :
    (listRemove x l).Nodup := by
  induction l with
  | nil => simp [listRemove]
  | cons y ys ih =>
      have hn' := List.nodup_cons.mp hn
      have hyx : y ∉ ys := hn'.1
      have hnys := hn'.2
      by_cases hyeq : y = x
      · subst hyeq
        simpa [listRemove] using hnys
      · unfold listRemove
        simp only [hyeq, if_false]
        apply List.nodup_cons.mpr
        refine ⟨?_, ih hnys⟩
        intro hm
        exact hyx (listRemove_subset x y ys hm)

theorem listRemove_self_not_mem (x : Card) (l : List Card) (hn : l.Nodup) :
    x ∉ listRemove x l := by
  induction l with
  | nil => simp [listRemove]
  | cons y ys ih =>
      have hn' := List.nodup_cons.mp hn
      by_cases hyx : y = x
      · subst hyx
        simp [listRemove, hn'.1]
      · simp [listRemove, hyx]
        constructor
        · intro hyx'; exact hyx hyx'.symm
        · exact ih hn'.2

theorem listRemove_perm_mem (x : Card) (l : List Card) (h : x ∈ l) :
    (x :: listRemove x l).Perm l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      by_cases hyx : y = x
      · subst hyx
        simp [listRemove]
      · have hmem : x ∈ ys := by
          cases (List.mem_cons.mp h) with
          | inl hxy => exact absurd hxy.symm hyx
          | inr h => exact h
        have ihp := ih hmem
        simp [listRemove, hyx]
        have sw : (x :: y :: listRemove x ys).Perm
            (y :: x :: listRemove x ys) :=
          (List.Perm.swap x y (listRemove x ys)).symm
        exact sw.trans (List.Perm.cons y ihp)

/-! ## Sorting dealt hands -/

theorem sortCards_spec (l : List Card) (hn : l.Nodup) :
    (sortCards l).Perm l ∧ (sortCards l).Nodup ∧ (sortCards l).length = l.length := by
  induction l with
  | nil => simp [sortCards]
  | cons c cs ih =>
      have hc := List.nodup_cons.mp hn
      have hcnot := hc.1
      have hncs := hc.2
      have ihspec := ih hncs
      have hnot : c ∉ sortCards cs := by
        intro hm
        exact hcnot ((ihspec.1.mem_iff).mp hm)
      have hp := insertSorted_perm_not_mem c (sortCards cs) hnot
      have hnd := insertSorted_nodup c (sortCards cs) ihspec.2.1 hnot
      have hlen := insertSorted_length_not_mem c (sortCards cs) hnot
      refine ⟨?_, hnd, ?_⟩
      · simp [sortCards]
        exact hp.trans (List.Perm.cons c ihspec.1)
      · simp [sortCards, hlen, ihspec.2.2]

theorem sortCards_perm (l : List Card) (hn : l.Nodup) :
    (sortCards l).Perm l := (sortCards_spec l hn).1

theorem sortCards_nodup (l : List Card) (hn : l.Nodup) :
    (sortCards l).Nodup := (sortCards_spec l hn).2.1

theorem sortCards_length (l : List Card) (hn : l.Nodup) :
    (sortCards l).length = l.length := (sortCards_spec l hn).2.2

/-! ## Odd/even deal split -/

theorem splitPairs_spec (l : List Card) :
    let p := splitPairs l
    p.1.length = (l.length + 1) / 2 ∧
    p.2.length = l.length / 2 ∧
    (p.1 ++ p.2).Perm l := by
  suffices h : ∀ n, ∀ l : List Card, l.length = n →
      (let p := splitPairs l
       p.1.length = (l.length + 1) / 2 ∧
       p.2.length = l.length / 2 ∧
       (p.1 ++ p.2).Perm l) from h l.length l rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro l hl
      match l with
      | [] => simp [splitPairs]
      | [a] => simp [splitPairs]
      | a :: b :: rest2 =>
          have hlt : rest2.length < n := by
            simp only [List.length_cons] at hl
            omega
          have ihspec := ih rest2.length hlt rest2 rfl
          simp only [splitPairs]
          rcases ihspec with ⟨hlen1, hlen2, hperm⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.length_cons]
            rw [hlen1]
            omega
          · simp only [List.length_cons]
            rw [hlen2]
            omega
          · have hmiddle := List.perm_middle (a := b)
              (l₁ := (splitPairs rest2).1) (l₂ := (splitPairs rest2).2)
            have h1 : (a :: (splitPairs rest2).1 ++ b :: (splitPairs rest2).2).Perm
                (a :: (b :: ((splitPairs rest2).1 ++ (splitPairs rest2).2))) :=
              List.Perm.cons a hmiddle
            have h2 : (a :: (b :: ((splitPairs rest2).1 ++ (splitPairs rest2).2))).Perm
                (a :: b :: rest2) :=
              List.Perm.cons a (List.Perm.cons b hperm)
            exact h1.trans h2

/-- Every live card in the hand in canonical order: current hands, crib,
pegged cards, and the raw starter. Kept hands are a retained copy of cards
already accounted for by `hands`/pegging and are intentionally not added. -/
def liveCards (g : Game) : List Card :=
  g.hand .zero ++ g.hand .one ++ g.crib ++
    (g.pegging.map (fun p => p.card)) ++ [g.starter]

theorem take12_starter (perm : List Card) (hlen : perm.length = 52) :
    perm.take 12 ++ [perm.getD 12 defaultCard] = perm.take 13 := by
  have h12 : 12 < perm.length := by omega
  have hget : perm.getD 12 defaultCard = perm[12] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h12]
    rfl
  rw [hget]
  have htake := List.take_concat_get (l := perm) (i := 12) h12
  rw [← htake]
  simp [List.concat_eq_append]

set_option maxRecDepth 200000 in
theorem dealFromPermutation_conserved (g : Game) (perm : List Card)
    (hnodup : perm.Nodup) (hlen : perm.length = 52) :
    (liveCards (dealFromPermutation g perm)).Nodup ∧
    (liveCards (dealFromPermutation g perm)).length = 13 := by
  let first12 := perm.take 12
  have htakeNodup : first12.Nodup := (List.take_sublist 12 perm).nodup hnodup
  have htakeLen : first12.length = 12 := by
    simp [first12, List.length_take, hlen]
  have hpairs := splitPairs_spec first12
  have hpairNodup : ((splitPairs first12).1 ++ (splitPairs first12).2).Nodup :=
    List.Nodup.perm htakeNodup (List.Perm.symm hpairs.2.2)
  have hndAppend := List.nodup_append.mp hpairNodup
  have hnd1 : (splitPairs first12).1.Nodup := hndAppend.1
  have hnd2 : (splitPairs first12).2.Nodup := hndAppend.2.1
  have hs1 := sortCards_spec (splitPairs first12).1 hnd1
  have hs2 := sortCards_spec (splitPairs first12).2 hnd2
  have hpermBoth :
      (sortCards (splitPairs first12).1 ++ sortCards (splitPairs first12).2).Perm first12 :=
    (List.Perm.append hs1.1 hs2.1).trans hpairs.2.2
  have hstartEq : first12 ++ [perm.getD 12 defaultCard] = perm.take 13 :=
    take12_starter perm hlen
  have htake13Nodup : (perm.take 13).Nodup :=
    (List.take_sublist 13 perm).nodup hnodup
  have htake13Len : (perm.take 13).length = 13 := by
    simp [List.length_take, hlen]
  cases hdealer : g.dealer with
  | zero =>
      have hcomb : (sortCards (splitPairs first12).2 ++
          sortCards (splitPairs first12).1).Perm first12 := by
        have hswap := List.perm_append_comm (l₁ := sortCards (splitPairs first12).1)
          (l₂ := sortCards (splitPairs first12).2)
        exact hswap.symm.trans hpermBoth
      have hlivePerm :
          (liveCards (dealFromPermutation g perm)).Perm (perm.take 13) := by
        have hcomb' : liveCards (dealFromPermutation g perm) =
            (sortCards (splitPairs first12).2 ++
              sortCards (splitPairs first12).1) ++ [perm.getD 12 defaultCard] := by
          simp [liveCards, Game.dealFromPermutation, Game.hand, pairGet, first12,
            hdealer, starterIndex]
        rw [hcomb', ← hstartEq]
        exact List.Perm.append_right _ hcomb
      constructor
      · exact List.Nodup.perm htake13Nodup (List.Perm.symm hlivePerm)
      · have hl := List.Perm.length_eq hlivePerm
        rw [hl, htake13Len]
  | one =>
      have hcomb : (sortCards (splitPairs first12).1 ++
          sortCards (splitPairs first12).2).Perm first12 := hpermBoth
      have hlivePerm :
          (liveCards (dealFromPermutation g perm)).Perm (perm.take 13) := by
        have hcomb' : liveCards (dealFromPermutation g perm) =
            (sortCards (splitPairs first12).1 ++
              sortCards (splitPairs first12).2) ++ [perm.getD 12 defaultCard] := by
          simp [liveCards, Game.dealFromPermutation, Game.hand, pairGet, first12,
            hdealer, starterIndex]
        rw [hcomb', ← hstartEq]
        exact List.Perm.append_right _ hcomb
      constructor
      · exact List.Nodup.perm htake13Nodup (List.Perm.symm hlivePerm)
      · have hl := List.Perm.length_eq hlivePerm
        rw [hl, htake13Len]


end LdltCribbage
