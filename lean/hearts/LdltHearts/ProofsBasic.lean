import LdltHearts.Basic
import LdltHearts.Rng
import LdltHearts.State
import LdltHearts.Hash
import LdltHearts.View

/-!
# Basic list and hand lemmas for `ldlt-hearts`

Kernel-checked count, permutation, length, and membership lemmas for sorted
hand insertion/removal and for multi-seat card counts.
-/

namespace LdltHearts

theorem insertSortedList_perm (c : Card) :
    ∀ l : List Card, c ∉ l → (insertSortedList c l).Perm (c :: l)
  | [], _ => by simp [insertSortedList]
  | x :: xs, h => by
      have hcx : ¬(c = x) := fun hcx => h (by simp [hcx])
      have hnot : c ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
      unfold insertSortedList
      by_cases hlt : c < x
      · simp only [hcx, ite_false, hlt, ite_true]
        exact List.Perm.refl _
      · simp only [hcx, ite_false, hlt, ite_false]
        exact (List.Perm.cons x (insertSortedList_perm c xs hnot)).trans
          (List.Perm.swap c x xs)

theorem Hand.insertSorted_perm (h : Hand) (c : Card)
    (hnot : c ∉ h.cards) (hlen : h.len < 13) :
    (h.insertSorted c).cards.Perm (c :: h.cards) := by
  have hc : h.cards.contains c = false := by
    cases hb : h.cards.contains c with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hb) hnot
  have hcond : ¬(h.cards.length ≥ MAX_HAND_SIZE) := by
    unfold Hand.len at hlen
    unfold MAX_HAND_SIZE
    omega
  unfold Hand.insertSorted Hand.contains Hand.len
  simp only [hc, Bool.false_or, hcond, decide_false, Bool.false_eq_true, ite_false]
  exact insertSortedList_perm c h.cards hnot

theorem Hand.len_insertSorted (h : Hand) (c : Card)
    (hnot : c ∉ h.cards) (hlen : h.len < 13) :
    (h.insertSorted c).len = h.len + 1 := by
  have hp := h.insertSorted_perm c hnot hlen
  unfold Hand.len at hlen ⊢
  have := hp.length_eq
  simp at this
  exact this

theorem Hand.count_insertSorted (h : Hand) (c a : Card)
    (hnot : c ∉ h.cards) (hlen : h.len < 13) :
    List.count a (h.insertSorted c).cards =
      List.count a h.cards + (if c = a then 1 else 0) := by
  have hp := h.insertSorted_perm c hnot hlen
  rw [hp.count_eq, List.count_cons]
  by_cases hca : c = a
  · have hbeq : (c == a) = true := beq_iff_eq.mpr hca
    simp [hca, hbeq]
  · have hbeq : (c == a) = false := by
      cases hb : (c == a) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hca
    simp [hca, hbeq]

theorem Hand.count_remove (h : Hand) (c a : Card) :
    List.count a (h.remove c).cards =
      List.count a h.cards - (if c = a then 1 else 0) := by
  unfold Hand.remove
  rw [List.count_erase]
  by_cases hca : c = a
  · have hbeq : (c == a) = true := beq_iff_eq.mpr hca
    simp [hca, hbeq]
  · have hbeq : (c == a) = false := by
      cases hb : (c == a) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hca
    simp [hca, hbeq]

theorem count_foldl_remove (cards : List Card) :
    ∀ (h : Hand) (a : Card),
      List.count a (cards.foldl (fun acc c => acc.remove c) h).cards =
        List.count a h.cards - List.count a cards
  | h, a => by
      match cards with
      | [] => simp
      | c :: cs =>
          simp only [List.foldl_cons]
          rw [count_foldl_remove cs (h.remove c) a, Hand.count_remove]
          simp only [List.count_cons]
          by_cases hca : c = a
          · have hbeq : (c == a) = true := beq_iff_eq.mpr hca
            simp [hca, hbeq]
            omega
          · have hbeq : (c == a) = false := by
              cases hb : (c == a) with
              | false => rfl
              | true => exact absurd (beq_iff_eq.mp hb) hca
            simp [hca, hbeq]

theorem Hand.count_removeCards (h : Hand) (cards : List Card) (a : Card) :
    List.count a (h.removeCards cards).cards =
      List.count a h.cards - List.count a cards := by
  unfold Hand.removeCards
  exact count_foldl_remove cards h a

theorem len_foldl_remove (cards : List Card) :
    ∀ (h : Hand),
      (∀ c ∈ cards, c ∈ h.cards) → cards.Nodup →
      (cards.foldl (fun acc c => acc.remove c) h).len = h.len - cards.length
  | h, hsub, hnod => by
      match cards with
      | [] => simp [Hand.len]
      | c :: cs =>
          simp only [List.foldl_cons]
          have hc : c ∈ h.cards := hsub c (by simp)
          have hnd := List.nodup_cons.mp hnod
          have hcs_sub : ∀ x ∈ cs, x ∈ (h.remove c).cards := by
            intro x hx
            have hxh : x ∈ h.cards := hsub x (by simp [hx])
            have hxc : x ≠ c := by
              intro hxc
              apply hnd.1
              have hx' : c ∈ cs := by simpa [hxc] using hx
              exact hx'
            unfold Hand.remove
            exact (List.mem_erase_of_ne hxc).mpr hxh
          have ih := len_foldl_remove cs (h.remove c) hcs_sub hnd.2
          rw [ih]
          unfold Hand.remove Hand.len
          rw [List.length_erase_of_mem hc]
          simp only [List.length_cons]
          have hlenpos : 1 ≤ h.cards.length := List.length_pos_of_mem hc
          omega

theorem Hand.len_removeCards (h : Hand) (cards : List Card)
    (hsub : ∀ c ∈ cards, c ∈ h.cards) (hnod : cards.Nodup) :
    (h.removeCards cards).len = h.len - cards.length := by
  unfold Hand.removeCards
  exact len_foldl_remove cards h hsub hnod

theorem Hand.mem_insertSorted_iff (h : Hand) (c x : Card)
    (hnot : c ∉ h.cards) (hlen : h.len < 13) :
    x ∈ (h.insertSorted c).cards ↔ x = c ∨ x ∈ h.cards := by
  have hp := h.insertSorted_perm c hnot hlen
  rw [hp.mem_iff, List.mem_cons]

theorem mem_insertCardsHand_iff (cards : List Card) (h : Hand) (x : Card)
    (hnot : ∀ c ∈ cards, c ∉ h.cards) (hnod : cards.Nodup)
    (hlen : h.len + cards.length ≤ 13) :
    x ∈ (insertCardsHand h cards).cards ↔ x ∈ cards ∨ x ∈ h.cards := by
  induction cards generalizing h with
  | nil => simp [insertCardsHand]
  | cons c cs ih =>
      have hcnot : c ∉ h.cards := hnot c (by simp)
      have hclt : h.len < 13 := by
        simp only [List.length_cons] at hlen
        omega
      let h1 := h.insertSorted c
      have hp_len := Hand.len_insertSorted h c hcnot hclt
      have hlen1 : h1.len + cs.length ≤ 13 := by
        simp only [List.length_cons] at hlen
        unfold h1
        rw [hp_len]
        omega
      have hcs_not : ∀ y ∈ cs, y ∉ h1.cards := by
        intro y hy
        have hyh : y ∉ h.cards := hnot y (by simp [hy])
        have hyc : y ≠ c := by
          have hnd := List.nodup_cons.mp hnod
          intro hyc
          apply hnd.1
          have hy' : c ∈ cs := by simpa [hyc] using hy
          exact hy'
        unfold h1
        rw [Hand.mem_insertSorted_iff h c y hcnot hclt]
        rintro (hye | hym)
        · exact hyc hye
        · exact hyh hym
      have hcs_nod := (List.nodup_cons.mp hnod).2
      have hrec := ih h1 hcs_not hcs_nod hlen1
      change x ∈ (insertCardsHand h1 cs).cards ↔ x ∈ c :: cs ∨ x ∈ h.cards
      rw [hrec]
      rw [Hand.mem_insertSorted_iff h c x hcnot hclt]
      simp only [List.mem_cons]
      constructor
      · rintro (hxcs | hxc | hxh)
        · exact Or.inl (Or.inr hxcs)
        · exact Or.inl (Or.inl hxc)
        · exact Or.inr hxh
      · rintro ((rfl | hxcs) | hxh)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxcs
        · exact Or.inr (Or.inr hxh)

theorem count_insertCardsHand (cards : List Card) (h : Hand) (a : Card)
    (hnot : ∀ c ∈ cards, c ∉ h.cards) (hnod : cards.Nodup)
    (hlen : h.len + cards.length ≤ 13) :
    List.count a (insertCardsHand h cards).cards =
      List.count a h.cards + List.count a cards := by
  induction cards generalizing h with
  | nil => simp [insertCardsHand]
  | cons c cs ih =>
      have hcnot : c ∉ h.cards := hnot c (by simp)
      have hclt : h.len < 13 := by
        simp only [List.length_cons] at hlen
        omega
      let h1 := h.insertSorted c
      have hp_len := Hand.len_insertSorted h c hcnot hclt
      have hlen1 : h1.len + cs.length ≤ 13 := by
        simp only [List.length_cons] at hlen
        unfold h1
        rw [hp_len]
        omega
      have hcs_not : ∀ y ∈ cs, y ∉ h1.cards := by
        intro y hy
        have hyh : y ∉ h.cards := hnot y (by simp [hy])
        have hyc : y ≠ c := by
          have hnd := List.nodup_cons.mp hnod
          intro hyc
          apply hnd.1
          have hy' : c ∈ cs := by simpa [hyc] using hy
          exact hy'
        unfold h1
        rw [Hand.mem_insertSorted_iff h c y hcnot hclt]
        rintro (hye | hym)
        · exact hyc hye
        · exact hyh hym
      have hcs_nod := (List.nodup_cons.mp hnod).2
      have hrec := ih h1 hcs_not hcs_nod hlen1
      change List.count a (insertCardsHand h1 cs).cards =
        List.count a h.cards + List.count a (c :: cs)
      rw [hrec]
      unfold h1
      rw [Hand.count_insertSorted h c a hcnot hclt]
      simp only [List.count_cons]
      by_cases hca : c = a
      · have hbeq : (c == a) = true := beq_iff_eq.mpr hca
        simp [hca, hbeq]
        omega
      · have hbeq : (c == a) = false := by
          cases hb : (c == a) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hb) hca
        simp [hca, hbeq]

theorem len_insertCardsHand (cards : List Card) (h : Hand)
    (hnot : ∀ c ∈ cards, c ∉ h.cards) (hnod : cards.Nodup)
    (hlen : h.len + cards.length ≤ 13) :
    (insertCardsHand h cards).len = h.len + cards.length := by
  induction cards generalizing h with
  | nil => simp [insertCardsHand]
  | cons c cs ih =>
      have hcnot : c ∉ h.cards := hnot c (by simp)
      have hclt : h.len < 13 := by
        simp only [List.length_cons] at hlen
        omega
      let h1 := h.insertSorted c
      have hp_len := Hand.len_insertSorted h c hcnot hclt
      have hlen1 : h1.len + cs.length ≤ 13 := by
        simp only [List.length_cons] at hlen
        unfold h1
        rw [hp_len]
        omega
      have hcs_not : ∀ y ∈ cs, y ∉ h1.cards := by
        intro y hy
        have hyh : y ∉ h.cards := hnot y (by simp [hy])
        have hyc : y ≠ c := by
          have hnd := List.nodup_cons.mp hnod
          intro hyc
          apply hnd.1
          have hy' : c ∈ cs := by simpa [hyc] using hy
          exact hy'
        unfold h1
        rw [Hand.mem_insertSorted_iff h c y hcnot hclt]
        rintro (hye | hym)
        · exact hyc hye
        · exact hyh hym
      have hcs_nod := (List.nodup_cons.mp hnod).2
      have hrec := ih h1 hcs_not hcs_nod hlen1
      change (insertCardsHand h1 cs).len = h.len + (c :: cs).length
      rw [hrec]
      unfold h1
      rw [hp_len]
      simp only [List.length_cons]
      omega

theorem Hand.mem_remove_iff (h : Hand) (c x : Card) (hnod : h.cards.Nodup) :
    x ∈ (h.remove c).cards ↔ x ∈ h.cards ∧ x ≠ c := by
  unfold Hand.remove
  by_cases hxc : x = c
  · subst hxc
    have hcnt := List.count_erase (a := x) (b := x) (l := h.cards)
    have hnodc := hnod.count (a := x)
    have hbeq : (x == x) = true := beq_iff_eq.mpr rfl
    by_cases hmem : x ∈ h.cards
    · have hcnt0 : List.count x (h.cards.erase x) = 0 := by
        simp [hcnt, hnodc, hmem, hbeq]
      constructor
      · intro hm
        have hpos : 0 < List.count x (h.cards.erase x) :=
          List.count_pos_iff.mpr hm
        omega
      · simp
    · have hnot : x ∉ h.cards.erase x := fun hm => hmem (List.mem_of_mem_erase hm)
      simp [hnot]
  · constructor
    · intro hm
      exact ⟨(List.mem_erase_of_ne hxc).mp hm, hxc⟩
    · rintro ⟨hm, _⟩
      exact (List.mem_erase_of_ne hxc).mpr hm

theorem allHandCards_count (g : Game) (a : Card) :
    List.count a (Seat.all.flatMap fun s => (g.hand s).cards) =
      List.count a (g.hand .zero).cards +
      List.count a (g.hand .one).cards +
      List.count a (g.hand .two).cards +
      List.count a (g.hand .three).cards := by
  simp [Seat.all, List.count_flatMap]
  omega

end LdltHearts
