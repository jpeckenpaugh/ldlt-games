import LdltCribbage.Proofs

namespace LdltCribbage

/-! ## Deterministic shuffle and `Game.new` conservation -/

theorem listGetD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α)
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem listSet_self {α : Type} (l : List α) {i : Nat} (h : i < l.length) :
    l.set i l[i] = l := by
  apply List.ext_getElem
  · simp [List.length_set]
  · intro j hj1 hj2
    rw [List.getElem_set]
    by_cases hji : i = j
    · subst hji
      simp
    · simp [hji]

theorem count_pos_of_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (h : a ∈ l) : 0 < List.count a l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      rw [List.count_cons]
      cases (List.mem_cons.mp h) with
      | inl hxa =>
          have hb : (x == a) = true := (beq_iff_eq).mpr hxa.symm
          simp [hb]
      | inr hxs =>
          have hpos := ih hxs
          omega

theorem indicator_le_count {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a c : α) (ha : a ∈ l) :
    (if (a == c) = true then 1 else 0) ≤ List.count c l := by
  by_cases hac : a = c
  · subst hac
    have hb : (a == a) = true := (beq_iff_eq).mpr rfl
    simp only [hb, if_true]
    exact count_pos_of_mem ha
  · have hb : (a == c) = false := by
      cases hbc : (a == c) with
      | false => rfl
      | true => exact absurd ((beq_iff_eq).mp hbc) hac
    simp [hb]

theorem swapPositions_eq {α : Type} [Inhabited α] (l : List α) (i j : Nat) :
    swapPositions l i j =
      (l.set i (l.getD j default)).set j (l.getD i default) := rfl

theorem swapPositions_perm {α : Type} [BEq α] [LawfulBEq α] [Inhabited α]
    (l : List α) {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    (swapPositions l i j).Perm l := by
  rw [swapPositions_eq]
  have hgeti : l.getD i default = l[i] := listGetD_eq_getElem l i default hi
  have hgetj : l.getD j default = l[j] := listGetD_eq_getElem l j default hj
  rw [hgeti, hgetj]
  by_cases hij : i = j
  · subst hij
    rw [listSet_self l hi, listSet_self l hi]
  · apply List.perm_iff_count.mpr
    intro c
    have hlenInner : (l.set i l[j]).length = l.length := List.length_set
    have hjInner : j < (l.set i l[j]).length := by
      rw [hlenInner]; exact hj
    rw [List.count_set (i := j) (a := l[i]) (b := c) hjInner]
    have hidx : (l.set i l[j])[j] = l[j] := by
      rw [List.getElem_set]
      simp [hij]
    rw [hidx]
    rw [List.count_set (i := i) (a := l[j]) (b := c) hi]
    have hci :
        (if (l[i] == c) = true then 1 else 0) ≤ List.count c l :=
      indicator_le_count l l[i] c (List.getElem_mem hi)
    have hrew :
        (((List.count c l -
              (if (l[i] == c) = true then 1 else 0)) +
            (if (l[j] == c) = true then 1 else 0)) -
          (if (l[j] == c) = true then 1 else 0)) +
          (if (l[i] == c) = true then 1 else 0) = List.count c l := by
      omega
    exact hrew

theorem nextBoundedLoop_lt (bound threshold : UInt64) :
    ∀ (fuel : Nat) (st : UInt64), 0 < bound.toNat →
      ∀ r st', nextBoundedLoop bound threshold fuel st = some (r, st') →
        r.toNat < bound.toNat := by
  intro fuel
  induction fuel with
  | zero =>
      intro st _ r st' h
      simp [nextBoundedLoop] at h
  | succ f ih =>
      intro st hb r st' h
      unfold nextBoundedLoop at h
      dsimp only at h
      split at h
      · rename_i vge
        cases h
        rw [UInt64.toNat_mod]
        exact Nat.mod_lt _ hb
      · exact ih _ hb r st' h

theorem nextBoundedFuel_lt (fuel : Nat) (st bound : UInt64)
    (hb : 0 < bound.toNat) :
    (nextBoundedFuel fuel st bound).1.toNat < bound.toNat := by
  unfold nextBoundedFuel
  by_cases h0 : bound = 0
  · subst h0; simp at hb
  · by_cases h1 : bound = 1
    · subst h1; simp [hb]
    · simp only [h0, h1, if_false]
      cases hres : nextBoundedLoop bound ((0 - bound) % bound) fuel st with
      | none => exact hb
      | some r =>
          exact nextBoundedLoop_lt bound ((0 - bound) % bound) fuel st hb r.1 r.2 hres

theorem nextBounded_lt (st bound : UInt64) (hb : 0 < bound.toNat) :
    (nextBounded st bound).1.toNat < bound.toNat :=
  nextBoundedFuel_lt 64 st bound hb

theorem shuffleLoop_spec (i : Nat) (deck : List Card) (st : UInt64)
    (hdeck : deck.length = 52) (hi : i < 52) :
    (shuffleLoop i deck st).1.length = deck.length ∧
    (shuffleLoop i deck st).1.Perm deck := by
  induction i generalizing deck st with
  | zero =>
      simp [shuffleLoop]
  | succ i ih =>
      let bound : UInt64 := UInt64.ofNat (i + 2)
      have hbound : bound.toNat = i + 2 := by
        unfold bound
        have h2 : i + 2 < 2 ^ 64 := by omega
        simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt h2]
      have hb : 0 < bound.toNat := by omega
      let st1 := (nextBounded st bound).2
      let j := (nextBounded st bound).1.toNat
      have hjbound : j < bound.toNat := nextBounded_lt st bound hb
      have hj : j < deck.length := by
        have h1 : j < i + 2 := by
          rw [← hbound]
          exact hjbound
        omega
      have hilt : i + 1 < deck.length := by
        rw [hdeck]; omega
      let deck1 := swapPositions deck (i + 1) j
      have hswap : deck1.Perm deck := swapPositions_perm deck hilt hj
      have hlen1 : deck1.length = 52 := by
        have := hswap.length_eq
        rw [hdeck] at this
        exact this
      have hi' : i < 52 := by omega
      have ihspec := ih deck1 st1 hlen1 hi'
      have hloop : shuffleLoop (i + 1) deck st = shuffleLoop i deck1 st1 := by
        simp only [shuffleLoop]
        rfl
      rw [hloop]
      constructor
      · exact ihspec.1.trans (hlen1.trans hdeck.symm)
      · exact ihspec.2.trans hswap

theorem standardDeck_length : standardDeck.length = 52 := by
  unfold standardDeck
  exact List.length_finRange

end LdltCribbage
