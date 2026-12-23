import LdltCards.CardSet

/-!
# CardSet laws: set algebra, cardinality, ordering, iteration, and bits

All proofs are constructive kernel proofs over the semantic `Fin 52 → Bool`
model and the executable `bits`/`fromBits`/`iterList` functions.
-/

namespace LdltCards

namespace CardSet

/-! ## Basic membership and set algebra -/

theorem contains_empty (c : Card) : empty.contains c = false := rfl

theorem contains_full (c : Card) : full.contains c = true := rfl

theorem mem_empty (i : Fin 52) : empty.mem i = false := rfl

theorem mem_full (i : Fin 52) : full.mem i = true := rfl

theorem insertCard_mem (s : CardSet) (c : Card) (i : Fin 52) :
    (s.insertCard c).mem i = if i = c.idx then true else s.mem i := rfl

theorem removeCard_mem (s : CardSet) (c : Card) (i : Fin 52) :
    (s.removeCard c).mem i = if i = c.idx then false else s.mem i := rfl

theorem insertCard_contains (s : CardSet) (c d : Card) :
    (s.insertCard c).contains d = true ↔ d = c ∨ s.contains d = true := by
  unfold contains insertCard
  dsimp
  by_cases h : d.idx = c.idx
  · have hdc : d = c := Card.eq_of_idx h
    simp [h, hdc]
  · have hdc : d ≠ c := by
      intro heq
      exact h (by rw [heq])
    simp [h, hdc]

theorem removeCard_contains (s : CardSet) (c d : Card) :
    (s.removeCard c).contains d = true ↔ d ≠ c ∧ s.contains d = true := by
  unfold contains removeCard
  dsimp
  by_cases h : d.idx = c.idx
  · have hdc : d = c := Card.eq_of_idx h
    simp [h, hdc]
  · have hdc : d ≠ c := by
      intro heq
      exact h (by rw [heq])
    simp [h, hdc]

theorem insertCard_idem (s : CardSet) (c : Card) :
    (s.insertCard c).insertCard c = s.insertCard c := by
  ext i
  simp only [insertCard_mem]
  split <;> simp_all

theorem removeCard_idem (s : CardSet) (c : Card) :
    (s.removeCard c).removeCard c = s.removeCard c := by
  ext i
  simp only [removeCard_mem]
  split <;> simp_all

theorem insert_remove_same (s : CardSet) (c : Card) :
    (s.insertCard c).removeCard c = s.removeCard c := by
  ext i
  simp only [insertCard_mem, removeCard_mem]
  split <;> simp_all

theorem remove_insert_same (s : CardSet) (c : Card) :
    (s.removeCard c).insertCard c = s.insertCard c := by
  ext i
  simp only [insertCard_mem, removeCard_mem]
  split <;> simp_all

theorem insertCard_twice_contains (s : CardSet) (c d : Card) :
    (s.insertCard c).contains d = (decide (d = c) || s.contains d) := by
  apply Bool.eq_iff_iff.mpr
  unfold contains insertCard
  dsimp
  by_cases h : d.idx = c.idx
  · have hdc : d = c := Card.eq_of_idx h
    simp [h, hdc]
  · have hdc : d ≠ c := by
      intro heq; exact h (by rw [heq])
    simp [h, hdc]

theorem union_mem (a b : CardSet) (i : Fin 52) :
    (a.union b).mem i = (a.mem i || b.mem i) := rfl

theorem intersection_mem (a b : CardSet) (i : Fin 52) :
    (a.intersection b).mem i = (a.mem i && b.mem i) := rfl

theorem difference_mem (a b : CardSet) (i : Fin 52) :
    (a.difference b).mem i = (a.mem i && !b.mem i) := rfl

theorem complement_mem (a : CardSet) (i : Fin 52) :
    a.complement.mem i = !a.mem i := rfl

theorem union_comm (a b : CardSet) : a.union b = b.union a := by
  ext i
  simp [union_mem, Bool.or_comm]

theorem union_assoc (a b c : CardSet) :
    (a.union b).union c = a.union (b.union c) := by
  ext i
  simp [union_mem, Bool.or_assoc]

theorem union_idem (a : CardSet) : a.union a = a := by
  ext i
  simp [union_mem]

theorem union_empty_left (a : CardSet) : empty.union a = a := by
  ext i
  simp [union_mem, empty]

theorem union_empty_right (a : CardSet) : a.union empty = a := by
  ext i
  simp [union_mem, empty]

theorem union_full_left (a : CardSet) : full.union a = full := by
  ext i
  simp [union_mem, full]

theorem union_full_right (a : CardSet) : a.union full = full := by
  ext i
  simp [union_mem, full]

theorem intersection_comm (a b : CardSet) :
    a.intersection b = b.intersection a := by
  ext i
  simp [intersection_mem, Bool.and_comm]

theorem intersection_assoc (a b c : CardSet) :
    (a.intersection b).intersection c = a.intersection (b.intersection c) := by
  ext i
  simp [intersection_mem, Bool.and_assoc]

theorem intersection_idem (a : CardSet) : a.intersection a = a := by
  ext i
  simp [intersection_mem]

theorem intersection_full_left (a : CardSet) : full.intersection a = a := by
  ext i
  simp [intersection_mem, full]

theorem intersection_full_right (a : CardSet) : a.intersection full = a := by
  ext i
  simp [intersection_mem, full]

theorem intersection_empty_left (a : CardSet) : empty.intersection a = empty := by
  ext i
  simp [intersection_mem, empty]

theorem intersection_empty_right (a : CardSet) : a.intersection empty = empty := by
  ext i
  simp [intersection_mem, empty]

theorem difference_eq_intersection_complement (a b : CardSet) :
    a.difference b = a.intersection b.complement := by
  ext i
  simp [difference_mem, intersection_mem, complement_mem]

theorem union_commutative_semilattice_laws (a b c : CardSet) :
    a.union b = b.union a ∧
      (a.union b).union c = a.union (b.union c) ∧
      a.union a = a ∧
      empty.union a = a :=
  ⟨union_comm a b, union_assoc a b c, union_idem a, union_empty_left a⟩

theorem union_difference_intersection (a b : CardSet) :
    (a.difference b).union (a.intersection b) = a := by
  ext i
  cases ha : a.mem i <;> cases hb : b.mem i <;>
    simp [union_mem, intersection_mem, difference_mem, ha, hb]

theorem difference_subset_union (a b : CardSet) :
    a.difference b = a.intersection b.complement ∧
      (a.difference b).union b = a.union b := by
  constructor
  · exact difference_eq_intersection_complement a b
  · ext i
    cases ha : a.mem i <;> cases hb : b.mem i <;>
      simp [union_mem, difference_mem, intersection_mem, complement_mem, ha, hb]

theorem complement_complement (a : CardSet) :
    a.complement.complement = a := by
  ext i
  simp [complement_mem]

theorem complement_empty : empty.complement = full := by
  ext i
  simp [complement_mem, empty, full]

theorem complement_full : full.complement = empty := by
  ext i
  simp [complement_mem, empty, full]

theorem union_complement (a : CardSet) : a.union a.complement = full := by
  ext i
  cases ha : a.mem i <;> simp [union_mem, complement_mem, full, ha]

theorem intersection_complement (a : CardSet) :
    a.intersection a.complement = empty := by
  ext i
  cases ha : a.mem i <;> simp [intersection_mem, complement_mem, empty, ha]

theorem complement_union (a b : CardSet) :
    (a.union b).complement = a.complement.intersection b.complement := by
  ext i
  cases ha : a.mem i <;> cases hb : b.mem i <;>
    simp [union_mem, complement_mem, intersection_mem, ha, hb]

theorem complement_intersection (a b : CardSet) :
    (a.intersection b).complement = a.complement.union b.complement := by
  ext i
  cases ha : a.mem i <;> cases hb : b.mem i <;>
    simp [intersection_mem, complement_mem, union_mem, ha, hb]

/-! ## Cardinality and list counting -/

theorem countP_not_add {α : Type} (p : α → Bool) (l : List α) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      cases h : p a <;> simp [h] <;> omega

theorem countP_or_and {α : Type} (p q : α → Bool) (l : List α) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
      l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons]
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem countP_diff_add_and {α : Type} (p q : α → Bool) (l : List α) :
    l.countP (fun x => p x && !q x) + l.countP (fun x => p x && q x) =
      l.countP p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem countP_congr {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.countP_cons, List.countP_cons, h a (by simp)]
      congr 1
      exact ih (fun x hx => h x (by simp [hx]))

theorem countP_update_true {α : Type} [DecidableEq α]
    (l : List α) (x : α) (p : α → Bool)
    (hx : x ∈ l) (hnd : l.Nodup) :
    l.countP (fun y => if y = x then true else p y) =
      l.countP p + (if p x then 0 else 1) := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha, hndas⟩
      rw [List.countP_cons, List.countP_cons]
      by_cases hax : a = x
      · subst hax
        have htail : as.countP (fun y => if y = a then true else p y) =
            as.countP p := by
          apply countP_congr
          intro y hy
          have hyne : y ≠ a := fun heq => ha (heq ▸ hy)
          simp [hyne]
        rw [htail]
        cases hp : p a <;> simp [hp] <;> omega
      · have hxas : x ∈ as := by
          cases hx with
          | head => exact absurd rfl hax
          | tail _ h => exact h
        have hrec := ih hxas hndas
        simp only [hax, if_false]
        rw [hrec]
        cases hp : p a <;> simp [hp] <;> omega

theorem countP_update_false_add {α : Type} [DecidableEq α]
    (l : List α) (x : α) (p : α → Bool)
    (hx : x ∈ l) (hnd : l.Nodup) :
    l.countP (fun y => if y = x then false else p y) +
        (if p x then 1 else 0) = l.countP p := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha, hndas⟩
      rw [List.countP_cons, List.countP_cons]
      by_cases hax : a = x
      · subst hax
        have htail : as.countP (fun y => if y = a then false else p y) =
            as.countP p := by
          apply countP_congr
          intro y hy
          have hyne : y ≠ a := fun heq => ha (heq ▸ hy)
          simp [hyne]
        rw [htail]
        cases hp : p a <;> simp [hp]
      · have hxas : x ∈ as := by
          cases hx with
          | head => exact absurd rfl hax
          | tail _ h => exact h
        have hrec := ih hxas hndas
        simp only [hax, if_false]
        rw [Nat.add_right_comm, hrec]

theorem len_empty : empty.len = 0 := by
  decide

theorem len_full : full.len = 52 := by
  decide

theorem len_eq_countP (s : CardSet) :
    s.len = (List.finRange 52).countP s.mem := rfl

theorem len_le_52 (s : CardSet) : s.len ≤ 52 := by
  unfold len
  have h := List.countP_le_length (p := s.mem) (l := List.finRange 52)
  simpa using h

theorem len_complement_add (s : CardSet) :
    s.complement.len + s.len = 52 := by
  unfold len complement
  dsimp
  have h := countP_not_add s.mem (List.finRange 52)
  simpa using h

theorem len_union_add_intersection (a b : CardSet) :
    (a.union b).len + (a.intersection b).len = a.len + b.len := by
  unfold len union intersection
  dsimp
  exact countP_or_and a.mem b.mem (List.finRange 52)

theorem len_difference_add_intersection (a b : CardSet) :
    (a.difference b).len + (a.intersection b).len = a.len := by
  unfold len difference intersection
  dsimp
  exact countP_diff_add_and a.mem b.mem (List.finRange 52)

theorem len_insertCard (s : CardSet) (c : Card) :
    (s.insertCard c).len =
      s.len + (if s.contains c then 0 else 1) := by
  unfold len insertCard CardSet.contains
  dsimp
  rw [countP_update_true (List.finRange 52) c.idx s.mem
    (List.mem_finRange c.idx) (List.nodup_finRange 52)]

theorem len_removeCard (s : CardSet) (c : Card) :
    s.len = (s.removeCard c).len + (if s.contains c then 1 else 0) := by
  unfold len removeCard CardSet.contains
  dsimp
  have h := countP_update_false_add (List.finRange 52) c.idx s.mem
    (List.mem_finRange c.idx) (List.nodup_finRange 52)
  exact h.symm

theorem len_insert (s : CardSet) (c : Card) :
    (s.insert c).1.len = (if s.contains c then s.len else s.len + 1) := by
  unfold insert
  dsimp
  rw [len_insertCard]
  cases s.contains c <;> simp

theorem insert_flag_false_if_contains {s : CardSet} {c : Card}
    (h : s.contains c = true) : (s.insert c).2 = false := by
  simp [insert, h]

theorem insert_flag_true_if_not_contains {s : CardSet} {c : Card}
    (h : s.contains c = false) : (s.insert c).2 = true := by
  simp [insert, h]

theorem insertCard_eq_self_of_contains {s : CardSet} {c : Card}
    (h : s.contains c = true) : s.insertCard c = s := by
  ext i
  simp only [insertCard, contains] at h ⊢
  by_cases hi : i = c.idx
  · subst hi; simp [h]
  · simp [hi]

theorem removeCard_eq_self_of_not_contains {s : CardSet} {c : Card}
    (h : s.contains c = false) : s.removeCard c = s := by
  ext i
  simp only [removeCard, contains] at h ⊢
  by_cases hi : i = c.idx
  · subst hi; simp [h]
  · simp [hi]

theorem len_remove (s : CardSet) (c : Card) :
    s.len = (s.remove c).1.len + (if (s.remove c).2 then 1 else 0) := by
  unfold remove
  dsimp
  have h := len_removeCard s c
  simpa only [CardSet.contains] using h

theorem isEmpty_eq_true_iff (s : CardSet) :
    s.isEmpty = true ↔ s.len = 0 := by
  unfold isEmpty len
  rw [List.all_eq_true]
  constructor
  · intro h
    have hfalse : ∀ i ∈ List.finRange 52, s.mem i = false := by
      intro i hi
      have := h i hi
      cases hmem : s.mem i <;> simp [hmem] at this ⊢
    have hcount : (List.finRange 52).countP s.mem =
        (List.finRange 52).countP (fun _ => false) := by
      apply countP_congr
      intro x hx
      exact hfalse x hx
    rw [hcount]
    rfl
  · intro hlen
    have hcount : (List.finRange 52).countP s.mem = 0 := hlen
    have hfilter := List.countP_eq_length_filter (p := s.mem) (l := List.finRange 52)
    rw [hcount] at hfilter
    have hnil : (List.filter s.mem (List.finRange 52)) = [] := by
      apply List.eq_nil_of_length_eq_zero
      omega
    intro i hi
    cases hmem : s.mem i with
    | false => rfl
    | true =>
        have : i ∈ List.filter s.mem (List.finRange 52) :=
          List.mem_filter.mpr ⟨hi, hmem⟩
        simp [hnil] at this

theorem len_eq_zero_of_isEmpty {s : CardSet} (h : s.isEmpty = true) : s.len = 0 :=
  (isEmpty_eq_true_iff s).1 h

theorem filter_length_eq_iff_all {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.length ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a as ih =>
      by_cases hp : p a = true
      · rw [List.filter_cons, if_pos hp, List.length_cons, List.length_cons]
        constructor
        · intro h
          have htail : (as.filter p).length = as.length := by omega
          have hall := ih.1 htail
          intro x hx
          cases hx with
          | head => exact hp
          | tail _ h => exact hall x h
        · intro h
          have ha' := h a (by simp)
          have hall : ∀ x ∈ as, p x = true := fun x hx => h x (by simp [hx])
          have := ih.2 hall
          simp [this]
      · have hpfalse : p a = false := by
          cases h : p a <;> simp_all
        rw [List.filter_cons, if_neg (by simp [hpfalse]), List.length_cons]
        constructor
        · intro h
          have hle := List.length_filter_le p as
          omega
        · intro h
          have := h a (by simp)
          simp [hpfalse] at this

theorem isFull_eq_true_iff (s : CardSet) :
    s.isFull = true ↔ s.len = 52 := by
  unfold isFull len
  rw [List.all_eq_true]
  constructor
  · intro h
    have htrue : ∀ i ∈ List.finRange 52, s.mem i = true := h
    have hcount : (List.finRange 52).countP s.mem =
        (List.finRange 52).countP (fun _ => true) := by
      apply countP_congr
      intro x hx
      exact htrue x hx
    rw [hcount]
    simp
  · intro hlen
    have hf := List.countP_eq_length_filter (p := s.mem) (l := List.finRange 52)
    rw [hf] at hlen
    have hlen' : (List.filter s.mem (List.finRange 52)).length =
        (List.finRange 52).length := by simpa using hlen
    exact (filter_length_eq_iff_all s.mem (List.finRange 52)).1 hlen'

/-! ## Iteration order, membership, and exact length -/

theorem pairwise_filter {α : Type} {R : α → α → Prop} (p : α → Bool)
    {l : List α} (h : l.Pairwise R) : (l.filter p).Pairwise R := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.pairwise_cons] at h
      by_cases hp : p a = true
      · rw [List.filter_cons, if_pos hp, List.pairwise_cons]
        refine ⟨?_, ih h.2⟩
        intro b hb
        exact h.1 b (List.mem_filter.mp hb).1
      · have hpfalse : p a = false := by
          cases h' : p a <;> simp_all
        rw [List.filter_cons, if_neg (by simp [hpfalse])]
        exact ih h.2

theorem finRange_pairwise_lt (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [List.getElem_finRange]
  omega

theorem iterList_nodup (s : CardSet) : s.iterList.Nodup := by
  unfold iterList
  have hfilt : ((List.finRange 52).filter (fun i => s.mem i)).Nodup :=
    List.Sublist.nodup List.filter_sublist (List.nodup_finRange 52)
  rw [List.nodup_iff_pairwise_ne] at hfilt ⊢
  apply List.Pairwise.map Card.ofFin ?_ hfilt
  intro a b hne heq
  apply hne
  have hidx := congrArg Card.idx heq
  change a = b at hidx
  exact hidx

theorem iterList_sorted (s : CardSet) :
    s.iterList.Pairwise (fun a b : Card => a.index < b.index) := by
  unfold iterList
  have hfilt : ((List.finRange 52).filter (fun i => s.mem i)).Pairwise
      (fun a b : Fin 52 => a.val < b.val) :=
    pairwise_filter (fun i => s.mem i) (finRange_pairwise_lt 52)
  exact List.Pairwise.map Card.ofFin
    (fun a b : Fin 52 => fun h => by simpa [Card.ofFin, Card.index] using h) hfilt

theorem iterList_sorted_strict (s : CardSet) :
    ∀ (i j : Nat) (hi : i < s.iterList.length) (hj : j < s.iterList.length),
      i < j → (s.iterList[i]).index < (s.iterList[j]).index := by
  intro i j hi hj hij
  have hp := (List.pairwise_iff_getElem).1 (iterList_sorted s)
  exact hp i j hi hj hij

theorem iterList_length (s : CardSet) : s.iterList.length = s.len := by
  unfold iterList len
  rw [List.length_map, List.countP_eq_length_filter]

theorem iterList_mem_iff (s : CardSet) (c : Card) :
    c ∈ s.iterList ↔ s.contains c = true := by
  unfold iterList contains
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (List.mem_filter.mp hi).2
  · intro hc
    refine ⟨c.idx, ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange c.idx, hc⟩
    · cases c with
      | mk idx => rfl

/-! ## Reverse iteration -/

theorem iterRevList_length (s : CardSet) :
    s.iterRevList.length = s.len := by
  simp [iterRevList, List.length_reverse, iterList_length]

theorem iterRevList_mem_iff (s : CardSet) (c : Card) :
    c ∈ s.iterRevList ↔ s.contains c = true := by
  simp [iterRevList, iterList_mem_iff]

theorem iterRevList_nodup (s : CardSet) : s.iterRevList.Nodup := by
  unfold iterRevList
  rw [List.nodup_iff_pairwise_ne, List.pairwise_reverse]
  simpa [ne_comm] using (List.nodup_iff_pairwise_ne.mp (iterList_nodup s))

theorem iterRevList_sorted (s : CardSet) :
    s.iterRevList.Pairwise (fun a b : Card => b.index < a.index) := by
  unfold iterRevList
  rw [List.pairwise_reverse]
  simpa using iterList_sorted s

/-! ## Bit encoding and masking -/

theorem bitsAux_lt : ∀ (m : Nat) (f : Fin m → Bool),
    bitsAux m f < 2 ^ m
  | 0, _ => by simp [bitsAux]
  | m + 1, f => by
      unfold bitsAux
      have hrec := bitsAux_lt m (fun i => f i.succ)
      have hb : (if f 0 then 1 else 0) ≤ 1 := by
        cases f 0 <;> simp
      rw [Nat.pow_succ]
      omega

theorem bits_lt (s : CardSet) : s.bits < 2 ^ 52 :=
  bitsAux_lt 52 s.mem

theorem testBit_step_zero (b : Bool) (r : Nat) :
    ((if b then 1 else 0) + 2 * r).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b
  · simp
  · simp only [Bool.false_eq_true, if_false, if_true, Nat.zero_add]
    have hcomm : 1 + 2 * r = 1 + r * 2 := by omega
    rw [hcomm, Nat.add_mul_mod_self_right]
    decide

theorem half_step (b : Bool) (r : Nat) :
    ((if b then 1 else 0) + 2 * r) / 2 = r := by
  have hcomm : (if b then 1 else 0) + 2 * r =
      (if b then 1 else 0) + r * 2 := by omega
  rw [hcomm, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  cases b
  · simp
  · simp only [Bool.false_eq_true, if_false, if_true]
    rw [Nat.div_eq_of_lt (by decide : 1 < 2)]
    simp

theorem testBit_bitsAux : ∀ (m : Nat) (f : Fin m → Bool) (i : Nat),
    (bitsAux m f).testBit i = if h : i < m then f ⟨i, h⟩ else false
  | 0, f, i => by
      simp [bitsAux, Nat.testBit_eq_decide_div_mod_eq]
  | m + 1, f, i => by
      rw [bitsAux]
      cases i with
      | zero =>
          rw [testBit_step_zero]
          simp
      | succ i =>
          rw [Nat.testBit_succ, half_step]
          rw [testBit_bitsAux m (fun j => f j.succ) i]
          by_cases hi : i < m
          · have hi' : i + 1 < m + 1 := by omega
            simp [hi, hi']
          · have hi' : ¬ (i + 1 < m + 1) := by omega
            simp [hi, hi']

theorem fromBits_mem (n : Nat) (i : Fin 52) :
    (fromBits n).mem i = n.testBit i.val := rfl

theorem bits_fromBits (n : Nat) :
    (fromBits n).bits = n % 2 ^ 52 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (bitsAux 52 (fun j : Fin 52 => n.testBit j.val)).testBit i =
    (n % 2 ^ 52).testBit i
  rw [testBit_bitsAux 52 (fun j : Fin 52 => n.testBit j.val) i]
  by_cases hi : i < 52
  · rw [Nat.testBit_mod_two_pow]
    simp [hi]
  · have hl : (if h : i < 52 then n.testBit (⟨i, h⟩ : Fin 52).val else false) = false := by
      simp [hi]
    have hr : (n % 2 ^ 52).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (Nat.mod_lt n (by decide : 0 < 2 ^ 52))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [hl, hr]

theorem fromBits_bits (s : CardSet) :
    fromBits s.bits = s := by
  ext i
  change (bitsAux 52 s.mem).testBit i.val = s.mem i
  rw [testBit_bitsAux 52 s.mem i.val]
  simp [i.isLt]

theorem fromBits_high_bits_irrel (n : Nat) :
    fromBits (n % 2 ^ 52) = fromBits n := by
  ext i
  change (n % 2 ^ 52).testBit i.val = n.testBit i.val
  rw [Nat.testBit_mod_two_pow]
  simp [i.isLt]

end CardSet

end LdltCards
