import Std
import Init.Omega

/-!
# Cards, hand values, and hands

Mirrors `crates/ldlt-blackjack/src/hand.rs` and the card encoding from
`crates/ldlt-cards/src/card.rs`: canonical card index `suit * 13 + rank`,
rank order two through ace, hard values with aces worth one, and the
best-total-at-most-21 promotion of exactly one ace to eleven.
-/

namespace LdltBlackjack

/-- A playing card encoded by canonical index `suit * 13 + rank`. -/
abbrev Card := Fin 52

def cardOfIndex (i : Nat) : Card := ⟨i % 52, Nat.mod_lt i (by decide)⟩

def cardRank (c : Card) : Nat := c.val % 13
def cardSuit (c : Card) : Nat := c.val / 13

/-- Hard Blackjack value: ace 1, faces 10, pips 2..9. -/
def cardValue (c : Card) : Nat :=
  if cardRank c = 12 then 1 else if cardRank c ≤ 7 then cardRank c + 2 else 10

theorem cardValue_bounds (c : Card) : 1 ≤ cardValue c ∧ cardValue c ≤ 10 := by
  unfold cardValue
  have hr : cardRank c < 13 := by
    unfold cardRank
    exact Nat.mod_lt _ (by decide)
  split
  · omega
  · split <;> omega

theorem cardValue_eq_one_iff (c : Card) : cardValue c = 1 ↔ cardRank c = 12 := by
  unfold cardValue
  have hr : cardRank c < 13 := by
    unfold cardRank
    exact Nat.mod_lt _ (by decide)
  split
  · rename_i h
    simp [h]
  · rename_i h
    split <;> simp_all <;> omega

def isAceCard (c : Card) : Bool := cardRank c == 12

def hardTotal (cards : List Card) : Nat := (cards.map cardValue).sum

def aceCount (cards : List Card) : Nat :=
  cards.countP (fun c => cardRank c == 12)

/-- Evaluated hand total: best total not over 21, else hard total. -/
structure HandValue where
  total : Nat
  soft : Bool
  deriving DecidableEq, Repr, Inhabited

namespace HandValue

def isBust (v : HandValue) : Bool := decide (v.total > 21)
def is21 (v : HandValue) : Bool := v.total == 21
def isSoft (v : HandValue) : Bool := v.soft

theorem isBust_eq_true_iff (v : HandValue) :
    v.isBust = true ↔ v.total > 21 := by
  unfold isBust
  exact decide_eq_true_iff

theorem is21_eq_true_iff (v : HandValue) :
    v.is21 = true ↔ v.total = 21 := by
  unfold is21
  exact beq_iff_eq

end HandValue

/-- Whether an ace is promoted to eleven (at least one ace and total ≤ 21). -/
def promotesAce (cards : List Card) : Bool :=
  decide (0 < aceCount cards ∧ hardTotal cards ≤ 11)

theorem promotesAce_eq_true_iff (cards : List Card) :
    promotesAce cards = true ↔ 0 < aceCount cards ∧ hardTotal cards ≤ 11 := by
  unfold promotesAce
  exact decide_eq_true_iff

theorem hardTotal_le_eleven_iff (cards : List Card) :
    hardTotal cards + 10 ≤ 21 ↔ hardTotal cards ≤ 11 := by omega

/-- Rust `hand_value`: aces start at one; promote one ace to eleven when the
total stays at or below 21. -/
def handValue (cards : List Card) : HandValue :=
  if promotesAce cards then
    { total := hardTotal cards + 10, soft := true }
  else
    { total := hardTotal cards, soft := false }

theorem hardTotal_ge_length (cards : List Card) :
    cards.length ≤ hardTotal cards := by
  induction cards with
  | nil => simp [hardTotal]
  | cons c cs ih =>
      unfold hardTotal at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hb := (cardValue_bounds c).1
      omega

theorem aceCount_le_length (cards : List Card) :
    aceCount cards ≤ cards.length := by
  unfold aceCount
  exact List.countP_le_length

theorem hardTotal_ge_aceCount (cards : List Card) :
    aceCount cards ≤ hardTotal cards := by
  have h1 := aceCount_le_length cards
  have h2 := hardTotal_ge_length cards
  omega

theorem handValue_soft_iff (cards : List Card) :
    (handValue cards).soft = true ↔
      0 < aceCount cards ∧ hardTotal cards ≤ 11 := by
  unfold handValue
  by_cases hc : promotesAce cards = true
  · have hp := (promotesAce_eq_true_iff cards).mp hc
    simp [hc, hp]
  · have hp : promotesAce cards = false := by
      cases hb : promotesAce cards with
      | false => rfl
      | true => exact absurd hb hc
    have hnp : ¬ (0 < aceCount cards ∧ hardTotal cards ≤ 11) := by
      intro h
      exact hc ((promotesAce_eq_true_iff cards).mpr h)
    simp [hp, hnp]

theorem handValue_total_eq (cards : List Card) :
    (handValue cards).total =
      if 0 < aceCount cards ∧ hardTotal cards ≤ 11
      then hardTotal cards + 10 else hardTotal cards := by
  unfold handValue
  by_cases hc : promotesAce cards = true
  · have hp := (promotesAce_eq_true_iff cards).mp hc
    simp [hc, hp]
  · have hp : promotesAce cards = false := by
      cases hb : promotesAce cards with
      | false => rfl
      | true => exact absurd hb hc
    have hnp : ¬ (0 < aceCount cards ∧ hardTotal cards ≤ 11) := by
      intro h
      exact hc ((promotesAce_eq_true_iff cards).mpr h)
    simp [hp, hnp]

theorem handValue_total_of_soft_cond (cards : List Card)
    (hc : 0 < aceCount cards ∧ hardTotal cards ≤ 11) :
    (handValue cards).total = hardTotal cards + 10 := by
  rw [handValue_total_eq]
  exact ite_eq_left hc

theorem handValue_total_of_not_soft_cond (cards : List Card)
    (hc : ¬ (0 < aceCount cards ∧ hardTotal cards ≤ 11)) :
    (handValue cards).total = hardTotal cards := by
  rw [handValue_total_eq]
  exact ite_eq_right hc

theorem handValue_soft_total (cards : List Card)
    (h : (handValue cards).soft = true) :
    (handValue cards).total = hardTotal cards + 10 ∧
      (handValue cards).total ≤ 21 := by
  have hc := (handValue_soft_iff cards).mp h
  rw [handValue_total_of_soft_cond cards hc]
  exact ⟨rfl, by omega⟩

theorem handValue_hard_total (cards : List Card)
    (h : (handValue cards).soft = false) :
    (handValue cards).total = hardTotal cards := by
  by_cases hc : 0 < aceCount cards ∧ hardTotal cards ≤ 11
  · have hs : (handValue cards).soft = true := (handValue_soft_iff cards).mpr hc
    rw [hs] at h
    cases h
  · exact handValue_total_of_not_soft_cond cards hc

theorem handValue_soft_imp_ace (cards : List Card)
    (h : (handValue cards).soft = true) :
    0 < aceCount cards := ((handValue_soft_iff cards).mp h).1

theorem handValue_soft_le_21 (cards : List Card)
    (h : (handValue cards).soft = true) :
    (handValue cards).total ≤ 21 := (handValue_soft_total cards h).2

theorem handValue_total_ge_hard (cards : List Card) :
    hardTotal cards ≤ (handValue cards).total := by
  rw [handValue_total_eq]
  by_cases hc : 0 < aceCount cards ∧ hardTotal cards ≤ 11
  · simp [hc]
  · simp [hc]

theorem handValue_total_le_hard_add_ten (cards : List Card) :
    (handValue cards).total ≤ hardTotal cards + 10 := by
  rw [handValue_total_eq]
  by_cases hc : 0 < aceCount cards ∧ hardTotal cards ≤ 11
  · simp [hc]
  · simp [hc]

theorem handValue_bust_iff_hard_gt_21 (cards : List Card) :
    (handValue cards).total > 21 ↔ hardTotal cards > 21 := by
  by_cases hc : 0 < aceCount cards ∧ hardTotal cards ≤ 11
  · rw [handValue_total_of_soft_cond cards hc]
    omega
  · rw [handValue_total_of_not_soft_cond cards hc]

theorem handValue_soft_not_bust (cards : List Card)
    (h : (handValue cards).soft = true) :
    ¬ (handValue cards).total > 21 := by
  have hle := handValue_soft_le_21 cards h
  omega

/-- With two or more aces promoted to eleven the hard-plus-eleven total is
always a bust, since every card has hard value at least one. -/
theorem hardTotal_add_ten_mul_ge_two_bust (cards : List Card) (k : Nat)
    (hkace : k ≤ aceCount cards) (hk2 : 2 ≤ k) :
    21 < hardTotal cards + 10 * k := by
  have hge := hardTotal_ge_aceCount cards
  omega

/-- Any assignment with `k` aces worth eleven that does not bust is at most
the reported total. -/
theorem handValue_best_ace_assignment (cards : List Card) (k : Nat)
    (hkace : k ≤ aceCount cards)
    (h21 : hardTotal cards + 10 * k ≤ 21) :
    hardTotal cards + 10 * k ≤ (handValue cards).total := by
  by_cases hc : 0 < aceCount cards ∧ hardTotal cards ≤ 11
  · rw [handValue_total_of_soft_cond cards hc]
    have hk1 : k ≤ 1 := by
      by_cases hk2 : 2 ≤ k
      · have hb := hardTotal_add_ten_mul_ge_two_bust cards k hkace hk2
        omega
      · omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  · rw [handValue_total_of_not_soft_cond cards hc]
    have hk0 : k = 0 := by
      by_cases hk1 : 1 ≤ k
      · by_cases ha : 0 < aceCount cards
        · have hgt : 11 < hardTotal cards := by
            have : ¬ hardTotal cards ≤ 11 := fun hle => hc ⟨ha, hle⟩
            omega
          omega
        · have ha0 : aceCount cards = 0 := by omega
          omega
      · omega
    subst hk0
    omega

/-- When the reported total is at most 21 it corresponds to a valid assignment
of aces (zero or one ace worth eleven). -/
theorem handValue_valid_ace_assignment (cards : List Card)
    (_h : (handValue cards).total ≤ 21) :
    ∃ k, k ≤ aceCount cards ∧
      hardTotal cards + 10 * k = (handValue cards).total := by
  by_cases hc : 0 < aceCount cards ∧ hardTotal cards ≤ 11
  · refine ⟨1, hc.1, ?_⟩
    rw [handValue_total_of_soft_cond cards hc]
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [handValue_total_of_not_soft_cond cards hc]
    omega

/-- The reported soft/hard flag is true exactly when one ace is counted as 11. -/
theorem handValue_soft_iff_one_ace_promoted (cards : List Card) :
    (handValue cards).soft = true ↔
      hardTotal cards + 10 ≤ 21 ∧ 0 < aceCount cards := by
  rw [handValue_soft_iff]
  constructor
  · intro h; exact ⟨(hardTotal_le_eleven_iff cards).mpr h.2, h.1⟩
  · intro h; exact ⟨h.2, (hardTotal_le_eleven_iff cards).mp h.1⟩

-- Named documentation examples, all kernel-checked by reduction.
theorem handValue_empty :
    handValue [] = ⟨0, false⟩ := by decide

theorem handValue_A6 : handValue [cardOfIndex 12, cardOfIndex 4] = ⟨17, true⟩ := by decide

theorem handValue_A6T :
    handValue [cardOfIndex 12, cardOfIndex 4, cardOfIndex 8] = ⟨17, false⟩ := by decide

theorem handValue_AA : handValue [cardOfIndex 12, cardOfIndex 25] = ⟨12, true⟩ := by decide

theorem handValue_AA9 :
    handValue [cardOfIndex 12, cardOfIndex 25, cardOfIndex 7] = ⟨21, true⟩ := by decide

theorem handValue_AA95 :
    handValue [cardOfIndex 12, cardOfIndex 25, cardOfIndex 7, cardOfIndex 3] =
      ⟨16, false⟩ := by decide

theorem handValue_AAA8 :
    handValue [cardOfIndex 12, cardOfIndex 25, cardOfIndex 38, cardOfIndex 6] =
      ⟨21, true⟩ := by decide

theorem handValue_AAAA10 :
    handValue [cardOfIndex 12, cardOfIndex 25, cardOfIndex 38, cardOfIndex 51,
      cardOfIndex 8] = ⟨14, false⟩ := by decide

theorem handValue_TT2 :
    handValue [cardOfIndex 8, cardOfIndex 21, cardOfIndex 0] = ⟨22, false⟩ := by decide

/-- Maximum cards stored in a hand, matching `MAX_HAND_CARDS`. -/
def MAX_HAND_CARDS : Nat := 32

/-- Fixed-capacity hand modelled as a list plus its double-down marker. -/
structure Hand where
  cards : List Card
  doubled : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Hand

def empty : Hand := { cards := [], doubled := false }

def fromCards (cs : List Card) : Option Hand :=
  if cs.length ≤ MAX_HAND_CARDS then some { cards := cs, doubled := false } else none

def push (h : Hand) (c : Card) : Hand :=
  if h.cards.length < MAX_HAND_CARDS then
    { h with cards := h.cards ++ [c] }
  else
    h

def markDoubled (h : Hand) : Hand := { h with doubled := true }

def len (h : Hand) : Nat := h.cards.length

def value (h : Hand) : HandValue := handValue h.cards

/-- Two-card 21, exactly matching `Hand::is_blackjack`. -/
def isBlackjack (h : Hand) : Bool :=
  h.cards.length == 2 && (handValue h.cards).total == 21

def isBust (h : Hand) : Bool := (handValue h.cards).isBust

def is21 (h : Hand) : Bool := (handValue h.cards).is21

theorem push_length_le (h : Hand) (c : Card)
    (hvalid : h.cards.length ≤ MAX_HAND_CARDS) :
    (h.push c).cards.length ≤ MAX_HAND_CARDS := by
  unfold push
  by_cases hlen : h.cards.length < MAX_HAND_CARDS
  · simp [hlen]
    omega
  · simp [hlen]
    exact hvalid

theorem push_length_of_lt (h : Hand) (c : Card)
    (hlen : h.cards.length < MAX_HAND_CARDS) :
    (h.push c).cards.length = h.cards.length + 1 := by
  unfold push
  simp [hlen]

theorem push_length_of_full (h : Hand) (c : Card)
    (hlen : MAX_HAND_CARDS ≤ h.cards.length) :
    (h.push c) = h := by
  unfold push
  have : ¬ h.cards.length < MAX_HAND_CARDS := by omega
  simp [this]

theorem push_cards_append (h : Hand) (c : Card)
    (hlen : h.cards.length < MAX_HAND_CARDS) :
    (h.push c).cards = h.cards ++ [c] := by
  unfold push
  simp [hlen]

theorem isBlackjack_eq_true_iff (h : Hand) :
    h.isBlackjack = true ↔ h.cards.length = 2 ∧ (handValue h.cards).total = 21 := by
  unfold isBlackjack
  simp [Bool.and_eq_true, beq_iff_eq]

theorem isBlackjack_imp_len (h : Hand)
    (hb : h.isBlackjack = true) : h.cards.length = 2 :=
  ((isBlackjack_eq_true_iff h).mp hb).1

theorem isBlackjack_imp_21 (h : Hand)
    (hb : h.isBlackjack = true) : (handValue h.cards).total = 21 :=
  ((isBlackjack_eq_true_iff h).mp hb).2

theorem isBust_eq_true_iff (h : Hand) :
    h.isBust = true ↔ (handValue h.cards).total > 21 := by
  unfold isBust
  exact HandValue.isBust_eq_true_iff _

end Hand

end LdltBlackjack
