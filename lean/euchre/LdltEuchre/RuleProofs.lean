import LdltEuchre.Rules

/-!
# Bower, effective-suit, and trick-strength ordering proofs
-/

namespace LdltEuchre

-- ---------------------------------------------------------------------------
-- Suit colours and bowers
-- ---------------------------------------------------------------------------

theorem sameColor_symm (a b : Suit) : sameColor a b = sameColor b a := by
  cases a <;> cases b <;> rfl

theorem sameColor_self (a : Suit) : sameColor a a = false := by
  cases a <;> rfl

theorem sameColor_eq_true_iff (a b : Suit) :
    sameColor a b = true ↔
      (a = .clubs ∧ b = .spades) ∨ (a = .spades ∧ b = .clubs) ∨
        (a = .diamonds ∧ b = .hearts) ∨ (a = .hearts ∧ b = .diamonds) := by
  cases a <;> cases b <;> decide

theorem isRightBower_eq_true_iff (c : Card) (t : Suit) :
    isRightBower c t = true ↔ c.rank = .jack ∧ c.suit = t := by
  unfold isRightBower
  cases c with
  | mk s r =>
      cases r <;> cases s <;> cases t <;> decide

theorem isLeftBower_eq_true_iff (c : Card) (t : Suit) :
    isLeftBower c t = true ↔
      c.rank = .jack ∧ c.suit ≠ t ∧ sameColor c.suit t = true := by
  unfold isLeftBower
  cases c with
  | mk s r =>
      cases r <;> cases s <;> cases t <;> decide

theorem rightBower_suit_eq (c : Card) (t : Suit)
    (h : isRightBower c t = true) : c.suit = t :=
  ((isRightBower_eq_true_iff c t).mp h).2

theorem leftBower_suit_ne (c : Card) (t : Suit)
    (h : isLeftBower c t = true) : c.suit ≠ t :=
  ((isLeftBower_eq_true_iff c t).mp h).2.1

theorem leftBower_sameColor (c : Card) (t : Suit)
    (h : isLeftBower c t = true) : sameColor c.suit t = true :=
  ((isLeftBower_eq_true_iff c t).mp h).2.2

theorem isLeftBower_false_of_rank_ne_jack (c : Card) (t : Suit)
    (h : c.rank ≠ .jack) : isLeftBower c t = false := by
  cases hb : isLeftBower c t
  · rfl
  · exfalso
    exact h ((isLeftBower_eq_true_iff c t).mp hb).1

theorem isLeftBower_false_of_suit_eq (c : Card) (t : Suit)
    (h : c.suit = t) : isLeftBower c t = false := by
  cases hb : isLeftBower c t
  · rfl
  · exact absurd h (leftBower_suit_ne c t hb)

theorem rightBower_not_left (c : Card) (t : Suit)
    (h : isRightBower c t = true) : isLeftBower c t = false :=
  isLeftBower_false_of_suit_eq c t (rightBower_suit_eq c t h)

theorem leftBower_not_right (c : Card) (t : Suit)
    (h : isLeftBower c t = true) : isRightBower c t = false := by
  have hne := leftBower_suit_ne c t h
  cases hb : isRightBower c t
  · rfl
  · exfalso
    exact hne (rightBower_suit_eq c t hb)

theorem bowers_disjoint (c : Card) (t : Suit) :
    ¬(isRightBower c t = true ∧ isLeftBower c t = true) := by
  rintro ⟨hr, hl⟩
  exact leftBower_suit_ne c t hl (rightBower_suit_eq c t hr)

theorem rightBower_is_jack (c : Card) (t : Suit)
    (h : isRightBower c t = true) : c.rank = .jack :=
  ((isRightBower_eq_true_iff c t).mp h).1

theorem leftBower_is_jack (c : Card) (t : Suit)
    (h : isLeftBower c t = true) : c.rank = .jack :=
  ((isLeftBower_eq_true_iff c t).mp h).1

theorem leftBower_effectiveSuit (c : Card) (t : Suit)
    (h : isLeftBower c t = true) : effectiveSuit c (some t) = t := by
  unfold effectiveSuit
  simp [h]

theorem notLeftBower_effectiveSuit (c : Card) (t : Suit)
    (h : isLeftBower c t = false) : effectiveSuit c (some t) = c.suit := by
  unfold effectiveSuit
  simp [h]

theorem effectiveSuit_none (c : Card) : effectiveSuit c none = c.suit := rfl

theorem effectiveSuit_eq_trump_iff (c : Card) (t : Suit) :
    effectiveSuit c (some t) = t ↔ c.suit = t ∨ isLeftBower c t = true := by
  unfold effectiveSuit
  by_cases h : isLeftBower c t = true
  · have hne := leftBower_suit_ne c t h
    simp [h, hne]
  · have hf : isLeftBower c t = false := by
      cases hb : isLeftBower c t <;> simp_all
    simp [hf]

theorem rightBower_effectiveSuit (c : Card) (t : Suit)
    (h : isRightBower c t = true) : effectiveSuit c (some t) = t := by
  have hs := rightBower_suit_eq c t h
  have hn := rightBower_not_left c t h
  rw [notLeftBower_effectiveSuit c t hn, hs]

theorem effectiveSuit_eq_suit_or_trump (c : Card) (t : Suit) :
    effectiveSuit c (some t) = c.suit ∨ effectiveSuit c (some t) = t := by
  unfold effectiveSuit
  by_cases h : isLeftBower c t = true <;> simp [h]

-- ---------------------------------------------------------------------------
-- Strength values
-- ---------------------------------------------------------------------------

theorem trumpStrength_some_bounds {c : Card} {t : Suit} {s : Nat}
    (h : trumpStrength c t = some s) : 1 ≤ s ∧ s ≤ 7 := by
  unfold trumpStrength at h
  by_cases hjack : c.rank = Rank.jack
  · simp only [hjack, ite_true] at h
    by_cases hsuit : c.suit = t
    · simp [hsuit] at h
      omega
    · have hne : c.suit ≠ t := hsuit
      simp only [hne, ite_true] at h
      by_cases hcolor : sameColor c.suit t = true
      · simp [hcolor] at h
        omega
      · simp [hcolor] at h
  · simp only [hjack, ite_false] at h
    by_cases hsuit : c.suit = t
    · have hne : ¬ c.suit ≠ t := by simp [hsuit]
      simp only [hne, ite_false] at h
      cases hr : c.rank <;> simp [hr] at h ⊢ <;> omega
    · have hne : c.suit ≠ t := hsuit
      simp [hne] at h

theorem trumpStrength_right_bower (c : Card) (t : Suit)
    (h : isRightBower c t = true) : trumpStrength c t = some 7 := by
  have hr := rightBower_is_jack c t h
  have hs := rightBower_suit_eq c t h
  unfold trumpStrength
  simp [hr, hs]

theorem trumpStrength_left_bower (c : Card) (t : Suit)
    (h : isLeftBower c t = true) : trumpStrength c t = some 6 := by
  have hr := leftBower_is_jack c t h
  have hne := leftBower_suit_ne c t h
  have hc := leftBower_sameColor c t h
  unfold trumpStrength
  simp [hr, hne, hc]

theorem nonTrumpStrength_some_bounds {c : Card} {s : Nat}
    (h : nonTrumpStrength c = some s) : 1 ≤ s ∧ s ≤ 6 := by
  unfold nonTrumpStrength at h
  cases hr : c.rank <;> simp [hr] at h <;> omega

theorem trickStrength_category_le_two (c : Card) (led t : Suit) :
    (trickStrength c led t).category ≤ 2 := by
  unfold trickStrength
  by_cases h1 : effectiveSuit c (some t) = t
  · simp [h1]
  · by_cases h2 : effectiveSuit c (some t) = led
    · have hlt : led ≠ t := by intro hl; exact h1 (by rw [h2, hl])
      simp [h1, h2, hlt]
    · simp [h1, h2]

theorem trickStrength_power_le_seven (c : Card) (led t : Suit) :
    (trickStrength c led t).power ≤ 7 := by
  unfold trickStrength
  by_cases h1 : effectiveSuit c (some t) = t
  · simp only [h1, ite_true]
    cases ht : trumpStrength c t with
    | none => simp
    | some s =>
        have hb := trumpStrength_some_bounds ht
        simp [hb.2]
  · simp only [h1, ite_false]
    by_cases h2 : effectiveSuit c (some t) = led
    · have hlt : led ≠ t := by intro hl; exact h1 (by rw [h2, hl])
      simp only [h2, ite_true]
      cases hn : nonTrumpStrength c with
      | none => simp
      | some s =>
          have hb := nonTrumpStrength_some_bounds hn
          simp only [hn, Option.getD_some]
          omega
    · simp [h2]

theorem trickStrength_category_eq_two_iff (c : Card) (led t : Suit) :
    (trickStrength c led t).category = 2 ↔ effectiveSuit c (some t) = t := by
  unfold trickStrength
  by_cases h1 : effectiveSuit c (some t) = t
  · simp [h1]
  · by_cases h2 : effectiveSuit c (some t) = led
    · have hlt : led ≠ t := by intro hl; exact h1 (by rw [h2, hl])
      simp [h1, h2, hlt]
    · simp [h1, h2]

theorem trickStrength_category_eq_one_iff (c : Card) (led t : Suit) :
    (trickStrength c led t).category = 1 ↔
      effectiveSuit c (some t) ≠ t ∧ effectiveSuit c (some t) = led := by
  unfold trickStrength
  by_cases h1 : effectiveSuit c (some t) = t
  · simp [h1]
  · by_cases h2 : effectiveSuit c (some t) = led
    · have hlt : led ≠ t := by intro hl; exact h1 (by rw [h2, hl])
      simp [h1, h2, hlt]
    · simp [h1, h2]

theorem trickStrength_category_eq_zero_iff (c : Card) (led t : Suit) :
    (trickStrength c led t).category = 0 ↔
      effectiveSuit c (some t) ≠ t ∧ effectiveSuit c (some t) ≠ led := by
  unfold trickStrength
  by_cases h1 : effectiveSuit c (some t) = t
  · simp [h1]
  · by_cases h2 : effectiveSuit c (some t) = led
    · have hlt : led ≠ t := by intro hl; exact h1 (by rw [h2, hl])
      simp [h1, h2, hlt]
    · simp [h1, h2]

theorem trickStrength_trump_category (c : Card) (led t : Suit)
    (h : effectiveSuit c (some t) = t) :
    (trickStrength c led t).category = 2 :=
  (trickStrength_category_eq_two_iff c led t).mpr h

theorem trickStrength_category_eq_two_of_trump (c : Card) (led t : Suit)
    (h : effectiveSuit c (some t) = t) :
    (trickStrength c led t).category = 2 :=
  trickStrength_trump_category c led t h

theorem trickStrength_category_eq_one_of_led (c : Card) (led t : Suit)
    (h1 : effectiveSuit c (some t) ≠ t)
    (h2 : effectiveSuit c (some t) = led) :
    (trickStrength c led t).category = 1 :=
  (trickStrength_category_eq_one_iff c led t).mpr ⟨h1, h2⟩

theorem trickStrength_category_eq_zero_of_off (c : Card) (led t : Suit)
    (h1 : effectiveSuit c (some t) ≠ t)
    (h2 : effectiveSuit c (some t) ≠ led) :
    (trickStrength c led t).category = 0 :=
  (trickStrength_category_eq_zero_iff c led t).mpr ⟨h1, h2⟩

-- ---------------------------------------------------------------------------
-- Lexicographic key order
-- ---------------------------------------------------------------------------

namespace TrickKey

theorem beats_eq_true_iff (a b : TrickKey) :
    a.beats b = true ↔
      a.category > b.category ∨
        (a.category = b.category ∧ a.power > b.power) := by
  unfold beats
  simp

theorem beats_irrefl (a : TrickKey) : a.beats a = false := by
  unfold beats
  simp

theorem beats_asymm {a b : TrickKey} (h : a.beats b = true) :
    b.beats a = false := by
  have h' := (beats_eq_true_iff a b).mp h
  unfold beats
  simp only [decide_eq_false_iff_not]
  omega

theorem beats_trans {a b c : TrickKey}
    (h1 : a.beats b = true) (h2 : b.beats c = true) :
    a.beats c = true := by
  rw [beats_eq_true_iff] at h1 h2 ⊢
  omega

theorem beats_total (a b : TrickKey) :
    a.beats b = true ∨ a = b ∨ b.beats a = true := by
  cases a with
  | mk ac ap =>
    cases b with
    | mk bc bp =>
      by_cases hc : ac = bc
      · subst bc
        by_cases hp : ap = bp
        · subst bp
          exact Or.inr (Or.inl rfl)
        · have hlt : ap > bp ∨ bp > ap := by omega
          rcases hlt with h | h
          · exact Or.inl ((beats_eq_true_iff _ _).mpr (Or.inr ⟨rfl, h⟩))
          · exact Or.inr (Or.inr ((beats_eq_true_iff _ _).mpr (Or.inr ⟨rfl, h⟩)))
      · have hlt : ac > bc ∨ bc > ac := by omega
        rcases hlt with h | h
        · exact Or.inl ((beats_eq_true_iff _ _).mpr (Or.inl h))
        · exact Or.inr (Or.inr ((beats_eq_true_iff _ _).mpr (Or.inl h)))

end TrickKey

-- ---------------------------------------------------------------------------
-- Dominance laws for trick keys
-- ---------------------------------------------------------------------------

theorem trumpKey_beats_nonTrumpKey (a b : Card) (led t : Suit)
    (ha : effectiveSuit a (some t) = t)
    (hb : effectiveSuit b (some t) ≠ t) :
    (trickStrength a led t).beats (trickStrength b led t) = true := by
  have hca : (trickStrength a led t).category = 2 :=
    trickStrength_category_eq_two_of_trump a led t ha
  have hcb1 : (trickStrength b led t).category ≠ 2 := by
    intro h
    exact hb ((trickStrength_category_eq_two_iff b led t).mp h)
  have hcb : (trickStrength b led t).category ≤ 1 := by
    have hle := trickStrength_category_le_two b led t
    omega
  rw [TrickKey.beats_eq_true_iff]
  omega

theorem ledKey_beats_offSuitKey (a b : Card) (led t : Suit)
    (ha1 : effectiveSuit a (some t) ≠ t)
    (ha2 : effectiveSuit a (some t) = led)
    (hb1 : effectiveSuit b (some t) ≠ t)
    (hb2 : effectiveSuit b (some t) ≠ led) :
    (trickStrength a led t).beats (trickStrength b led t) = true := by
  have hca : (trickStrength a led t).category = 1 :=
    trickStrength_category_eq_one_of_led a led t ha1 ha2
  have hcb : (trickStrength b led t).category = 0 :=
    trickStrength_category_eq_zero_of_off b led t hb1 hb2
  rw [TrickKey.beats_eq_true_iff]
  omega

theorem category_strict_beats {a b : TrickKey} (h : a.category > b.category) :
    a.beats b = true :=
  (TrickKey.beats_eq_true_iff a b).mpr (Or.inl h)

theorem same_category_beats_power {a b : TrickKey}
    (hc : a.category = b.category) (hp : a.power > b.power) :
    a.beats b = true :=
  (TrickKey.beats_eq_true_iff a b).mpr (Or.inr ⟨hc, hp⟩)

theorem right_bower_beats_left_bower (right left : Card) (t led : Suit)
    (hr : isRightBower right t = true)
    (hl : isLeftBower left t = true) :
    (trickStrength right led t).beats (trickStrength left led t) = true := by
  have hcatR : (trickStrength right led t).category = 2 :=
    trickStrength_trump_category right led t (rightBower_effectiveSuit right t hr)
  have hcatL : (trickStrength left led t).category = 2 :=
    trickStrength_trump_category left led t (leftBower_effectiveSuit left t hl)
  have hpR : (trickStrength right led t).power = 7 := by
    unfold trickStrength
    have heff := rightBower_effectiveSuit right t hr
    simp [heff, trumpStrength_right_bower right t hr]
  have hpL : (trickStrength left led t).power = 6 := by
    unfold trickStrength
    have heff := leftBower_effectiveSuit left t hl
    simp [heff, trumpStrength_left_bower left t hl]
  apply same_category_beats_power
  · omega
  · omega

theorem left_bower_beats_trump_ace (left : Card) (ace : Card) (t led : Suit)
    (hl : isLeftBower left t = true)
    (hace : ace.suit = t ∧ ace.rank = .ace) :
    (trickStrength left led t).beats (trickStrength ace led t) = true := by
  have hcatL : (trickStrength left led t).category = 2 :=
    trickStrength_trump_category left led t (leftBower_effectiveSuit left t hl)
  have hcatA : (trickStrength ace led t).category = 2 := by
    apply trickStrength_trump_category
    unfold effectiveSuit
    have hne : isLeftBower ace t = false :=
      isLeftBower_false_of_suit_eq ace t hace.1
    simp [effectiveSuit, hne, hace.1]
  have hpL : (trickStrength left led t).power = 6 := by
    unfold trickStrength
    simp [leftBower_effectiveSuit left t hl, trumpStrength_left_bower left t hl]
  have hpA : (trickStrength ace led t).power = 5 := by
    unfold trickStrength
    have hne : isLeftBower ace t = false :=
      isLeftBower_false_of_suit_eq ace t hace.1
    simp [effectiveSuit, hne, hace.1, hace.2, trumpStrength]
  apply same_category_beats_power
  · omega
  · omega

end LdltEuchre
