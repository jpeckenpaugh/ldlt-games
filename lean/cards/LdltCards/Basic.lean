/-!
# Card values, suits, ranks, colors, and canonical encoding

Mirrors `crates/ldlt-cards/src/card.rs`.

A `Card` wraps a `Fin 52`, so the Rust invariant that the inner byte is always
in `0..52` is enforced by the type.  Card indices use
`suit.index * 13 + rank.index`; suits are clubs, diamonds, hearts, spades and
ranks are two through ace in canonical encoding order.
-/

namespace LdltCards

/-- Red/dark suit color. -/
inductive Color where
  | red
  | black
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The four French-suited suits in canonical encoding order. -/
inductive Suit where
  | clubs
  | diamonds
  | hearts
  | spades
  deriving DecidableEq, BEq, Repr, Inhabited, Ord

/-- The thirteen ranks in canonical encoding order (`two` through `ace`). -/
inductive Rank where
  | two | three | four | five | six | seven | eight
  | nine | ten | jack | queen | king | ace
  deriving DecidableEq, BEq, Repr, Inhabited, Ord

namespace Suit

/-- All four suits in canonical order. -/
def all : List Suit := [clubs, diamonds, hearts, spades]

/-- Canonical zero-based suit index (`clubs = 0` .. `spades = 3`). -/
def index : Suit → Nat
  | clubs => 0
  | diamonds => 1
  | hearts => 2
  | spades => 3

/-- Converts a canonical index near zero back to a suit. -/
def fromIndex : Nat → Option Suit
  | 0 => some clubs
  | 1 => some diamonds
  | 2 => some hearts
  | 3 => some spades
  | _ => none

/-- Totalized index decoder used by `Card.suit` (out-of-range maps to spades). -/
def ofIndex : Nat → Suit
  | 0 => clubs
  | 1 => diamonds
  | 2 => hearts
  | _ => spades

/-- The color of a suit. -/
def color : Suit → Color
  | clubs => Color.black
  | spades => Color.black
  | diamonds => Color.red
  | hearts => Color.red

/-- Compact display letter used by `Card` display (`C`, `D`, `H`, `S`). -/
def symbol : Suit → Char
  | clubs => 'C'
  | diamonds => 'D'
  | hearts => 'H'
  | spades => 'S'

theorem index_lt (s : Suit) : s.index < 4 := by
  cases s <;> decide

theorem index_all : Suit.all.map Suit.index = [0, 1, 2, 3] := by
  decide

theorem fromIndex_index (s : Suit) : Suit.fromIndex s.index = some s := by
  cases s <;> rfl

theorem index_fromIndex {n : Nat} {s : Suit}
    (h : Suit.fromIndex n = some s) : s.index = n := by
  match n with
  | 0 => cases s <;> simp [Suit.fromIndex, Suit.index] at h ⊢
  | 1 => cases s <;> simp [Suit.fromIndex, Suit.index] at h ⊢
  | 2 => cases s <;> simp [Suit.fromIndex, Suit.index] at h ⊢
  | 3 => cases s <;> simp [Suit.fromIndex, Suit.index] at h ⊢
  | k + 4 => cases s <;> simp [Suit.fromIndex, Suit.index] at h

theorem fromIndex_eq_some_iff (n : Nat) (s : Suit) :
    Suit.fromIndex n = some s ↔ n = s.index := by
  constructor
  · intro h; exact (index_fromIndex h).symm
  · intro h; subst h; exact fromIndex_index s

theorem ofIndex_index (s : Suit) : Suit.ofIndex s.index = s := by
  cases s <;> rfl

theorem color_clubs : Suit.clubs.color = Color.black := rfl
theorem color_diamonds : Suit.diamonds.color = Color.red := rfl
theorem color_hearts : Suit.hearts.color = Color.red := rfl
theorem color_spades : Suit.spades.color = Color.black := rfl

theorem color_all :
    Suit.all.map Suit.color =
      [Color.black, Color.red, Color.red, Color.black] := by
  decide

theorem color_red_iff (s : Suit) :
    s.color = Color.red ↔ s = diamonds ∨ s = hearts := by
  cases s <;> decide

theorem color_black_iff (s : Suit) :
    s.color = Color.black ↔ s = clubs ∨ s = spades := by
  cases s <;> decide

theorem color_eq_red_or_black (s : Suit) :
    s.color = Color.red ∨ s.color = Color.black := by
  cases s <;> decide

end Suit

namespace Rank

/-- All thirteen ranks in canonical order. -/
def all : List Rank :=
  [two, three, four, five, six, seven, eight, nine, ten, jack, queen, king, ace]

/-- Canonical zero-based rank index (`two = 0` .. `ace = 12`). -/
def index : Rank → Nat
  | two => 0 | three => 1 | four => 2 | five => 3 | six => 4
  | seven => 5 | eight => 6 | nine => 7 | ten => 8 | jack => 9
  | queen => 10 | king => 11 | ace => 12

/-- Converts a canonical rank index back to a rank, rejecting values above 12. -/
def fromIndex : Nat → Option Rank
  | 0 => some two | 1 => some three | 2 => some four | 3 => some five
  | 4 => some six | 5 => some seven | 6 => some eight | 7 => some nine
  | 8 => some ten | 9 => some jack | 10 => some queen | 11 => some king
  | 12 => some ace | _ => none

/-- Totalized index decoder used by `Card.rank` (out-of-range maps to ace). -/
def ofIndex : Nat → Rank
  | 0 => two | 1 => three | 2 => four | 3 => five
  | 4 => six | 5 => seven | 6 => eight | 7 => nine
  | 8 => ten | 9 => jack | 10 => queen | 11 => king
  | _ => ace

/-- Compact display symbol (`2`..`9`, `T`, `J`, `Q`, `K`, `A`). -/
def symbol : Rank → Char
  | two => '2' | three => '3' | four => '4' | five => '5'
  | six => '6' | seven => '7' | eight => '8' | nine => '9'
  | ten => 'T' | jack => 'J' | queen => 'Q' | king => 'K' | ace => 'A'

theorem index_lt (r : Rank) : r.index < 13 := by
  cases r <;> decide

theorem index_all : Rank.all.map Rank.index = List.range 13 := by
  decide

theorem fromIndex_index (r : Rank) : Rank.fromIndex r.index = some r := by
  cases r <;> rfl

theorem index_fromIndex {n : Nat} {r : Rank}
    (h : Rank.fromIndex n = some r) : r.index = n := by
  match n with
  | 0 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 1 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 2 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 3 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 4 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 5 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 6 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 7 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 8 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 9 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 10 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 11 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | 12 => cases r <;> simp [Rank.fromIndex, Rank.index] at h ⊢
  | k + 13 => cases r <;> simp [Rank.fromIndex, Rank.index] at h

theorem fromIndex_eq_some_iff (n : Nat) (r : Rank) :
    Rank.fromIndex n = some r ↔ n = r.index := by
  constructor
  · intro h; exact (index_fromIndex h).symm
  · intro h; subst h; exact fromIndex_index r

theorem ofIndex_index (r : Rank) : Rank.ofIndex r.index = r := by
  cases r <;> rfl

theorem nine_index : Rank.nine.index = 7 := rfl
theorem ten_index : Rank.ten.index = 8 := rfl
theorem ace_index : Rank.ace.index = 12 := rfl

theorem rank_ge_nine_iff (r : Rank) :
    7 ≤ r.index ↔ r = nine ∨ r = ten ∨ r = jack ∨ r = queen ∨
      r = king ∨ r = ace := by
  cases r <;> decide

end Rank

/-- A compact playing card with canonical index `suit * 13 + rank` in `0..52`. -/
structure Card where
  idx : Fin 52
  deriving DecidableEq, BEq, Repr, Inhabited, Ord

namespace Card

/-- The rank count per suit. -/
def ranksPerSuit : Nat := 13

/-- The standard deck length. -/
def standardLen : Nat := 52

/-- Creates a card from a rank and a suit (`suit * 13 + rank`). -/
def new (r : Rank) (s : Suit) : Card :=
  have h : s.index * 13 + r.index < 52 := by
    have hs := s.index_lt
    have hr := r.index_lt
    omega
  ⟨⟨s.index * 13 + r.index, h⟩⟩

/-- Creates a card from a canonical index in `0..52`, rejecting values at least 52. -/
def fromIndex (n : Nat) : Option Card :=
  if h : n < 52 then some ⟨⟨n, h⟩⟩ else none

/-- Wraps a bounded `Fin 52` directly. -/
def ofFin (i : Fin 52) : Card := ⟨i⟩

/-- The canonical card index in `0..52`. -/
def index (c : Card) : Nat := c.idx.val

/-- The bounded index as a `Fin 52`. -/
def indexFin (c : Card) : Fin 52 := c.idx

/-- The canonical rank (`index % 13`). -/
def rank (c : Card) : Rank := Rank.ofIndex (c.index % 13)

/-- The canonical suit (`index / 13`). -/
def suit (c : Card) : Suit := Suit.ofIndex (c.index / 13)

/-- The color of the card's suit. -/
def color (c : Card) : Color := c.suit.color

/-- Compact display string, e.g. `AS` or `TD`. -/
def display (c : Card) : String :=
  String.ofList [c.rank.symbol, c.suit.symbol]

/-- Canonical encoding-order comparison on indices. -/
def compareIndex (a b : Card) : Ordering := compare a.index b.index

/-- Canonical order relation: compare indices. -/
def le (a b : Card) : Bool := decide (a.index ≤ b.index)

theorem index_lt_52 (c : Card) : c.index < 52 := c.idx.isLt
theorem eq_of_idx {a b : Card} (h : a.idx = b.idx) : a = b := by
  cases a
  cases b
  simp_all

theorem index_new (r : Rank) (s : Suit) :
    (Card.new r s).index = s.index * 13 + r.index := rfl

theorem new_index (r : Rank) (s : Suit) :
    (Card.new r s).idx.val = s.index * 13 + r.index := rfl

theorem rank_new (r : Rank) (s : Suit) : (Card.new r s).rank = r := by
  cases s <;> cases r <;> decide

theorem suit_new (r : Rank) (s : Suit) : (Card.new r s).suit = s := by
  cases s <;> cases r <;> decide

theorem color_new (r : Rank) (s : Suit) : (Card.new r s).color = s.color := by
  cases s <;> cases r <;> decide

theorem fromIndex_index (c : Card) : Card.fromIndex c.index = some c := by
  unfold fromIndex
  have h : c.index < 52 := c.index_lt_52
  have hc : (⟨⟨c.index, h⟩⟩ : Card) = c := by
    cases c with
    | mk idx => rfl
  simp [h, hc]

theorem index_fromIndex {n : Nat} {c : Card}
    (h : Card.fromIndex n = some c) : c.index = n := by
  unfold fromIndex at h
  by_cases hn : n < 52
  · simp only [hn, ↓reduceDIte, Option.some.injEq] at h
    subst h
    rfl
  · simp [hn] at h

theorem fromIndex_eq_some_iff (n : Nat) (c : Card) :
    Card.fromIndex n = some c ↔ n = c.index := by
  constructor
  · intro h; exact (index_fromIndex h).symm
  · intro h; subst h; exact fromIndex_index c

theorem fromIndex_ge_52 (n : Nat) (h : 52 ≤ n) : Card.fromIndex n = none := by
  unfold fromIndex
  have : ¬ n < 52 := by omega
  simp [this]

theorem new_rank_suit (c : Card) : Card.new c.rank c.suit = c := by
  have h : ((List.finRange 52).all (fun i =>
      decide (Card.new (Card.ofFin i).rank (Card.ofFin i).suit = Card.ofFin i))) = true := by
    decide
  have hi := List.all_eq_true.mp h c.idx (List.mem_finRange c.idx)
  have hdec := of_decide_eq_true hi
  simpa [Card.ofFin] using hdec

theorem new_injective {r₁ r₂ : Rank} {s₁ s₂ : Suit}
    (h : Card.new r₁ s₁ = Card.new r₂ s₂) : r₁ = r₂ ∧ s₁ = s₂ := by
  constructor
  · have := congrArg Card.rank h
    simpa [rank_new] using this
  · have := congrArg Card.suit h
    simpa [suit_new] using this

theorem new_index_injective {r₁ r₂ : Rank} {s₁ s₂ : Suit}
    (h : Card.new r₁ s₁ = Card.new r₂ s₂) :
    s₁.index * 13 + r₁.index = s₂.index * 13 + r₂.index := by
  have := congrArg Card.index h
  simpa [index_new] using this

theorem color_eq_suit_color (c : Card) : c.color = c.suit.color := rfl

theorem compareIndex_eq_lt_iff (a b : Card) :
    Card.compareIndex a b = .lt ↔ a.index < b.index := by
  unfold compareIndex
  by_cases h : a.index < b.index
  · have hle : a.index ≤ b.index := Nat.le_of_lt h
    have hne : a.index ≠ b.index := Nat.ne_of_lt h
    simp [compare, h, hne]
  · have hge : ¬ a.index < b.index := h
    have hle : ¬ a.index < b.index := h
    -- Compare reduces by splitting on the two indices.
    by_cases heq : a.index = b.index
    · simp [compare, heq, hge]
    · have hgt : b.index < a.index := by omega
      simp [compare, hgt, hge, heq]

theorem le_iff (a b : Card) : Card.le a b = true ↔ a.index ≤ b.index := by
  simp [Card.le]

theorem le_total (a b : Card) : Card.le a b = true ∨ Card.le b a = true := by
  by_cases h : a.index ≤ b.index
  · left; exact (le_iff a b).2 h
  · right; have : b.index ≤ a.index := by omega
    exact (le_iff b a).2 this

theorem le_antisymm {a b : Card} (hab : Card.le a b = true)
    (hba : Card.le b a = true) : a = b := by
  have h1 := (le_iff a b).1 hab
  have h2 := (le_iff b a).1 hba
  have hidx : a.index = b.index := by omega
  cases a with
  | mk aidx =>
    cases b with
    | mk bidx =>
      have : aidx = bidx := Fin.ext hidx
      subst this
      rfl

theorem display_twofClubs : (Card.new .two .clubs).display = "2C" := by decide
theorem display_tenDiamonds : (Card.new .ten .diamonds).display = "TD" := by decide
theorem display_jackHearts : (Card.new .jack .hearts).display = "JH" := by decide
theorem display_aceSpades : (Card.new .ace .spades).display = "AS" := by decide

theorem ace_spades_index : (Card.new .ace .spades).index = 51 := by decide
theorem two_clubs_index : (Card.new .two .clubs).index = 0 := by decide
theorem nine_spades_index : (Card.new .nine .spades).index = 46 := by decide

theorem forall_card_of_all {P : Card → Bool}
    (h : ((List.finRange 52).all (fun i => P (Card.ofFin i))) = true)
    (c : Card) : P c = true := by
  have hi := List.all_eq_true.mp h c.idx (List.mem_finRange c.idx)
  have hc : Card.ofFin c.idx = c := by
    cases c with
    | mk idx => rfl
  rw [hc] at hi
  exact hi

end Card

end LdltCards
