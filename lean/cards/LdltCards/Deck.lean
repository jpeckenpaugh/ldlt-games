import LdltCards.CardSetProofs
import LdltCards.Rng

/-!
# Fixed-capacity decks, validation, draw/remove, and seeded shuffle

Mirrors `crates/ldlt-cards/src/deck.rs`.

A `Deck` is modeled as the ordered list of its live cards (bottom to top),
which is exactly Rust's observable `cards()` slice because unused fixed-array
slots are always reset to the placeholder.  Capacity and distinctness are
stated as `Deck.valid`; every constructor and operation preserves it.
-/

namespace LdltCards

/-- The maximum number of cards a deck can hold. -/
def deckCapacity : Nat := 52

/-- Errors from `Deck.fromCards`. -/
inductive DeckError where
  | tooManyCards (count : Nat)
  | duplicateCard (card : Card)
  deriving DecidableEq, Repr

namespace DeckError

/-- Rust `Display` rendering. -/
def display : DeckError → String
  | tooManyCards count => s!"deck holds at most 52 cards, got {count}"
  | duplicateCard card => s!"duplicate card {card.display}"

end DeckError

/-- Fixed-capacity deck, stored as live cards from bottom to top. -/
structure Deck where
  cards : List Card
  deriving DecidableEq, Repr

namespace Deck

/-- The empty deck. -/
def empty : Deck := ⟨[]⟩

/-- All 52 cards in ascending canonical index order. -/
def standardCards : List Card :=
  (List.finRange 52).map Card.ofFin

/-- Standard 52-card deck in ascending canonical order. -/
def standard : Deck := ⟨standardCards⟩

/-- Euchre ranks: nine through ace. -/
def euchreRanks : List Rank :=
  [.nine, .ten, .jack, .queen, .king, .ace]

/-- 24-card euchre deck in ascending canonical index order. -/
def euchreCards : List Card :=
  Suit.all.flatMap (fun s => euchreRanks.map (fun r => Card.new r s))

/-- Euchre deck. -/
def euchre : Deck := ⟨euchreCards⟩

/-- Number of remaining cards. -/
def len (d : Deck) : Nat := d.cards.length

/-- Whether the deck has no cards. -/
def isEmpty (d : Deck) : Bool := d.cards.isEmpty

/-- Whether the deck holds all 52 cards. -/
def isFull (d : Deck) : Bool := d.cards.length == 52

/-- Executable list membership by decidable card equality. -/
def memCard (c : Card) (l : List Card) : Bool :=
  l.any (fun x => decide (c = x))

theorem memCard_eq_true_iff (c : Card) (l : List Card) :
    memCard c l = true ↔ c ∈ l := by
  induction l with
  | nil => simp [memCard]
  | cons x xs ih =>
      simp [memCard, List.any_cons, ih]

/-- Returns true when the card is among the remaining cards. -/
def contains (d : Deck) (c : Card) : Bool := memCard c d.cards

theorem contains_eq_true_iff (d : Deck) (c : Card) :
    d.contains c = true ↔ c ∈ d.cards :=
  memCard_eq_true_iff c d.cards

/-- Remaining cards from bottom to top. -/
def remaining (d : Deck) : List Card := d.cards

/-- Deck validity: distinct live cards and capacity at most 52. -/
def valid (d : Deck) : Prop := d.cards.Nodup ∧ d.cards.length ≤ 52

/-! ## Validation (`from_cards`) -/

/-- Accumulating validation loop: rejects the first card already in `acc`. -/
def fromCardsAux : List Card → List Card → Except DeckError (List Card)
  | [], acc => .ok acc.reverse
  | c :: cs, acc =>
      if memCard c acc then .error (.duplicateCard c)
      else fromCardsAux cs (c :: acc)

/-- Builds a deck from distinct cards, preserving order. -/
def fromCards (cards : List Card) : Except DeckError Deck :=
  if cards.length > 52 then
    .error (.tooManyCards cards.length)
  else
    match fromCardsAux cards [] with
    | .ok live => .ok ⟨live⟩
    | .error e => .error e

/-! ## Draw and ordered remove -/

/-- Splits off the last card (the top/end card), if any. -/
def popLast? : List Card → Option (List Card × Card)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: xs =>
      match popLast? (y :: xs) with
      | some (rest, last) => some (x :: rest, last)
      | none => none

/-- Removes and returns the top/end card. -/
def draw (d : Deck) : Option Card × Deck :=
  match popLast? d.cards with
  | some (rest, last) => (some last, ⟨rest⟩)
  | none => (none, d)

/-- Removes the first occurrence of `card`, preserving the order of the rest. -/
def removeFirstCard (c : Card) : List Card → List Card × Bool
  | [] => ([], false)
  | x :: xs =>
      if x = c then (xs, true)
      else
        let r := removeFirstCard c xs
        (x :: r.1, r.2)

/-- Ordered removal of a card; returns the mutation flag and new deck. -/
def remove (d : Deck) (c : Card) : Bool × Deck :=
  let r := removeFirstCard c d.cards
  (r.2, ⟨r.1⟩)

/-! ## Shuffle -/

/-- Descending Fisher–Yates shuffle of a card list using SplitMix64. -/
def shuffleCards (cards : List Card) (rng : SplitMix64) :
    List Card × SplitMix64 :=
  let (f, rng') := fisherYates cards.length rng
  (applyPerm cards f, rng')

/-- Descending Fisher–Yates shuffle of the live deck cards. -/
def shuffle (d : Deck) (rng : SplitMix64) : Deck × SplitMix64 :=
  let r := shuffleCards d.cards rng
  (⟨r.1⟩, r.2)

/-- Builds a set of the deck's live cards. -/
def toCardSet (d : Deck) : CardSet :=
  CardSet.fromList d.cards

end Deck

/-! ## List and validation lemmas -/

theorem nodup_reverse_iff {α : Type} (l : List α) :
    l.reverse.Nodup ↔ l.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.nodup_iff_pairwise_ne]
  rw [List.pairwise_reverse]
  constructor <;> intro h
  · simpa [ne_comm] using h
  · simpa [ne_comm] using h

theorem not_nodup_append_of_mem_both {α : Type} {l₁ l₂ : List α} {x : α}
    (h₁ : x ∈ l₁) (h₂ : x ∈ l₂) : ¬ (l₁ ++ l₂).Nodup := by
  intro h
  rw [List.nodup_append] at h
  exact h.2.2 x h₁ x h₂ rfl

namespace Deck

theorem fromCardsAux_never_tooMany (rest acc : List Card) (count : Nat)
    (h : fromCardsAux rest acc = .error (.tooManyCards count)) : False := by
  induction rest generalizing acc with
  | nil => simp [fromCardsAux] at h
  | cons c cs ih =>
      by_cases hmem : memCard c acc = true
      · simp [fromCardsAux, hmem] at h
      · simp only [fromCardsAux, hmem, Bool.false_eq_true, ↓reduceIte] at h
        exact ih (c :: acc) h

theorem fromCardsAux_ok_iff (rest acc out : List Card)
    (hacc : acc.Nodup) :
    fromCardsAux rest acc = .ok out ↔
      (acc.reverse ++ rest).Nodup ∧ out = acc.reverse ++ rest := by
  induction rest generalizing acc with
  | nil =>
      simp [fromCardsAux]
      constructor
      · intro h
        subst out
        exact ⟨(nodup_reverse_iff acc).2 hacc, rfl⟩
      · rintro ⟨_, hout⟩
        exact hout.symm
  | cons c cs ih =>
      by_cases hmemBool : memCard c acc = true
      · have hmem : c ∈ acc := (memCard_eq_true_iff c acc).1 hmemBool
        simp [fromCardsAux, hmemBool]
        intro hnd
        have hcacc : c ∈ acc.reverse := List.mem_reverse.mpr hmem
        have hccs : c ∈ c :: cs := by simp
        exact (not_nodup_append_of_mem_both hcacc hccs hnd).elim
      · have hmem : c ∉ acc := fun hmem =>
          hmemBool ((memCard_eq_true_iff c acc).2 hmem)
        simp only [fromCardsAux, hmemBool, Bool.false_eq_true, ↓reduceIte]
        have hacc' : (c :: acc).Nodup := List.nodup_cons.mpr ⟨hmem, hacc⟩
        rw [ih (c :: acc) hacc']
        simp [List.reverse_cons, List.append_assoc]

theorem fromCards_ok_spec (cards : List Card) (d : Deck)
    (h : fromCards cards = .ok d) :
    cards.length ≤ 52 ∧ cards.Nodup ∧ d.cards = cards := by
  unfold fromCards at h
  by_cases hlen : cards.length > 52
  · simp [hlen] at h
  · have hle : cards.length ≤ 52 := by omega
    simp only [hlen, ↓reduceIte] at h
    cases haux : fromCardsAux cards [] with
    | error e =>
        rw [haux] at h
        cases h
    | ok live =>
        rw [haux] at h
        have hspec := (fromCardsAux_ok_iff cards [] live (by simp)).1 haux
        have hlive : live = cards := by simpa using hspec.2
        injection h with hd
        refine ⟨hle, ?_, ?_⟩
        · simpa [hlive] using hspec.1
        · rw [← hd]
          exact hlive

theorem fromCards_ok_of_spec (cards : List Card) (d : Deck)
    (hle : cards.length ≤ 52) (hnd : cards.Nodup) (hdc : d.cards = cards) :
    fromCards cards = .ok d := by
  unfold fromCards
  have hnot : ¬ cards.length > 52 := by omega
  simp only [hnot, ↓reduceIte]
  have hokaux : fromCardsAux cards [] = .ok cards :=
    (fromCardsAux_ok_iff cards [] cards (by simp)).2
      ⟨by simpa using hnd, by simp⟩
  rw [hokaux]
  cases d with
  | mk cs =>
      simp only at hdc
      subst hdc
      rfl

theorem fromCards_eq_ok_iff (cards : List Card) (d : Deck) :
    fromCards cards = .ok d ↔
      cards.length ≤ 52 ∧ cards.Nodup ∧ d.cards = cards := by
  constructor
  · exact fromCards_ok_spec cards d
  · rintro ⟨hle, hnd, hdc⟩
    exact fromCards_ok_of_spec cards d hle hnd hdc

theorem fromCards_tooMany (cards : List Card) (h : cards.length > 52) :
    fromCards cards = .error (.tooManyCards cards.length) := by
  unfold fromCards
  simp [h]

theorem fromCards_duplicate_rejected (cards : List Card)
    (hle : cards.length ≤ 52) (hnd : ¬ cards.Nodup) :
    ∃ c : Card, fromCards cards = .error (.duplicateCard c) := by
  have hnot : ¬ cards.length > 52 := by omega
  have hmain : fromCards cards =
      match fromCardsAux cards [] with
      | .ok live => .ok ⟨live⟩
      | .error e => .error e := by
    unfold fromCards
    simp [hnot]
  cases h : fromCardsAux cards [] with
  | ok live =>
      have hspec := (fromCardsAux_ok_iff cards [] live (by simp)).1 h
      have hnodup : cards.Nodup := by
        have hlive : live = cards := by simpa using hspec.2
        simpa [hlive] using hspec.1
      exact (hnd hnodup).elim
  | error e =>
      cases e with
      | tooManyCards count =>
          exact (fromCardsAux_never_tooMany cards [] count h).elim
      | duplicateCard c =>
          refine ⟨c, ?_⟩
          rw [hmain, h]

theorem fromCards_ok_valid {cards : List Card} {d : Deck}
    (h : fromCards cards = .ok d) : d.valid := by
  have hs := fromCards_ok_spec cards d h
  exact ⟨by rw [hs.2.2]; exact hs.2.1, by rw [hs.2.2]; exact hs.1⟩

theorem fromCards_ok_cards {cards : List Card} {d : Deck}
    (h : fromCards cards = .ok d) : d.cards = cards :=
  (fromCards_ok_spec cards d h).2.2

/-! ## Constructors and validity -/

theorem standardCards_length : standardCards.length = 52 := by
  simp [standardCards]

theorem standardCards_nodup : standardCards.Nodup := by
  unfold standardCards
  rw [List.nodup_iff_pairwise_ne]
  have hfin : (List.finRange 52).Pairwise (· ≠ ·) := by
    simpa [List.nodup_iff_pairwise_ne] using List.nodup_finRange 52
  apply List.Pairwise.map Card.ofFin ?_ hfin
  intro a b hne heq
  apply hne
  have hidx := congrArg Card.idx heq
  change a = b at hidx
  exact hidx

theorem standardCards_map_index :
    standardCards.map Card.index = List.range 52 := by
  decide

theorem standardCards_mem (c : Card) : c ∈ standardCards := by
  unfold standardCards
  rw [List.mem_map]
  refine ⟨c.idx, List.mem_finRange c.idx, ?_⟩
  cases c with
  | mk idx => rfl

theorem standard_valid : standard.valid := by
  refine ⟨standardCards_nodup, ?_⟩
  rw [show standard.cards.length = 52 from standardCards_length]
  decide

theorem standard_len : standard.len = 52 := by
  unfold len standard
  exact standardCards_length

theorem standard_isFull : standard.isFull = true := by
  unfold isFull standard
  rw [standardCards_length]
  decide

theorem standard_contains (c : Card) : standard.contains c = true :=
  (contains_eq_true_iff standard c).2 (standardCards_mem c)

theorem empty_valid : empty.valid := by
  simp [valid, empty]

theorem empty_len : empty.len = 0 := rfl

theorem euchreCards_length : euchreCards.length = 24 := by
  decide

theorem euchreCards_nodup : euchreCards.Nodup := by
  decide

theorem euchre_valid : euchre.valid := by
  refine ⟨euchreCards_nodup, ?_⟩
  rw [show euchre.cards.length = 24 from euchreCards_length]
  decide

theorem euchre_len : euchre.len = 24 := by
  unfold len euchre
  exact euchreCards_length

theorem euchre_cards_indices :
    euchreCards.map Card.index =
      [7, 8, 9, 10, 11, 12,
       20, 21, 22, 23, 24, 25,
       33, 34, 35, 36, 37, 38,
       46, 47, 48, 49, 50, 51] := by
  decide

theorem euchre_ranks_between (c : Card) (hc : c ∈ euchreCards) :
    7 ≤ c.rank.index ∧ c.rank.index ≤ 12 := by
  have hall : ((List.finRange 52).all (fun i =>
      decide (memCard (Card.ofFin i) euchreCards →
        (7 ≤ (Card.ofFin i).rank.index ∧ (Card.ofFin i).rank.index ≤ 12)))) = true := by
    decide
  have hdec : decide (memCard c euchreCards →
      (7 ≤ c.rank.index ∧ c.rank.index ≤ 12)) = true :=
    Card.forall_card_of_all (P := fun c => decide (memCard c euchreCards →
      (7 ≤ c.rank.index ∧ c.rank.index ≤ 12))) hall c
  exact of_decide_eq_true hdec ((memCard_eq_true_iff c euchreCards).2 hc)

theorem euchre_mem_of_rank_range (c : Card)
    (h : 7 ≤ c.rank.index ∧ c.rank.index ≤ 12) : c ∈ euchreCards := by
  have hall : ((List.finRange 52).all (fun i =>
      decide ((7 ≤ (Card.ofFin i).rank.index ∧ (Card.ofFin i).rank.index ≤ 12) →
        memCard (Card.ofFin i) euchreCards))) = true := by
    decide
  have hdec : decide ((7 ≤ c.rank.index ∧ c.rank.index ≤ 12) →
      memCard c euchreCards) = true :=
    Card.forall_card_of_all (P := fun c => decide ((7 ≤ c.rank.index ∧
      c.rank.index ≤ 12) → memCard c euchreCards)) hall c
  exact (memCard_eq_true_iff c euchreCards).1 (of_decide_eq_true hdec h)

theorem euchre_exact_ranks_nine_to_ace (c : Card) :
    c ∈ euchreCards ↔
      c.rank = .nine ∨ c.rank = .ten ∨ c.rank = .jack ∨
        c.rank = .queen ∨ c.rank = .king ∨ c.rank = .ace := by
  constructor
  · intro hc
    exact (Rank.rank_ge_nine_iff c.rank).1 (euchre_ranks_between c hc).1
  · intro hr
    have hge : 7 ≤ c.rank.index := (Rank.rank_ge_nine_iff c.rank).2 hr
    have hlt := Rank.index_lt c.rank
    exact euchre_mem_of_rank_range c ⟨hge, by omega⟩

theorem euchre_no_rank_below_nine (c : Card) (hc : c ∈ euchreCards) :
    c.rank.index < 7 → False := by
  intro hlt
  have := (euchre_ranks_between c hc).1
  omega

theorem popLast?_spec (l : List Card) :
    (popLast? l = none ↔ l = []) ∧
      (∀ rest last, popLast? l = some (rest, last) ↔ l = rest ++ [last]) := by
  induction l with
  | nil =>
      simp [popLast?]
  | cons x xs ih =>
      cases xs with
      | nil =>
          constructor
          · simp [popLast?]
          · intro rest last
            cases rest with
            | nil => simp [popLast?]
            | cons r rs => simp [popLast?]
      | cons y ys =>
          cases hpop : popLast? (y :: ys) with
          | none =>
              have := ih.1.mp hpop
              simp at this
          | some p =>
              rcases p with ⟨rest0, last0⟩
              have hrec : popLast? (y :: ys) = some (rest0, last0) := hpop
              constructor
              · constructor
                · intro h
                  simp [popLast?, hrec] at h
                · intro h; simp at h
              · intro rest last
                simp only [popLast?, hrec]
                constructor
                · intro h
                  injection h with hp
                  injection hp with hrest hlast
                  subst hrest
                  subst hlast
                  have hy : y :: ys = rest0 ++ [last0] := (ih.2 rest0 last0).mp hrec
                  simp [hy]
                · intro h
                  cases rest with
                  | nil => simp at h
                  | cons x' rest' =>
                      simp only [List.cons_append] at h
                      injection h with hx htail
                      subst hx
                      have hpop' : popLast? (y :: ys) = some (rest', last) :=
                        (ih.2 rest' last).mpr htail
                      have hpair : some (rest0, last0) = some (rest', last) := by
                        rw [← hrec, hpop']
                      injection hpair with hpairs
                      injection hpairs with hrest hlast
                      subst hrest
                      subst hlast
                      rfl

theorem popLast?_none_iff (l : List Card) :
    popLast? l = none ↔ l = [] :=
  (popLast?_spec l).1

theorem popLast?_some_iff (l rest : List Card) (last : Card) :
    popLast? l = some (rest, last) ↔ l = rest ++ [last] :=
  (popLast?_spec l).2 rest last

theorem draw_none_iff (d : Deck) :
    d.draw.1 = none ↔ d.cards = [] := by
  unfold draw
  cases h : popLast? d.cards with
  | none =>
      simp [h]
      exact (popLast?_none_iff d.cards).1 h
  | some p =>
      rcases p with ⟨rest, last⟩
      have hcs := (popLast?_some_iff d.cards rest last).1 h
      simp [h, hcs]

theorem draw_some_spec (d : Deck) (rest : List Card) (last : Card) :
    d.draw = (some last, ⟨rest⟩) ↔ d.cards = rest ++ [last] := by
  unfold draw
  cases h : popLast? d.cards with
  | none =>
      have hnil := (popLast?_none_iff d.cards).1 h
      simp [h, hnil]
  | some p =>
      rcases p with ⟨r, l⟩
      have hcs : d.cards = r ++ [l] := (popLast?_some_iff d.cards r l).1 h
      simp only [h]
      constructor
      · intro hd
        injection hd with h1 h2
        injection h1 with hlast
        injection h2 with hrest
        subst hlast
        subst hrest
        exact hcs
      · intro hcs'
        have hp2 : popLast? d.cards = some (rest, last) :=
          (popLast?_some_iff d.cards rest last).2 hcs'
        rw [h] at hp2
        injection hp2 with hpairs
        injection hpairs with hr hl
        subst hr
        subst hl
        rfl

theorem draw_none_cards (d : Deck) (h : d.draw.1 = none) : d.draw.2 = d := by
  unfold draw at h ⊢
  cases hp : popLast? d.cards with
  | none => simp [hp]
  | some p => simp [hp] at h

theorem draw_some_cards (d : Deck) (c : Card) (h : d.draw.1 = some c) :
    ∃ rest, d.cards = rest ++ [c] ∧ d.draw.2.cards = rest := by
  unfold draw at h ⊢
  cases hp : popLast? d.cards with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨rest, last⟩
      simp only [hp] at h
      injection h with hc
      subst hc
      exact ⟨rest, (popLast?_some_iff d.cards rest last).1 hp, rfl⟩

theorem draw_len (d : Deck) : d.draw.2.len = d.len - 1 := by
  unfold draw len
  cases hp : popLast? d.cards with
  | none =>
      have hnil := (popLast?_none_iff d.cards).1 hp
      simp [hp, hnil]
  | some p =>
      rcases p with ⟨rest, last⟩
      have hcs := (popLast?_some_iff d.cards rest last).1 hp
      simp [hp, hcs]

theorem nodup_of_append_singleton {l rest : List Card} {last : Card}
    (h : l = rest ++ [last]) (hnd : l.Nodup) : rest.Nodup := by
  subst h
  rw [List.nodup_append] at hnd
  exact hnd.1

theorem draw_valid {d : Deck} (h : d.valid) : d.draw.2.valid := by
  rcases h with ⟨hnd, hlen⟩
  unfold draw
  cases hp : popLast? d.cards with
  | none =>
      have hnil := (popLast?_none_iff d.cards).1 hp
      simp [hp, valid, hnil]
  | some p =>
      rcases p with ⟨rest, last⟩
      have hcs := (popLast?_some_iff d.cards rest last).1 hp
      simp [hp, valid]
      constructor
      · exact nodup_of_append_singleton hcs hnd
      · have hl : d.cards.length = rest.length + 1 := by simp [hcs]
        omega

/-! ## Ordered removal proofs -/

theorem removeFirstCard_flag (c : Card) (l : List Card) :
    (removeFirstCard c l).2 = true ↔ c ∈ l := by
  induction l with
  | nil => simp [removeFirstCard]
  | cons x xs ih =>
      by_cases hx : x = c
      · subst hx
        simp [removeFirstCard]
      · have hcx : c ≠ x := fun h => hx h.symm
        simp [removeFirstCard, hx, ih, hcx]

theorem removeFirstCard_false_cards (c : Card) (l : List Card)
    (h : (removeFirstCard c l).2 = false) :
    (removeFirstCard c l).1 = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : x = c
      · subst hx
        unfold removeFirstCard at h
        simp at h
      · have hpair : removeFirstCard c (x :: xs) =
            (x :: (removeFirstCard c xs).1, (removeFirstCard c xs).2) := by
          show (if x = c then (xs, true) else
            let r := removeFirstCard c xs; (x :: r.1, r.2)) = _
          rw [if_neg hx]
        rw [hpair] at h ⊢
        simp only [Prod.snd, Prod.fst] at h ⊢
        rw [ih h]

theorem removeFirstCard_spec_true (c : Card) (l : List Card)
    (hflag : (removeFirstCard c l).2 = true) :
    ∃ p q : List Card,
      l = p ++ c :: q ∧
        (removeFirstCard c l).1 = p ++ q ∧
        c ∉ p := by
  induction l with
  | nil => simp [removeFirstCard] at hflag
  | cons x xs ih =>
      by_cases hx : x = c
      · subst hx
        refine ⟨[], xs, ?_, ?_, ?_⟩ <;> simp [removeFirstCard]
      · have htail : (removeFirstCard c xs).2 = true := by
          simp [removeFirstCard, hx] at hflag
          exact hflag
        rcases ih htail with ⟨p, q, hpq, hres, hnmem⟩
        refine ⟨x :: p, q, ?_, ?_, ?_⟩
        · simp [hpq]
        · simp [removeFirstCard, hx, hres]
        · intro hmem
          simp only [List.mem_cons] at hmem
          cases hmem with
          | inl hxc => exact hx hxc.symm
          | inr hpc => exact hnmem hpc

theorem removeFirstCard_mem_result {c y : Card} {l : List Card}
    (h : y ∈ (removeFirstCard c l).1) : y ∈ l := by
  induction l with
  | nil => simp [removeFirstCard] at h
  | cons x xs ih =>
      by_cases hx : x = c
      · subst hx
        simp [removeFirstCard] at h
        simp [h]
      · simp only [removeFirstCard, hx, if_false] at h
        cases h with
        | head => simp
        | tail _ hmem =>
            simp only [List.mem_cons]
            exact Or.inr (ih hmem)

theorem removeFirstCard_nodup (c : Card) (l : List Card) (hnd : l.Nodup) :
    (removeFirstCard c l).1.Nodup := by
  induction l with
  | nil => simp [removeFirstCard]
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hxnot, hndxs⟩
      by_cases hx : x = c
      · subst hx
        simp [removeFirstCard]
        exact hndxs
      · simp only [removeFirstCard, hx, if_false]
        rw [List.nodup_cons]
        refine ⟨?_, ih hndxs⟩
        intro hmem
        exact hxnot (removeFirstCard_mem_result hmem)

theorem removeFirstCard_length_add (c : Card) (l : List Card) :
    (removeFirstCard c l).1.length +
        (if (removeFirstCard c l).2 then 1 else 0) = l.length := by
  induction l with
  | nil => simp [removeFirstCard]
  | cons x xs ih =>
      by_cases hx : x = c
      · subst hx
        simp [removeFirstCard]
      · have hpair : removeFirstCard c (x :: xs) =
            (x :: (removeFirstCard c xs).1, (removeFirstCard c xs).2) := by
          show (if x = c then (xs, true) else
            let r := removeFirstCard c xs; (x :: r.1, r.2)) = _
          rw [if_neg hx]
        rw [hpair]
        simp only [Prod.fst, Prod.snd, List.length_cons]
        omega

theorem removeFirstCard_length (c : Card) (l : List Card) :
    (removeFirstCard c l).1.length =
      l.length - (if (removeFirstCard c l).2 then 1 else 0) := by
  have h := removeFirstCard_length_add c l
  omega

theorem remove_flag_iff (d : Deck) (c : Card) :
    (d.remove c).1 = true ↔ c ∈ d.cards := by
  unfold remove
  exact removeFirstCard_flag c d.cards

theorem remove_false_cards (d : Deck) (c : Card)
    (h : (d.remove c).1 = false) : (d.remove c).2 = d := by
  unfold remove at h ⊢
  have := removeFirstCard_false_cards c d.cards h
  cases d with
  | mk cs =>
      simp only at this
      exact congrArg Deck.mk this

theorem remove_spec_true (d : Deck) (c : Card)
    (h : (d.remove c).1 = true) :
    ∃ p q : List Card,
      d.cards = p ++ c :: q ∧
        (d.remove c).2.cards = p ++ q ∧
        c ∉ p := by
  unfold remove at h ⊢
  exact removeFirstCard_spec_true c d.cards h

theorem remove_nodup {d : Deck} {c : Card} (hnd : d.cards.Nodup) :
    (d.remove c).2.cards.Nodup := by
  unfold remove
  dsimp
  exact removeFirstCard_nodup c d.cards hnd

theorem remove_valid {d : Deck} (hd : d.valid) (c : Card) :
    (d.remove c).2.valid := by
  rcases hd with ⟨hnd, hlen⟩
  refine ⟨remove_nodup hnd, ?_⟩
  unfold remove
  dsimp
  have hlen' := removeFirstCard_length_add c d.cards
  omega

/-! ## Shuffle proofs -/

theorem shuffleCards_perm (cards : List Card) (rng : SplitMix64) :
    (shuffleCards cards rng).1.Perm cards := by
  unfold shuffleCards
  dsimp
  exact applyPerm_perm cards (fisherYates_isPerm cards.length rng)

theorem shuffleCards_length (cards : List Card) (rng : SplitMix64) :
    (shuffleCards cards rng).1.length = cards.length :=
  (shuffleCards_perm cards rng).length_eq

theorem shuffleCards_nodup {cards : List Card} (hnd : cards.Nodup)
    (rng : SplitMix64) : (shuffleCards cards rng).1.Nodup :=
  (shuffleCards_perm cards rng).symm.nodup hnd

theorem shuffleCards_valid {cards : List Card} (hnd : cards.Nodup)
    (hlen : cards.length ≤ 52) (rng : SplitMix64) :
    (Deck.mk (shuffleCards cards rng).1).valid := by
  refine ⟨shuffleCards_nodup hnd rng, ?_⟩
  dsimp
  rw [shuffleCards_length]
  exact hlen

theorem shuffle_valid {d : Deck} (hd : d.valid) (rng : SplitMix64) :
    (d.shuffle rng).1.valid := by
  unfold shuffle
  dsimp
  exact shuffleCards_valid hd.1 hd.2 rng

theorem shuffle_len (d : Deck) (rng : SplitMix64) :
    (d.shuffle rng).1.len = d.len := by
  unfold shuffle len
  dsimp
  exact shuffleCards_length d.cards rng

theorem shuffle_empty (rng : SplitMix64) :
    (Deck.empty.shuffle rng).1 = Deck.empty ∧
      (Deck.empty.shuffle rng).2 = rng := by
  simp [shuffle, shuffleCards, fisherYates, shuffleLoop, applyPerm, empty]

theorem shuffle_singleton (c : Card) (rng : SplitMix64) :
    (Deck.mk [c]).shuffle rng = (Deck.mk [c], rng) := by
  have hfy : fisherYates 1 rng = (fun i => i, rng) := by
    simp [fisherYates, shuffleLoop]
  unfold shuffle shuffleCards
  change (Deck.mk (applyPerm [c] (fisherYates 1 rng).1),
      (fisherYates 1 rng).2) = (Deck.mk [c], rng)
  rw [hfy]
  exact congrArg (fun l => (Deck.mk l, rng)) (applyPerm_id [c])

end Deck

end LdltCards
