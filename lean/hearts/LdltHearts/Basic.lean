import Std
import Init.Omega

/-!
# Basic types for the `ldlt-hearts` model

This module mirrors the public value types of `crates/ldlt-hearts/src/rules.rs`
and `crates/ldlt-hearts/src/state.rs`.  Cards are represented by `Fin 52` in
canonical order (clubs, diamonds, hearts, spades; two through ace).
-/

namespace LdltHearts

abbrev Card := Fin 52

def DECK_LEN : Nat := 52
def HAND_SIZE : Nat := 13
def MAX_HAND_SIZE : Nat := 13
def TRICKS_PER_HAND : Nat := 13
def MAX_TRICKS : Nat := 13
def PASS_CARD_COUNT : Nat := 3
def DEFAULT_WINNING_SCORE : Nat := 100
def MAX_LEGAL_MOVES : Nat := 286
def TOTAL_HAND_POINTS : Nat := 26

/-- The queen of spades: spades are index 3, queen is rank index 10. -/
def QUEEN_OF_SPADES : Card := ⟨49, by decide⟩

inductive Suit where
  | clubs
  | diamonds
  | hearts
  | spades
  deriving DecidableEq, BEq, Repr, Inhabited

instance : LawfulBEq Suit where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace Suit

def index : Suit → Nat
  | .clubs => 0
  | .diamonds => 1
  | .hearts => 2
  | .spades => 3

def fromIndex : Nat → Option Suit
  | 0 => some .clubs
  | 1 => some .diamonds
  | 2 => some .hearts
  | 3 => some .spades
  | _ => none

def color : Suit → Bool
  | .clubs => false
  | .diamonds => true
  | .hearts => true
  | .spades => false

end Suit

def cardSuit (c : Card) : Suit :=
  match c.val / 13 with
  | 0 => .clubs
  | 1 => .diamonds
  | 2 => .hearts
  | _ => .spades

def cardRank (c : Card) : Nat := c.val % 13

def suitIndex (c : Card) : Nat := (cardSuit c).index

def rankChar (r : Nat) : Char :=
  match r with
  | 0 => '2'
  | 1 => '3'
  | 2 => '4'
  | 3 => '5'
  | 4 => '6'
  | 5 => '7'
  | 6 => '8'
  | 7 => '9'
  | 8 => 'T'
  | 9 => 'J'
  | 10 => 'Q'
  | 11 => 'K'
  | _ => 'A'

def suitChar : Suit → Char
  | .clubs => 'C'
  | .diamonds => 'D'
  | .hearts => 'H'
  | .spades => 'S'

def cardName (c : Card) : String :=
  String.ofList [rankChar (cardRank c), suitChar (cardSuit c)]

def isHeart (c : Card) : Bool := cardSuit c == .hearts

def isQueenOfSpades (c : Card) : Bool := c == QUEEN_OF_SPADES

def isPointCard (c : Card) : Bool := isHeart c || isQueenOfSpades c

def pointsForCard (c : Card) : Nat :=
  if isQueenOfSpades c then 13 else if isHeart c then 1 else 0

inductive Seat where
  | zero
  | one
  | two
  | three
  deriving DecidableEq, BEq, Repr, Inhabited

instance : LawfulBEq Seat where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace Seat

def all : List Seat := [.zero, .one, .two, .three]

def index : Seat → Nat
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3

def fromIndex : Nat → Option Seat
  | 0 => some .zero
  | 1 => some .one
  | 2 => some .two
  | 3 => some .three
  | _ => none

def next : Seat → Seat
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .zero

def previous : Seat → Seat
  | .zero => .three
  | .one => .zero
  | .two => .one
  | .three => .two

def across (s : Seat) : Seat := s.next.next

def name : Seat → String
  | .zero => "Zero"
  | .one => "One"
  | .two => "Two"
  | .three => "Three"

end Seat

inductive PassDirection where
  | left
  | right
  | across
  | hold
  deriving DecidableEq, BEq, Repr, Inhabited

instance : LawfulBEq PassDirection where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace PassDirection

def all : List PassDirection := [.left, .right, .across, .hold]

def next : PassDirection → PassDirection
  | .left => .right
  | .right => .across
  | .across => .hold
  | .hold => .left

def asString : PassDirection → String
  | .left => "left"
  | .right => "right"
  | .across => "across"
  | .hold => "hold"

def recipient : PassDirection → Seat → Option Seat
  | .left, s => some s.next
  | .right, s => some s.previous
  | .across, s => some s.across
  | .hold, _ => none

def isHold (d : PassDirection) : Bool := d == .hold

end PassDirection

inductive Phase where
  | passing
  | playing
  | handComplete
  deriving DecidableEq, BEq, Repr, Inhabited

instance : LawfulBEq Phase where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace Phase

def asString : Phase → String
  | .passing => "passing"
  | .playing => "playing"
  | .handComplete => "hand_complete"

def tag : Phase → Nat
  | .passing => 0
  | .playing => 1
  | .handComplete => 2

end Phase

inductive Action where
  | pass (a b c : Card)
  | playCard (card : Card)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Action

def asString : Action → String
  | .pass a b c => s!"pass {cardName a},{cardName b},{cardName c}"
  | .playCard c => s!"play {cardName c}"

end Action

inductive IllegalMove where
  | matchOver
  | handComplete
  | handInProgress
  | noCurrentPlayer (phase : Phase)
  | notYourTurn (expected actual : Seat)
  | actionNotAllowed (phase : Phase) (action : Action)
  | cardNotInHand (seat : Seat) (card : Card)
  | duplicatePassCard (seat : Seat) (card : Card)
  | heartsNotBroken (seat : Seat) (card : Card)
  | firstTrickPointCard (seat : Seat) (card : Card)
  | mustFollowSuit (seat : Seat) (card : Card) (ledSuit : Suit)
  deriving DecidableEq, BEq, Repr

namespace IllegalMove

def asString : IllegalMove → String
  | .matchOver => "match_over"
  | .handComplete => "hand_complete"
  | .handInProgress => "hand_in_progress"
  | .noCurrentPlayer p => s!"no_current_player:{Phase.asString p}"
  | .notYourTurn e a => s!"not_your_turn:{Seat.name e}:{Seat.name a}"
  | .actionNotAllowed p a => s!"action_not_allowed:{Phase.asString p}:{Action.asString a}"
  | .cardNotInHand s c => s!"card_not_in_hand:{Seat.name s}:{cardName c}"
  | .duplicatePassCard s c => s!"duplicate_pass_card:{Seat.name s}:{cardName c}"
  | .heartsNotBroken s c => s!"hearts_not_broken:{Seat.name s}:{cardName c}"
  | .firstTrickPointCard s c => s!"first_trick_point_card:{Seat.name s}:{cardName c}"
  | .mustFollowSuit s c suit =>
      s!"must_follow_suit:{Seat.name s}:{cardName c}:{suit.index}"

end IllegalMove

inductive DealError where
  | wrongCardCount (count : Nat)
  | duplicateCard (card : Card)
  | matchOver
  | handInProgress
  deriving DecidableEq, BEq, Repr

namespace DealError

def asString : DealError → String
  | .wrongCardCount n => s!"wrong_card_count:{n}"
  | .duplicateCard c => s!"duplicate_card:{cardName c}"
  | .matchOver => "match_over"
  | .handInProgress => "hand_in_progress"

end DealError

inductive MoonRule where
  | addToOpponents
  | addToShooter
  deriving DecidableEq, BEq, Repr, Inhabited

instance : LawfulBEq MoonRule where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace MoonRule

def asString : MoonRule → String
  | .addToOpponents => "add_to_opponents"
  | .addToShooter => "add_to_shooter"

end MoonRule

structure Config where
  seed : Nat := 0
  dealer : Seat := .zero
  winningScore : Nat := DEFAULT_WINNING_SCORE
  passingEnabled : Bool := true
  firstPassDirection : PassDirection := .left
  maxHands : Nat := 0
  moonRule : MoonRule := .addToOpponents
  deriving DecidableEq, BEq, Repr, Inhabited

def Config.new (seed : Nat) : Config :=
  { seed := seed }

def Config.withDealer (c : Config) (dealer : Seat) : Config :=
  { c with dealer := dealer }

def Config.withWinningScore (c : Config) (winningScore : Nat) : Config :=
  { c with winningScore := winningScore }

def Config.withPassingEnabled (c : Config) (passingEnabled : Bool) : Config :=
  { c with passingEnabled := passingEnabled }

def Config.withFirstPassDirection (c : Config) (d : PassDirection) : Config :=
  { c with firstPassDirection := d }

def Config.withMaxHands (c : Config) (maxHands : Nat) : Config :=
  { c with maxHands := maxHands }

def Config.withMoonRule (c : Config) (moonRule : MoonRule) : Config :=
  { c with moonRule := moonRule }

/-- Sorted insertion used by `Hand::insert_sorted` (duplicates handled by caller). -/
def insertSortedList (c : Card) : List Card → List Card
  | [] => [c]
  | x :: xs =>
      if c = x then x :: xs
      else if c < x then c :: x :: xs
      else x :: insertSortedList c xs

/-- Insertion sort used for three-card pass selections. -/
def insertAnySorted (c : Card) : List Card → List Card
  | [] => [c]
  | x :: xs =>
      if c ≤ x then c :: x :: xs
      else x :: insertAnySorted c xs

def sortCards3 (a b c : Card) : List Card :=
  insertAnySorted c (insertAnySorted b (insertAnySorted a []))

def validatePassCards (cards : List Card) : Option IllegalMove :=
  match cards with
  | [a, b, c] =>
      if a = b || a = c then some (.duplicatePassCard .zero a)
      else if b = c then some (.duplicatePassCard .zero b)
      else none
  | _ => none

def removeCardList (c : Card) : List Card → List Card
  | [] => []
  | x :: xs => if x = c then xs else x :: removeCardList c xs

structure Hand where
  cards : List Card
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Hand

def empty : Hand := { cards := [] }

def len (h : Hand) : Nat := h.cards.length

def contains (h : Hand) (c : Card) : Bool := h.cards.contains c

def insertSorted (h : Hand) (c : Card) : Hand :=
  if h.contains c || h.len >= MAX_HAND_SIZE then h
  else { cards := insertSortedList c h.cards }

def remove (h : Hand) (c : Card) : Hand :=
  { cards := h.cards.erase c }

def removeCards (h : Hand) (cards : List Card) : Hand :=
  cards.foldl (fun acc c => acc.remove c) h

end Hand

/-- A list is strictly sorted in canonical card order. -/
def SortedCards : List Card → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.val < y.val) ∧ SortedCards xs

theorem SortedCards.tail {x : Card} {xs : List Card} (h : SortedCards (x :: xs)) :
    SortedCards xs := h.2

end LdltHearts
