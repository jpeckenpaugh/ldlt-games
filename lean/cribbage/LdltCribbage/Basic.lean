import Std
import Init.Omega

/-!
# Basic types, rules, and scoring for the `ldlt-cribbage` model

This module mirrors the public value types in
`crates/ldlt-cribbage/src/rules.rs`, `state.rs`, and `scoring.rs`, together
with the five-card hand/crib scoring functions.
-/

namespace LdltCribbage

/-- A card is its canonical index `suit * 13 + rank`, with suits in the order
clubs, diamonds, hearts, spades and ranks in canonical two-through-ace order. -/
abbrev Card := Fin 52

def cardIdx (c : Card) : Nat := c.val

/-- Canonical rank index: two = 0, ..., ace = 12. -/
def cardRankCanonical (c : Card) : Nat := c.val % 13

/-- Suit index: clubs = 0, diamonds = 1, hearts = 2, spades = 3. -/
def cardSuit (c : Card) : Nat := c.val / 13

def defaultCard : Card := ⟨0, by decide⟩

/-- Construct a card from suit and canonical rank indices (modulo bounds). -/
def cardOf (suit rank : Nat) : Card :=
  ⟨(suit % 4) * 13 + (rank % 13), by
    have h1 : suit % 4 < 4 := Nat.mod_lt _ (by decide)
    have h2 : rank % 13 < 13 := Nat.mod_lt _ (by decide)
    omega⟩

/-- Cribbage counting value: ace 1, numbered cards face value, ten/J/Q/K 10. -/
def cardValue (c : Card) : Nat :=
  let r := cardRankCanonical c
  if r = 12 then 1 else if r >= 8 then 10 else r + 2

/-- Cribbage run-order index: ace 0, two 1, ..., king 12. -/
def runRankIndex (c : Card) : Nat :=
  let r := cardRankCanonical c
  if r = 12 then 0 else r + 1

def isJack (c : Card) : Bool := (cardRankCanonical c == 9)

def isHeels (c : Card) : Bool := isJack c

theorem cardValue_ace (s : Nat) : cardValue (cardOf s 12) = 1 := by
  unfold cardValue cardRankCanonical cardOf
  simp

theorem cardValue_low (s r : Nat) (hr : r < 8) :
    cardValue (cardOf s r) = r + 2 := by
  unfold cardValue cardRankCanonical cardOf
  have hmod : r % 13 = r := Nat.mod_eq_of_lt (by omega)
  have hne : r ≠ 12 := by omega
  simp [hmod, hne]
  have hlt : ¬ r ≥ 8 := by omega
  simp [hlt]

theorem isHeels_iff (c : Card) : isHeels c = true ↔ cardRankCanonical c = 9 := by
  simp [isHeels, isJack]

/-- Number of cards dealt to each player. -/
def handSize : Nat := 6
def keptHandSize : Nat := 4
def cribSize : Nat := 4
def maxHandSize : Nat := 6
def maxPegPlays : Nat := 12
def maxLegalMoves : Nat := 15
def defaultWinningScore : Nat := 121
def deckLen : Nat := 52
def starterIndex : Nat := 12

inductive Seat where
  | zero
  | one
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Seat

def index : Seat → Nat
  | .zero => 0
  | .one => 1

def other : Seat → Seat
  | .zero => .one
  | .one => .zero

def fromIndex? : Nat → Option Seat
  | 0 => some .zero
  | 1 => some .one
  | _ => none

def asString : Seat → String
  | .zero => "seat0"
  | .one => "seat1"

theorem other_zero : other .zero = .one := rfl
theorem other_one : other .one = .zero := rfl
theorem other_other (s : Seat) : other (other s) = s := by cases s <;> rfl
theorem other_ne (s : Seat) : other s ≠ s := by cases s <;> decide
theorem index_lt (s : Seat) : index s < 2 := by cases s <;> decide

end Seat

inductive Phase where
  | discard
  | pegging
  | show
  | handComplete
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Phase

def asString : Phase → String
  | .discard => "discard"
  | .pegging => "pegging"
  | .show => "show"
  | .handComplete => "hand_complete"

def tag : Phase → Nat
  | .discard => 0
  | .pegging => 1
  | .show => 2
  | .handComplete => 3

end Phase

inductive ShowStage where
  | nonDealerHand
  | dealerHand
  | crib
  deriving DecidableEq, BEq, Repr, Inhabited

namespace ShowStage

def asString : ShowStage → String
  | .nonDealerHand => "non_dealer_hand"
  | .dealerHand => "dealer_hand"
  | .crib => "crib"

def tag : ShowStage → Nat
  | .nonDealerHand => 1
  | .dealerHand => 2
  | .crib => 3

end ShowStage

inductive Action where
  | discard (first second : Card)
  | playCard (card : Card)
  | go
  | countNext
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Action

def asString : Action → String
  | .discard a b => s!"discard({a.val},{b.val})"
  | .playCard c => s!"play_card({c.val})"
  | .go => "go"
  | .countNext => "count_next"

end Action

inductive IllegalMove where
  | matchOver
  | handComplete
  | handInProgress (phase : Phase)
  | noCurrentPlayer (phase : Phase)
  | notYourTurn (expected actual : Seat)
  | actionNotAllowed (phase : Phase) (action : Action)
  | cardNotInHand (seat : Seat) (card : Card)
  | cannotDiscardSameCard (seat : Seat) (card : Card)
  | exceedsThirtyOne (card : Card) (count : Nat)
  | mustPlay (seat : Seat)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace IllegalMove

def asString : IllegalMove → String
  | .matchOver => "match_over"
  | .handComplete => "hand_complete"
  | .handInProgress p => s!"hand_in_progress:{p.asString}"
  | .noCurrentPlayer p => s!"no_current_player:{p.asString}"
  | .notYourTurn e a => s!"not_your_turn:{e.index}:{a.index}"
  | .actionNotAllowed p a => s!"action_not_allowed:{p.asString}:{a.asString}"
  | .cardNotInHand s c => s!"card_not_in_hand:{s.index}:{c.val}"
  | .cannotDiscardSameCard s c => s!"cannot_discard_same_card:{s.index}:{c.val}"
  | .exceedsThirtyOne c n => s!"exceeds_thirty_one:{c.val}:{n}"
  | .mustPlay s => s!"must_play:{s.index}"

end IllegalMove

inductive DealError where
  | wrongDeckSize (count : Nat)
  | duplicateCard (card : Card)
  | matchOver
  | handInProgress (phase : Phase)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DealError

def asString : DealError → String
  | .wrongDeckSize n => s!"wrong_deck_size:{n}"
  | .duplicateCard c => s!"duplicate_card:{c.val}"
  | .matchOver => "match_over"
  | .handInProgress p => s!"hand_in_progress:{p.asString}"

end DealError

/-- Configuration for a match. `winningScore` is normalized to at least 1 when
a game is constructed. -/
structure Config where
  seed : UInt64
  winningScore : Nat
  firstDealer : Seat
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Config

def new (seed : UInt64) : Config :=
  { seed := seed, winningScore := defaultWinningScore, firstDealer := .zero }

def withWinningScore (c : Config) (n : Nat) : Config := { c with winningScore := n }

def withFirstDealer (c : Config) (s : Seat) : Config := { c with firstDealer := s }

end Config

/-- Point breakdown of a scored hand or crib. -/
structure HandScore where
  fifteens : Nat
  pairs : Nat
  runs : Nat
  flush : Nat
  nobs : Nat
  total : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

namespace HandScore

def zero : HandScore :=
  { fifteens := 0, pairs := 0, runs := 0, flush := 0, nobs := 0, total := 0 }

/-- Rust `u8::saturating_add` on a `Nat`. -/
def satU8 (n : Nat) : Nat := min n 255

/-- Build a score from components, saturating the total at 255 as Rust does. -/
def fromComponents (fifteens pairs runs flush nobs : Nat) : HandScore :=
  { fifteens := fifteens
    pairs := pairs
    runs := runs
    flush := flush
    nobs := nobs
    total := satU8 (fifteens + pairs + runs + flush + nobs) }

def isZero (s : HandScore) : Bool := s.total == 0

theorem fromComponents_total (a b c d e : Nat) :
    (HandScore.fromComponents a b c d e).total =
      min (a + b + c + d + e) 255 := rfl

end HandScore

/-- One card played during pegging with its final score record. -/
structure PegPlay where
  player : Seat
  card : Card
  count : Nat
  fifteen : Bool
  thirtyOne : Bool
  pairs : Nat
  runs : Nat
  lastCard : Nat
  points : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def emptyPegPlay : PegPlay :=
  { player := .zero
    card := defaultCard
    count := 0
    fifteen := false
    thirtyOne := false
    pairs := 0
    runs := 0
    lastCard := 0
    points := 0 }

/-- Complete result of a completed hand. -/
structure HandResult where
  dealer : Seat
  starter : Card
  heels : Nat
  peggingPoints : Nat × Nat
  peggingFifteens : Nat × Nat
  peggingThirtyOnes : Nat × Nat
  peggingPairs : Nat × Nat
  peggingRuns : Nat × Nat
  peggingLastCard : Nat × Nat
  handScores : HandScore × HandScore
  cribScore : HandScore
  cribOwner : Seat
  pointsThisHand : Nat × Nat
  finalScores : Nat × Nat
  winner : Option Seat
  gameOver : Bool
  stagesCounted : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Successful action outcome as reported by `Event`. -/
structure Event where
  actor : Seat
  action : Action
  phaseBefore : Phase
  phaseAfter : Phase
  points : Nat × Nat
  revealedStarter : Option Card
  countedStage : Option ShowStage
  handResult : Option HandResult
  matchOver : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

def pairGet {α : Type} (p : α × α) : Seat → α
  | .zero => p.1
  | .one => p.2

def pairSet {α : Type} (p : α × α) (s : Seat) (v : α) : α × α :=
  match s with
  | .zero => (v, p.2)
  | .one => (p.1, v)

theorem pairGet_pairSet_same {α : Type} (p : α × α) (s : Seat) (v : α) :
    pairGet (pairSet p s v) s = v := by cases s <;> rfl

theorem pairSet_twice_same {α : Type} (p : α × α) (s : Seat) (v w : α) :
    pairSet (pairSet p s v) s w = pairSet p s w := by
  cases s <;> rfl

/-- Try to add `n` to a `u16`-like score, saturating at 65535. -/
def satU16 (n : Nat) : Nat := min n 65535

/-- Rust `u32::saturating_add` on `1`. -/
def satIncrU32 (n : Nat) : Nat := if n < 4294967295 then n + 1 else n

/-- Fixed-capacity `Hand` from Rust is represented as a sorted, duplicate-free
list of cards. `insertSorted` mirrors `Hand::insert_sorted` on distinct live
cards; the capacity guard is irrelevant for valid deals (each player receives
exactly six cards). -/
def insertSorted (card : Card) : List Card → List Card
  | [] => [card]
  | existing :: rest =>
      if existing = card then existing :: rest
      else if card.val < existing.val then card :: existing :: rest
      else existing :: insertSorted card rest

def listRemove (card : Card) : List Card → List Card
  | [] => []
  | x :: xs => if x = card then xs else x :: listRemove card xs

def listContains (card : Card) (hand : List Card) : Bool := hand.contains card

def handLen (hand : List Card) : Nat := hand.length

def handContains (card : Card) (hand : List Card) : Bool := decide (card ∈ hand)

/-- Sorted four held cards plus starter. -/
def fiveCards (held : List Card) (starter : Card) : List Card :=
  match held with
  | c0 :: c1 :: c2 :: c3 :: _ => [c0, c1, c2, c3, starter]
  | _ => -- unreachable for reachable show states; mirrors the Rust zero-fill
         -- initialisation of `[starter; 5]` with missing held slots.
    let padded := (held ++ [starter, starter, starter, starter, starter]).take 4
    padded ++ [starter]

end LdltCribbage
