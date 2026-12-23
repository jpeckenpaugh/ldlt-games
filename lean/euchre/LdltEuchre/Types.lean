import Std
import Init.Omega

/-!
# Core Euchre types

Typed mirror of the public value types in `crates/ldlt-euchre/src/{rules,state,view}.rs`
and the card/suit/rank encoding in `crates/ldlt-cards/src/card.rs`.
-/

namespace LdltEuchre

inductive Suit
  | clubs
  | diamonds
  | hearts
  | spades
  deriving DecidableEq, BEq, Repr, Inhabited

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

def all : List Suit := [.clubs, .diamonds, .hearts, .spades]

def label : Suit → String
  | .clubs => "C"
  | .diamonds => "D"
  | .hearts => "H"
  | .spades => "S"

theorem index_lt (s : Suit) : s.index < 4 := by cases s <;> decide

theorem fromIndex_index (s : Suit) : fromIndex s.index = some s := by
  cases s <;> rfl

theorem index_fromIndex {n : Nat} {s : Suit} (h : fromIndex n = some s) :
    s.index = n := by
  unfold fromIndex at h
  split at h <;> try contradiction
  all_goals (injection h with hs; subst hs; rfl)

theorem index_injective {a b : Suit} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> simp [index] at h ⊢

theorem mem_all (s : Suit) : s ∈ all := by
  cases s <;> simp [all]

end Suit

inductive Rank
  | two | three | four | five | six | seven | eight
  | nine | ten | jack | queen | king | ace
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Rank

def index : Rank → Nat
  | .two => 0
  | .three => 1
  | .four => 2
  | .five => 3
  | .six => 4
  | .seven => 5
  | .eight => 6
  | .nine => 7
  | .ten => 8
  | .jack => 9
  | .queen => 10
  | .king => 11
  | .ace => 12

def fromIndex : Nat → Option Rank
  | 0 => some .two
  | 1 => some .three
  | 2 => some .four
  | 3 => some .five
  | 4 => some .six
  | 5 => some .seven
  | 6 => some .eight
  | 7 => some .nine
  | 8 => some .ten
  | 9 => some .jack
  | 10 => some .queen
  | 11 => some .king
  | 12 => some .ace
  | _ => none

def isEuchreRank : Rank → Bool
  | .nine | .ten | .jack | .queen | .king | .ace => true
  | _ => false

def label : Rank → String
  | .two => "2"
  | .three => "3"
  | .four => "4"
  | .five => "5"
  | .six => "6"
  | .seven => "7"
  | .eight => "8"
  | .nine => "9"
  | .ten => "T"
  | .jack => "J"
  | .queen => "Q"
  | .king => "K"
  | .ace => "A"

def euchreRanks : List Rank := [.nine, .ten, .jack, .queen, .king, .ace]

theorem index_lt (r : Rank) : r.index < 13 := by cases r <;> decide

theorem fromIndex_index (r : Rank) : fromIndex r.index = some r := by
  cases r <;> rfl

theorem index_fromIndex {n : Nat} {r : Rank} (h : fromIndex n = some r) :
    r.index = n := by
  unfold fromIndex at h
  split at h <;> try contradiction
  all_goals (injection h with hs; subst hs; rfl)

theorem index_injective {a b : Rank} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> simp [index] at h ⊢

theorem index_le_twelve (r : Rank) : r.index ≤ 12 := by
  cases r <;> decide

end Rank

structure Card where
  suit : Suit
  rank : Rank
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Card

/-- Canonical compact encoding `suit * 13 + rank` from `ldlt-cards`. -/
def index (c : Card) : Nat := c.suit.index * 13 + c.rank.index

def less (a b : Card) : Bool := a.index < b.index

def isEuchre (c : Card) : Bool := c.rank.isEuchreRank

def label (c : Card) : String := c.rank.label ++ c.suit.label

theorem index_lt_52 (c : Card) : c.index < 52 := by
  unfold index
  have hs := c.suit.index_lt
  have hr := c.rank.index_lt
  omega

theorem index_le_51 (c : Card) : c.index ≤ 51 := by
  have := index_lt_52 c
  omega

theorem index_ext {a b : Card} (h : a.index = b.index) : a = b := by
  cases a with
  | mk sa ra =>
    cases b with
    | mk sb rb =>
      simp only [index] at h
      have hsa : sa = sb := by
        apply Suit.index_injective
        have hs1 := sa.index_lt
        have hs2 := sb.index_lt
        have hr1 := ra.index_lt
        have hr2 := rb.index_lt
        omega
      subst hsa
      have hra : ra = rb := by
        apply Rank.index_injective
        omega
      subst hra
      rfl

end Card

/-- The 24-card Euchre deck in canonical ascending order. -/
def euchreDeck : List Card :=
  Suit.all.flatMap (fun s => Rank.euchreRanks.map (fun r => { suit := s, rank := r }))

def defaultCard : Card := { suit := .clubs, rank := .nine }

theorem euchreDeck_length : euchreDeck.length = 24 := rfl

/-- A 24-card deal permutation (canonical deck order before shuffling). -/
abbrev Permutation := Fin 24 → Card

def permutationList (p : Permutation) : List Card :=
  (List.finRange 24).map (fun i => p i)

def permutationIndices (p : Permutation) : List Nat :=
  (permutationList p).map Card.index

def canonicalDeckPermutation : Permutation :=
  fun i => euchreDeck.getD i.val defaultCard

def permutationFromList (xs : List Card) : Permutation :=
  fun i => xs.getD i.val defaultCard

theorem length_permutationList (p : Permutation) : (permutationList p).length = 24 := by
  simp [permutationList]

inductive Team
  | zero | one
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Team

def index : Team → Nat
  | .zero => 0
  | .one => 1

def opponent : Team → Team
  | .zero => .one
  | .one => .zero

def all : List Team := [.zero, .one]

theorem opponent_opponent (t : Team) : t.opponent.opponent = t := by
  cases t <;> rfl

theorem opponent_ne (t : Team) : t.opponent ≠ t := by
  cases t <;> decide

end Team

inductive Seat
  | zero | one | two | three
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Seat

def index : Seat → Nat
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3

def toFin (s : Seat) : Fin 4 :=
  match s with
  | .zero => ⟨0, by decide⟩
  | .one => ⟨1, by decide⟩
  | .two => ⟨2, by decide⟩
  | .three => ⟨3, by decide⟩

def fromIndex : Nat → Option Seat
  | 0 => some .zero
  | 1 => some .one
  | 2 => some .two
  | 3 => some .three
  | _ => none

def all : List Seat := [.zero, .one, .two, .three]

def next : Seat → Seat
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .zero

def partner : Seat → Seat
  | .zero => .two
  | .one => .three
  | .two => .zero
  | .three => .one

def team : Seat → Team
  | .zero | .two => .zero
  | .one | .three => .one

theorem index_lt (s : Seat) : s.index < 4 := by cases s <;> decide

theorem next_index (s : Seat) : s.next.index = (s.index + 1) % 4 := by
  cases s <;> rfl

theorem next_four (s : Seat) : s.next.next.next.next = s := by
  cases s <;> rfl

theorem next_ne (s : Seat) : s.next ≠ s := by
  cases s <;> decide

theorem partner_team (s : Seat) : s.partner.team = s.team := by
  cases s <;> rfl

theorem partner_partner (s : Seat) : s.partner.partner = s := by
  cases s <;> rfl

theorem index_injective {a b : Seat} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> simp [index] at h ⊢

theorem mem_all (s : Seat) : s ∈ all := by
  cases s <;> simp [all]

end Seat

inductive Phase
  | orderUp | callTrump | dealerDiscard | playing | handComplete
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Phase

def asString : Phase → String
  | .orderUp => "order_up"
  | .callTrump => "call_trump"
  | .dealerDiscard => "dealer_discard"
  | .playing => "playing"
  | .handComplete => "hand_complete"

def tag : Phase → Nat
  | .orderUp => 0
  | .callTrump => 1
  | .dealerDiscard => 2
  | .playing => 3
  | .handComplete => 4

end Phase

inductive Action
  | pass
  | orderUp
  | callTrump (suit : Suit)
  | discard (card : Card)
  | playCard (card : Card)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Action

def key : Action → String
  | .pass => "pass"
  | .orderUp => "order_up"
  | .callTrump s => "call:" ++ s.label
  | .discard c => "discard:" ++ c.label
  | .playCard c => "play:" ++ c.label

end Action

inductive IllegalMove
  | matchOver
  | handComplete
  | noCurrentPlayer (phase : Phase)
  | notYourTurn (expected actual : Seat)
  | actionNotAllowed (phase : Phase) (action : Action)
  | dealerMustCall (seat : Seat)
  | cannotCallUpcardSuit (suit : Suit)
  | cardNotInHand (seat : Seat) (card : Card)
  | mustFollowSuit (card : Card) (ledSuit : Suit)
  | noUpcard
  | noTrump
  | noMaker
  deriving DecidableEq, BEq, Repr, Inhabited

def IllegalMove.key : IllegalMove → String
  | .matchOver => "match_over"
  | .handComplete => "hand_complete"
  | .noCurrentPlayer p => "no_current_player:" ++ p.asString
  | .notYourTurn e a => s!"not_your_turn:expected={e.index},actual={a.index}"
  | .actionNotAllowed p a => "action_not_allowed:" ++ p.asString ++ ":" ++ a.key
  | .dealerMustCall s => s!"dealer_must_call:seat={s.index}"
  | .cannotCallUpcardSuit s => "cannot_call_upcard_suit:" ++ s.label
  | .cardNotInHand s c =>
      s!"card_not_in_hand:seat={s.index},card={c.label}"
  | .mustFollowSuit c led =>
      s!"must_follow_suit:card={c.label},led={led.label}"
  | .noUpcard => "no_upcard"
  | .noTrump => "no_trump"
  | .noMaker => "no_maker"

inductive DealError
  | invalidCard (card : Card)
  | duplicateCard (card : Card)
  | matchOver
  deriving DecidableEq, BEq, Repr, Inhabited

def DealError.key : DealError → String
  | .invalidCard c => "invalid_card:" ++ c.label
  | .duplicateCard c => "duplicate_card:" ++ c.label
  | .matchOver => "match_over"

inductive BidAction
  | pass
  | orderUp (trump : Suit) (dealer : Seat)
  | callTrump (trump : Suit)
  deriving DecidableEq, BEq, Repr, Inhabited

def BidAction.key : BidAction → String
  | .pass => "pass"
  | .orderUp t d => "order_up:" ++ t.label ++ ":" ++ toString d.index
  | .callTrump t => "call_trump:" ++ t.label

structure BidRecord where
  player : Seat
  round : Nat
  action : BidAction
  deriving DecidableEq, BEq, Repr, Inhabited

def BidRecord.key (r : BidRecord) : String :=
  s!"{r.player.index}:{r.round}:{r.action.key}"

structure TrickPlay where
  player : Seat
  card : Card
  deriving DecidableEq, BEq, Repr, Inhabited

def TrickPlay.key (p : TrickPlay) : String :=
  s!"{p.player.index}:{p.card.label}"

structure TrickRecord where
  leader : Seat
  winner : Seat
  ledSuit : Suit
  plays : List TrickPlay
  deriving DecidableEq, BEq, Repr, Inhabited

def TrickRecord.key (r : TrickRecord) : String :=
  s!"{r.leader.index}>{r.winner.index}/{r.ledSuit.label}:" ++
    String.intercalate "," (r.plays.map TrickPlay.key)

structure ScoredHand where
  winnerTeam : Team
  makerTeam : Team
  makerTricks : Nat
  defenderTricks : Nat
  points : Nat
  euchred : Bool
  march : Bool
  gameOver : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

def ScoredHand.key (s : ScoredHand) : String :=
  s!"scored:wt={s.winnerTeam.index},mt={s.makerTeam.index},m={s.makerTricks},d={s.defenderTricks},p={s.points},e={s.euchred},ma={s.march},go={s.gameOver}"

inductive HandResult
  | passedOut
  | scored (hand : ScoredHand)
  deriving DecidableEq, BEq, Repr, Inhabited

def HandResult.key : HandResult → String
  | .passedOut => "passed_out"
  | .scored h => h.key

/-- Raw match configuration before per-game normalization. -/
structure Config where
  winningScore : Nat
  stickTheDealer : Bool
  seed : UInt64
  dealer : Seat
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Config

def new (seed : UInt64) : Config :=
  { winningScore := 10, stickTheDealer := true, seed := seed, dealer := .zero }

def default : Config := new 0

def normalize (c : Config) : Config :=
  if c.winningScore = 0 then { c with winningScore := 1 } else c

theorem normalize_winningScore_pos (c : Config) :
    1 ≤ (normalize c).winningScore := by
  unfold normalize
  by_cases h : c.winningScore = 0
  · simp [h]
  · simp [h]
    exact Nat.pos_of_ne_zero h

end Config

structure Event where
  actor : Seat
  action : Action
  phaseBefore : Phase
  phaseAfter : Phase
  trickWinner : Option Seat
  handResult : Option HandResult
  matchOver : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Viewer-specific redacted snapshot mirroring Rust `MaskedView`. -/
structure MaskedView where
  viewer : Seat
  viewerTeam : Team
  partner : Seat
  phase : Phase
  dealer : Seat
  leader : Option Seat
  currentPlayer : Option Seat
  callingRound : Nat
  handNumber : Nat
  winningScore : Nat
  stickTheDealer : Bool
  scores : Fin 2 → Nat
  tricksWon : Fin 2 → Nat
  upcard : Option Card
  trump : Option Suit
  maker : Option Seat
  orderedUpBy : Option Seat
  handCounts : Fin 4 → Nat
  viewerHand : List Card
  buriedCount : Nat
  legalMoves : List Action
  biddingHistory : List BidRecord
  currentTrick : List TrickPlay
  trickHistory : List TrickRecord
  handResult : Option HandResult
  winningTeam : Option Team
  isMatchOver : Bool

end LdltEuchre
