import Init

/-!
# Core types for the Lean model of `ldlt-spades`

These types mirror `crates/ldlt-spades/src/rules.rs` and the public records
in `crates/ldlt-spades/src/state.rs`.
-/

namespace LdltSpades

/-- The four French suits in canonical card-index order. -/
inductive Suit where
  | clubs
  | diamonds
  | hearts
  | spades
  deriving DecidableEq, Repr, Inhabited

namespace Suit

def index : Suit → Nat
  | clubs => 0
  | diamonds => 1
  | hearts => 2
  | spades => 3

def fromIndex? : Nat → Option Suit
  | 0 => some clubs
  | 1 => some diamonds
  | 2 => some hearts
  | 3 => some spades
  | _ => none

def all : List Suit := [clubs, diamonds, hearts, spades]

end Suit

/-- A standard 52-card card, encoded as `suit * 13 + rank` in `Fin 52`. -/
abbrev Card := Fin 52

namespace Card

/-- Canonical zero-based card index `0..51`. -/
def index (c : Card) : Nat := c.val

/-- Canonical zero-based suit index (`Clubs=0`, `Diamonds=1`, `Hearts=2`,
`Spades=3`). -/
def suitIndex (c : Card) : Nat := c.val / 13

/-- Canonical zero-based rank index (`Two=0` through `Ace=12`). -/
def rankIndex (c : Card) : Nat := c.val % 13

/-- The card's suit. -/
def suit (c : Card) : Suit :=
  if c.val / 13 = 0 then .clubs
  else if c.val / 13 = 1 then .diamonds
  else if c.val / 13 = 2 then .hearts
  else .spades

/-- The card's rank index in `0..12`. -/
def rank (c : Card) : Nat := c.val % 13

/-- Converts a canonical card index to a card, rejecting values at least 52. -/
def fromIndex? (n : Nat) : Option Card :=
  if h : n < 52 then some ⟨n, h⟩ else none

/-- All 52 cards in ascending canonical index order. -/
def all : List Card := List.finRange 52

/-- Builds a card from a rank index and suit when the rank is below 13. -/
def mk? (rank : Nat) (suit : Suit) : Option Card :=
  if rank < 13 then fromIndex? (suit.index * 13 + rank) else none

end Card

/-- Partnership team (`{0,2}` or `{1,3}`). -/
inductive Team where
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited

/-- Seat 0..3 in clockwise order. -/
inductive Seat where
  | zero
  | one
  | two
  | three
  deriving DecidableEq, Repr, Inhabited

namespace Team

def index : Team → Nat
  | zero => 0
  | one => 1

def fromIndex? : Nat → Option Team
  | 0 => some zero
  | 1 => some one
  | _ => none

def opponent : Team → Team
  | zero => one
  | one => zero

def seats : Team → List Seat
  | zero => [Seat.zero, Seat.two]
  | one => [Seat.one, Seat.three]

def all : List Team := [zero, one]

end Team

namespace Seat

def index : Seat → Nat
  | zero => 0
  | one => 1
  | two => 2
  | three => 3

def fromIndex? : Nat → Option Seat
  | 0 => some zero
  | 1 => some one
  | 2 => some two
  | 3 => some three
  | _ => none

def ofIndex (n : Nat) : Seat :=
  match fromIndex? (n % 4) with
  | some s => s
  | none => zero

def next : Seat → Seat
  | zero => one
  | one => two
  | two => three
  | three => zero

def partner : Seat → Seat
  | zero => two
  | one => three
  | two => zero
  | three => one

def team : Seat → Team
  | zero => .zero
  | two => .zero
  | one => .one
  | three => .one

def all : List Seat := [zero, one, two, three]

end Seat

/-- Hand phase. -/
inductive Phase where
  | bidding
  | playing
  | handComplete
  deriving DecidableEq, Repr, Inhabited

namespace Phase

def asString : Phase → String
  | bidding => "bidding"
  | playing => "playing"
  | handComplete => "hand_complete"

end Phase

/-- A player action. Bids are natural numbers so out-of-range values can be
modeled and rejected exactly like Rust `u8` values above 13. -/
inductive Action where
  | bid (bid : Nat)
  | playCard (card : Card)
  deriving DecidableEq, Repr, Inhabited

/-- Rejection reasons, mirroring `IllegalMove` in `rules.rs`. -/
inductive IllegalMove where
  | matchOver
  | handComplete
  | handNotComplete (phase : Phase)
  | noCurrentPlayer (phase : Phase)
  | notYourTurn (expected actual : Seat)
  | actionNotAllowed (phase : Phase) (action : Action)
  | invalidBid (bid : Nat)
  | nilBidsDisabled
  | cardNotInHand (seat : Seat) (card : Card)
  | mustFollowSuit (card : Card) (ledSuit : Suit)
  | mustNotLeadSpades (card : Card)
  deriving DecidableEq, Repr

/-- Alias matching the rejection naming used in the crate. -/
abbrev Reject := IllegalMove

/-- Explicit deal errors, mirroring `DealError`. -/
inductive DealError where
  | wrongCardCount (expected actual : Nat)
  | duplicateCard (card : Card)
  | matchOver
  | handNotComplete (phase : Phase)
  deriving DecidableEq, Repr

/-- Final match outcome. -/
inductive MatchResult where
  | ongoing
  | win (team : Team)
  | tie
  deriving DecidableEq, Repr, Inhabited

namespace MatchResult

def isOver : MatchResult → Bool
  | ongoing => false
  | win _ => true
  | tie => true

def winner : MatchResult → Option Team
  | ongoing => none
  | win team => some team
  | tie => none

end MatchResult

/-- Outcome of one nil bid. -/
inductive NilResult where
  | success
  | failed
  deriving DecidableEq, Repr, Inhabited

/-- Match configuration. `winningScore` is normalized to at least one when a
game is constructed. -/
structure Config where
  winningScore : Int
  nilBidsEnabled : Bool
  seed : UInt64
  dealer : Seat
  deriving DecidableEq, Repr

namespace Config

def new (seed : UInt64) : Config :=
  { winningScore := 500, nilBidsEnabled := true, seed := seed, dealer := .zero }

def normalize (c : Config) : Config :=
  if c.winningScore <= 0 then { c with winningScore := 1 } else c

end Config

/-- Fixed-size pair indexed by team (`a0` team 0, `a1` team 1). -/
structure Pair (α : Type) where
  a0 : α
  a1 : α
  deriving DecidableEq, Repr

namespace Pair

def get {α : Type} (p : Pair α) (t : Team) : α :=
  match t with
  | .zero => p.a0
  | .one => p.a1

def set {α : Type} (p : Pair α) (t : Team) (v : α) : Pair α :=
  match t with
  | .zero => { p with a0 := v }
  | .one => { p with a1 := v }

def toList {α : Type} (p : Pair α) : List α := [p.a0, p.a1]

def same {α : Type} (x : α) : Pair α := ⟨x, x⟩

end Pair

/-- Fixed-size quadruple indexed by seat (`q0` seat 0 through `q3` seat 3). -/
structure Quad (α : Type) where
  q0 : α
  q1 : α
  q2 : α
  q3 : α
  deriving DecidableEq, Repr

namespace Quad

def get {α : Type} (q : Quad α) (s : Seat) : α :=
  match s with
  | .zero => q.q0
  | .one => q.q1
  | .two => q.q2
  | .three => q.q3

def set {α : Type} (q : Quad α) (s : Seat) (v : α) : Quad α :=
  match s with
  | .zero => { q with q0 := v }
  | .one => { q with q1 := v }
  | .two => { q with q2 := v }
  | .three => { q with q3 := v }

def toList {α : Type} (q : Quad α) : List α := [q.q0, q.q1, q.q2, q.q3]

def same {α : Type} (x : α) : Quad α := ⟨x, x, x, x⟩

end Quad

/-- One card played into a trick. -/
structure TrickPlay where
  player : Seat
  card : Card
  deriving DecidableEq, Repr

/-- One submitted bid in bidding order. -/
structure BidRecord where
  player : Seat
  bid : Nat
  deriving DecidableEq, Repr

/-- A completed trick recorded in public history. -/
structure TrickRecord where
  leader : Seat
  winner : Seat
  ledSuit : Suit
  plays : Quad TrickPlay
  deriving DecidableEq, Repr

/-- Scoring detail for one team in one completed hand. -/
structure TeamHandScore where
  team : Team
  bid : Nat
  tricks : Nat
  totalTricks : Nat
  made : Bool
  contractPoints : Int
  overtricks : Nat
  nilPoints : Int
  bagPenalty : Int
  scoreDelta : Int
  bagsBefore : Nat
  bagsAfter : Nat
  deriving DecidableEq, Repr

/-- The scored outcome of one completed hand. -/
structure HandResult where
  bids : Quad Nat
  tricks : Quad Nat
  contractTeam : Team
  contractBid : Nat
  nilResults : Quad (Option NilResult)
  teams : Pair TeamHandScore
  scores : Pair Int
  matchResult : MatchResult
  deriving DecidableEq, Repr

/-- A successfully applied action and its public consequences. -/
structure Event where
  actor : Seat
  action : Action
  phaseBefore : Phase
  phaseAfter : Phase
  trickWinner : Option Seat
  handResult : Option HandResult
  matchOver : Bool
  deriving DecidableEq, Repr

/-- Full persistent/public game state, mirroring the stored fields of Rust
`Game`. The hands are kept sorted canonically and capped at 13 cards. -/
structure Game where
  config : Config
  seed : UInt64
  handNumber : Nat
  phase : Phase
  dealer : Seat
  leader : Option Seat
  currentPlayer : Option Seat
  bids : Quad (Option Nat)
  biddingHistory : List BidRecord
  contractTeam : Option Team
  contractBid : Option Nat
  scores : Pair Int
  bags : Pair Nat
  tricksWon : Quad Nat
  hands : Quad (List Card)
  spadesBroken : Bool
  currentTrick : List TrickPlay
  trickHistory : List TrickRecord
  handResult : Option HandResult
  deriving DecidableEq, Repr

/-- Redacted viewer-specific snapshot. No seed, deck order, or non-viewer
hand contents are stored: other seats contribute only `handCounts`. -/
structure MaskedView where
  viewer : Seat
  viewerTeam : Team
  partner : Seat
  phase : Phase
  dealer : Seat
  leader : Option Seat
  currentPlayer : Option Seat
  handNumber : Nat
  winningScore : Int
  nilBidsEnabled : Bool
  bids : Quad (Option Nat)
  teamBids : Pair Nat
  contractTeam : Option Team
  contractBid : Option Nat
  scores : Pair Int
  bags : Pair Nat
  tricksWon : Pair Nat
  tricksBySeat : Quad Nat
  spadesBroken : Bool
  handCounts : Quad Nat
  viewerHand : List Card
  legalMoves : List Action
  biddingHistory : List BidRecord
  currentTrick : List TrickPlay
  trickHistory : List TrickRecord
  handResult : Option HandResult
  matchResult : MatchResult
  isMatchOver : Bool
  deriving DecidableEq, Repr

end LdltSpades
