import Std

/-!
# Core types for the deterministic Klondike model

This module mirrors the public data model of `crates/ldlt-solitaire/src/lib.rs`
on top of `ldlt-cards`. Cards are `Fin 52` with canonical index
`suit * 13 + rank`, where suit order is clubs, diamonds, hearts, spades and
canonical rank order is two through ace. Column indices and action counts are
natural numbers; the conformance harness feeds only `u8` values from the Rust
API and the model rejects out-of-range columns exactly like the crate.
-/

namespace LdltSolitaire

/-- Suit ordering and colors match `ldlt_cards::Suit`. -/
inductive Suit
  | clubs
  | diamonds
  | hearts
  | spades
  deriving DecidableEq, Repr

namespace Suit

def index : Suit → Nat
  | .clubs => 0
  | .diamonds => 1
  | .hearts => 2
  | .spades => 3

def name : Suit → String
  | .clubs => "clubs"
  | .diamonds => "diamonds"
  | .hearts => "hearts"
  | .spades => "spades"

def all : List Suit := [.clubs, .diamonds, .hearts, .spades]

def ofIndex : Nat → Option Suit
  | 0 => some .clubs
  | 1 => some .diamonds
  | 2 => some .hearts
  | 3 => some .spades
  | _ => none

def isRed : Suit → Bool
  | .diamonds | .hearts => true
  | .clubs | .spades => false

end Suit

/-- Card color derived from suit. -/
inductive Color
  | black
  | red
  deriving DecidableEq, Repr

/-- A canonical playing card with index in `0..52`. -/
abbrev Card := Fin 52

namespace Card

/-- Canonical card index `suit * 13 + rank`. -/
def index (c : Card) : Nat := c.val

/-- Canonical rank index: two = 0, ..., ace = 12. -/
def rankIndex (c : Card) : Nat := c.val % 13

/-- Canonical suit index: clubs = 0, ..., spades = 3. -/
def suitIndex (c : Card) : Nat := c.val / 13

def suit (c : Card) : Suit :=
  match c.val / 13 with
  | 0 => .clubs
  | 1 => .diamonds
  | 2 => .hearts
  | _ => .spades

def color (c : Card) : Color :=
  match c.suit with
  | .clubs | .spades => .black
  | .diamonds | .hearts => .red

/-- Traditional solitaire build rank: ace = 0, two = 1, ..., king = 12. -/
def buildRank (c : Card) : Nat := (c.val % 13 + 1) % 13

/-- Build a card from a raw index, rejecting indices above 51. -/
def ofIndex? (n : Nat) : Option Card :=
  if h : n < 52 then some ⟨n, h⟩ else none

end Card

/-- How many cards one draw action takes from stock to waste. -/
inductive DrawMode
  | one
  | three
  deriving DecidableEq, Repr

namespace DrawMode

def count : DrawMode → Nat
  | .one => 1
  | .three => 3

def fromCount : Nat → Option DrawMode
  | 1 => some .one
  | 3 => some .three
  | _ => none

end DrawMode

/-- Validated game configuration. Seeds are natural numbers in `0..2^64-1`. -/
structure Config where
  seed : Nat
  drawMode : DrawMode
  deriving DecidableEq, Repr

/-- A pile reference mirroring `ldlt_solitaire::PileRef`. -/
inductive PileRef
  | stock
  | waste
  | foundation (suit : Suit)
  | tableau (column : Nat)
  deriving DecidableEq, Repr

/-- A complete game action mirroring `ldlt_solitaire::Action`. -/
inductive Action
  | draw
  | recycle
  | move (src dst : PileRef) (count : Nat)
  deriving DecidableEq, Repr

/-- Structured rejection reasons mirroring `ldlt_solitaire::Reject`. -/
inductive Reject
  | gameOver
  | stockEmpty
  | stockNotEmpty
  | wasteEmpty
  | invalidTableauColumn (column : Nat)
  | invalidSource (src : PileRef)
  | invalidDestination (dst : PileRef)
  | invalidCount (count : Nat)
  | sourceEmpty (src : PileRef)
  | notEnoughCards (src : PileRef) (count : Nat) (available : Nat)
  | faceDownCard (column : Nat) (index : Nat)
  | runNotDescendingAlternating (column : Nat)
  | emptyTableauNeedsKing (card : Card)
  | tableauBuildMismatch (card : Card) (onto : Card)
  | foundationSuitMismatch (card : Card) (suit : Suit)
  | foundationNotNext (card : Card) (foundationTop : Option Card)
  deriving DecidableEq, Repr

/-- Successful action events mirroring `ldlt_solitaire::Event`. -/
inductive Event
  | drew (count : Nat)
  | recycled (count : Nat)
  | moved (src dst : PileRef) (count : Nat) (exposed : Option Card)
  deriving DecidableEq, Repr

/-- A tableau slot with its face-up flag. -/
structure TableauCard where
  card : Card
  faceUp : Bool
  deriving DecidableEq, Repr

/-- Complete deterministic Klondike state. -/
structure Game where
  config : Config
  tableau : List (List TableauCard)
  stock : List Card
  waste : List Card
  foundations : List (List Card)
  deriving DecidableEq, Repr

namespace Game

def stockLen (g : Game) : Nat := g.stock.length

def wasteLen (g : Game) : Nat := g.waste.length

def wasteTop (g : Game) : Option Card := g.waste.getLast?

def tableauAt (g : Game) (column : Nat) : List TableauCard :=
  g.tableau.getD column []

def tableauTop (g : Game) (column : Nat) : Option TableauCard :=
  (g.tableauAt column).getLast?

def foundationAt (g : Game) (suit : Suit) : List Card :=
  g.foundations.getD suit.index []

def foundationTop (g : Game) (suit : Suit) : Option Card :=
  (g.foundationAt suit).getLast?

def foundationCount (g : Game) : Nat :=
  (g.foundations.map List.length).sum

def remaining (g : Game) : Nat :=
  52 - g.foundationCount

def isWon (g : Game) : Bool :=
  g.foundations.length == 4 && g.foundations.all (fun pile => pile.length == 13)

def statusString (g : Game) : String :=
  if g.isWon then "won" else "in_progress"

/-- Every card in the state, including hidden tableau cards. -/
def allCards (g : Game) : List Card :=
  (g.tableau.flatMap (fun column => column.map TableauCard.card)) ++
    g.stock ++ g.waste ++ g.foundations.flatten

/-- The tableau slot at a (column, row) position, if present. -/
def tableauSlot? (g : Game) (column row : Nat) : Option TableauCard :=
  (g.tableauAt column)[row]?

/-- Number of cards in a particular foundation. -/
def foundationLen (g : Game) (suit : Suit) : Nat :=
  (g.foundationAt suit).length

end Game

/-- Update the column at `index` in a list of columns. -/
def setColumn (columns : List (List TableauCard)) (index : Nat)
    (column : List TableauCard) : List (List TableauCard) :=
  columns.set index column

/-- Update the foundation at `index` in the foundation list. -/
def setFoundation (foundations : List (List Card)) (index : Nat)
    (pile : List Card) : List (List Card) :=
  foundations.set index pile

end LdltSolitaire
