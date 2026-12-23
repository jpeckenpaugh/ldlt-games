import LdltEuchre.Types

/-!
# Euchre card rules: bowers, effective suits, and trick strength

Mirrors `crates/ldlt-euchre/src/rules.rs` exactly, including the full 52-card
typed card domain so invalid non-Euchre cards can be rejected by deal/action
checks just as in Rust.
-/

namespace LdltEuchre

def sameColor (a b : Suit) : Bool :=
  match a, b with
  | .clubs, .spades | .spades, .clubs => true
  | .diamonds, .hearts | .hearts, .diamonds => true
  | _, _ => false

def isRightBower (card : Card) (trump : Suit) : Bool :=
  card.rank == Rank.jack && card.suit == trump

def isLeftBower (card : Card) (trump : Suit) : Bool :=
  card.rank == Rank.jack && card.suit != trump && sameColor card.suit trump

def effectiveSuit (card : Card) : Option Suit → Suit
  | none => card.suit
  | some trump => if isLeftBower card trump then trump else card.suit

def trumpStrength (card : Card) (trump : Suit) : Option Nat :=
  if card.rank = Rank.jack then
    if card.suit = trump then some 7
    else if sameColor card.suit trump then some 6
    else none
  else if card.suit ≠ trump then none
  else
    match card.rank with
    | .nine => some 1
    | .ten => some 2
    | .queen => some 3
    | .king => some 4
    | .ace => some 5
    | _ => none

def nonTrumpStrength (card : Card) : Option Nat :=
  match card.rank with
  | .nine => some 1
  | .ten => some 2
  | .jack => some 3
  | .queen => some 4
  | .king => some 5
  | .ace => some 6
  | _ => none

structure TrickKey where
  category : Nat
  power : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

namespace TrickKey

/-- Lexicographic strict comparison matching Rust tuple `>` on `(u8, u8)`. -/
def beats (a b : TrickKey) : Bool :=
  decide (a.category > b.category ∨ (a.category = b.category ∧ a.power > b.power))

def le (a b : TrickKey) : Bool := !(a.beats b)

def toNat (k : TrickKey) : Nat := k.category * 16 + k.power

theorem toNat_injective {a b : TrickKey} (ha : a.power < 16) (hb : b.power < 16)
    (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | mk ac ap =>
    cases b with
    | mk bc bp =>
      simp only [toNat] at h
      simp only at ha hb
      have hac : ac = bc := by omega
      have hap : ap = bp := by omega
      subst hac
      subst hap
      rfl

end TrickKey

def trickStrength (card : Card) (ledSuit : Suit) (trump : Suit) : TrickKey :=
  if effectiveSuit card (some trump) = trump then
    { category := 2, power := (trumpStrength card trump).getD 0 }
  else if effectiveSuit card (some trump) = ledSuit then
    { category := 1, power := (nonTrumpStrength card).getD 0 }
  else
    { category := 0, power := 0 }

/-- The effective suit led by the first card in a trick. -/
def ledSuitOf (firstCard : Card) (trump : Suit) : Suit :=
  effectiveSuit firstCard (some trump)

/-- Strictly better trick strength according to the crate's tuple ordering. -/
def strengthBeats (a b : TrickKey) : Bool := a.beats b

end LdltEuchre
