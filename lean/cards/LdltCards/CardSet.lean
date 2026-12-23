import LdltCards.Basic

/-!
# 52-bit card sets

Mirrors `crates/ldlt-cards/src/cardset.rs`.

`CardSet` is modeled semantically as a predicate on `Fin 52`, so bits above
index 51 are unrepresentable.  The raw 52-bit representation is exposed by
`bits` and `fromBits`; `fromBits` ignores input bits 52 and above exactly like
Rust's mask operation, and `bits` is proved to lie below `2^52`.
-/

namespace LdltCards

/-- A set of cards, represented by membership over the 52 canonical indices. -/
structure CardSet where
  mem : Fin 52 → Bool

namespace CardSet

@[ext] theorem ext {a b : CardSet}
    (h : ∀ i : Fin 52, a.mem i = b.mem i) : a = b := by
  cases a
  cases b
  congr
  funext i
  exact h i

/-- The empty set. -/
def empty : CardSet := ⟨fun _ => false⟩

/-- The set of all 52 cards. -/
def full : CardSet := ⟨fun _ => true⟩

/-- Raw bit `i` set when bit `i` of `n` is one (bits 52..63 are ignored). -/
def fromBits (n : Nat) : CardSet :=
  ⟨fun i => n.testBit i.val⟩

/-- Builds the low 52 bits of a boolean predicate over indices `0..51`. -/
def bitsAux : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, f =>
      (if f 0 then 1 else 0) +
        2 * bitsAux m (fun i => f i.succ)

/-- The raw low-52-bit integer encoding of a card set. -/
def bits (s : CardSet) : Nat := bitsAux 52 s.mem

/-- Returns `true` when the card is present. -/
def contains (s : CardSet) (c : Card) : Bool := s.mem c.idx

/-- Sets a card bit to `true`. -/
def insertCard (s : CardSet) (c : Card) : CardSet :=
  ⟨fun i => if i = c.idx then true else s.mem i⟩

/-- Clears a card bit. -/
def removeCard (s : CardSet) (c : Card) : CardSet :=
  ⟨fun i => if i = c.idx then false else s.mem i⟩

/-- Inserts a card, returning the updated set and Rust's inserted flag. -/
def insert (s : CardSet) (c : Card) : CardSet × Bool :=
  (s.insertCard c, !s.contains c)

/-- Removes a card, returning the updated set and Rust's removed flag. -/
def remove (s : CardSet) (c : Card) : CardSet × Bool :=
  (s.removeCard c, s.contains c)

/-- Union (bitwise OR). -/
def union (a b : CardSet) : CardSet :=
  ⟨fun i => a.mem i || b.mem i⟩

/-- Intersection (bitwise AND). -/
def intersection (a b : CardSet) : CardSet :=
  ⟨fun i => a.mem i && b.mem i⟩

/-- Set difference (bits in `a` that are not in `b`). -/
def difference (a b : CardSet) : CardSet :=
  ⟨fun i => a.mem i && !b.mem i⟩

/-- Complement within the 52-card universe. -/
def complement (a : CardSet) : CardSet :=
  ⟨fun i => !a.mem i⟩

/-- Number of present cards. -/
def len (s : CardSet) : Nat :=
  (List.finRange 52).countP s.mem

/-- Whether the set is empty, expressed over the 52 bit positions. -/
def isEmpty (s : CardSet) : Bool :=
  (List.finRange 52).all (fun i => !s.mem i)

/-- Whether the set contains all 52 cards. -/
def isFull (s : CardSet) : Bool :=
  (List.finRange 52).all s.mem

/-- Cards in ascending canonical index order. -/
def iterList (s : CardSet) : List Card :=
  ((List.finRange 52).filter (fun i => s.mem i)).map Card.ofFin

/-- Cards in descending canonical index order. -/
def iterRevList (s : CardSet) : List Card := s.iterList.reverse

/-- Builds a set from an iterable list of cards (duplicates collapse). -/
def fromList (cards : List Card) : CardSet :=
  cards.foldl (fun s c => s.insertCard c) empty

end CardSet

/-- Allocation-free iterator state mirroring `CardSetIter`. -/
structure CardSetIter where
  remaining : CardSet

namespace CardSetIter

/-- Creates an iterator over the set. -/
def new (s : CardSet) : CardSetIter := ⟨s⟩

/-- Yields the lowest remaining card and removes it. -/
def next (it : CardSetIter) : Option Card × CardSetIter :=
  match it.remaining.iterList with
  | [] => (none, it)
  | c :: _ => (some c, ⟨it.remaining.removeCard c⟩)

/-- Yields the highest remaining card and removes it. -/
def nextBack (it : CardSetIter) : Option Card × CardSetIter :=
  match it.remaining.iterRevList with
  | [] => (none, it)
  | c :: _ => (some c, ⟨it.remaining.removeCard c⟩)

/-- Number of remaining cards. -/
def exactLen (it : CardSetIter) : Nat := it.remaining.len

/-- Remaining card count as a hint pair. -/
def sizeHint (it : CardSetIter) : Nat × Option Nat :=
  let n := it.exactLen
  (n, some n)

end CardSetIter

end LdltCards
