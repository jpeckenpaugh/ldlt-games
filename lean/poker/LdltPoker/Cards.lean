import LdltPoker.Fnv

/-!
# Cards, SplitMix64, and deterministic dealing

Mirrors `ldlt-cards` and the shuffle/deal entry points of `ldlt-poker`.
Cards are `Fin 52` in canonical index order (`suit * 13 + rank`).
-/

namespace LdltPoker

abbrev Card := Fin 52

def defaultCard : Card := ⟨0, by decide⟩

def Card.rank (c : Card) : Nat := c.val % 13
def Card.suit (c : Card) : Nat := c.val / 13

def rankChar (r : Nat) : Char :=
  match r with
  | 0 => '2' | 1 => '3' | 2 => '4' | 3 => '5' | 4 => '6'
  | 5 => '7' | 6 => '8' | 7 => '9' | 8 => 'T' | 9 => 'J'
  | 10 => 'Q' | 11 => 'K' | _ => 'A'

def suitChar (s : Nat) : Char :=
  match s with
  | 0 => 'C' | 1 => 'D' | 2 => 'H' | _ => 'S'

def cardString (c : Card) : String :=
  String.ofList [rankChar c.rank, suitChar c.suit]

def cardFromCode? (code : String) : Option Card :=
  match code.toList with
  | [r, s] =>
      let ri : Option Nat :=
        match r with
        | '2' => some 0 | '3' => some 1 | '4' => some 2 | '5' => some 3
        | '6' => some 4 | '7' => some 5 | '8' => some 6 | '9' => some 7
        | 'T' => some 8 | 'J' => some 9 | 'Q' => some 10
        | 'K' => some 11 | 'A' => some 12 | _ => none
      let si : Option Nat :=
        match s with
        | 'C' => some 0 | 'D' => some 1 | 'H' => some 2 | 'S' => some 3
        | _ => none
      match ri, si with
      | some rr, some ss =>
          let idx := ss * 13 + rr
          if h : idx < 52 then some ⟨idx, h⟩ else none
      | _, _ => none
  | _ => none

/-- Parse a list of compact card codes such as `["AS", "KS"]`. -/
def cardsFromCodes (codes : List String) : List Card :=
  codes.map (fun s => (cardFromCode? s).getD defaultCard)

def cardsToCodes (cards : List Card) : List String :=
  cards.map cardString

def cardsStringSep (sep : String) (cards : List Card) : String :=
  if cards.isEmpty then "-"
  else String.intercalate sep (cardsToCodes cards)

def cardsString (cards : List Card) : String := cardsStringSep "," cards

/-- SplitMix64 constants (matching `ldlt-rng`). -/
def splitGamma : Nat := 0x9E3779B97F4A7C15
def splitMulA : Nat := 0xBF58476D1CE4E5B9
def splitMulB : Nat := 0x94D049BB133111EB

/-- One SplitMix64 step returning `(output, newState)`. -/
def splitMixNext (state : Nat) : Nat × Nat :=
  let st := (state + splitGamma) % mod64
  let z1 := ((st ^^^ (st >>> 30)) * splitMulA) % mod64
  let z2 := ((z1 ^^^ (z1 >>> 27)) * splitMulB) % mod64
  let out := (z2 ^^^ (z2 >>> 31)) % mod64
  (out, st)

/-- Bounded rejection-sampling loop with explicit fuel. -/
def boundedLoop (fuel bound threshold state : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, state)
  | f + 1 =>
      let (value, next) := splitMixNext state
      if threshold ≤ value then
        (value % bound, next)
      else
        boundedLoop f bound threshold next

/-- Exact SplitMix64 bounded draw.  Fuel 1024 is far above every draw used by
the shuffle in the concrete corpus; the recurrence is total and deterministic. -/
def nextBounded (bound state : Nat) : Nat × Nat :=
  if bound ≤ 1 then (0, state)
  else boundedLoop 1024 bound (mod64 % bound) state

def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: as, i + 1, d => listGetD as i d

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: as, 0, x => x :: as
  | a :: as, i + 1, x => a :: listSet as i x

def swapAt (cards : List Card) (i j : Nat) : List Card :=
  let a := listGetD cards i defaultCard
  let b := listGetD cards j defaultCard
  listSet (listSet cards i b) j a

/-- Fisher-Yates loop processing indices `i, i-1, ..., 1` (bottom-to-top). -/
def shuffleAt (cards : List Card) (state : Nat) : Nat → List Card × Nat
  | 0 => (cards, state)
  | i + 1 =>
      let (j, next) := nextBounded (i + 2) state
      let cards' := swapAt cards (i + 1) j
      shuffleAt cards' next i

/-- Shuffled standard deck in bottom-to-top order, plus final RNG state. -/
def shuffledDeckAndState (seed : Nat) : List Card × Nat :=
  shuffleAt (List.finRange 52) (seed % mod64) 51

def shuffledDeck (seed : Nat) : List Card := (shuffledDeckAndState seed).1

def shuffledRngState (seed : Nat) : Nat := (shuffledDeckAndState seed).2

/-- Top-first form used internally by the game model. -/
def shuffledDeckTop (seed : Nat) : List Card := (shuffledDeck seed).reverse

/-- Derive the deterministic hand seed (`hand_seed_for`). -/
def handSeedFor (baseSeed : Nat) (handNumber : Nat) : Nat :=
  if handNumber ≤ 1 then baseSeed % mod64
  else (splitMixNext ((baseSeed ^^^ handNumber) % mod64)).1

theorem splitMixNext_state_lt (state : Nat) (h : state < mod64) :
    (splitMixNext state).2 < mod64 := by
  unfold splitMixNext
  exact Nat.mod_lt _ (by decide)

theorem handSeedFor_hand_one (base : Nat) : handSeedFor base 1 = base % mod64 := by
  unfold handSeedFor
  simp

/-- Concrete SplitMix64 golden outputs from `ldlt-rng`. -/
theorem splitMixNext_seed_zero_first :
    (splitMixNext 0).1 = 0xE220A8397B1DCDAF := by decide

theorem splitMixNext_seed_zero_state :
    (splitMixNext 0).2 = 0x9E3779B97F4A7C15 := by decide

end LdltPoker
