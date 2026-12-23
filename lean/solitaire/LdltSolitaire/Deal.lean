import LdltSolitaire.Rules
import LdltSolitaire.Rng

/-!
# Deal, deck validation, and seeded constructors

The standard deck is the ascending canonical card list `0..51`. It is shuffled
with `shuffleCards` and dealt top-first: column `i` receives `i + 1` consecutive
cards from the top of the shuffled deck (first taken is the column bottom, last
taken is its face-up top), and the remaining 24 cards become the stock in
bottom-to-top order.
-/

namespace LdltSolitaire

/-- Standard 52-card deck in ascending canonical index order. -/
def standardDeck : List Card := List.finRange 52

/-- Errors from explicit deck/permutation constructors. -/
inductive DealError
  | duplicateCard (card : Card)
  | incompleteDeck (len : Nat)
  deriving DecidableEq, Repr

/-- First duplicate in a list scanning left to right. -/
def findDuplicateAux (seen : List Card) : List Card → Option Card
  | [] => none
  | card :: rest =>
      if seen.contains card then some card
      else findDuplicateAux (card :: seen) rest

def findDuplicate (cards : List Card) : Option Card :=
  findDuplicateAux [] cards

/-- A list containing each of the 52 cards exactly once. -/
def isPermutation (cards : List Card) : Bool :=
  cards.length == 52 &&
    (List.finRange 52).all (fun card => cards.count card == 1)

/-- Mark the top (last) slot of a non-empty column face-up. -/
def markTopFaceUp (slots : List TableauCard) : List TableauCard :=
  match slots.getLast? with
  | none => slots
  | some last => slots.dropLast ++ [{ last with faceUp := true }]

/-- Deal columns one through seven from a top-first card list. -/
def dealSeven : Nat → Nat → List Card → List (List TableauCard) × List Card
  | 0, _, rest => ([], rest)
  | columns + 1, len, rest =>
      let taken := rest.take len
      let rest' := rest.drop len
      let slots := taken.map (fun card => ({ card := card, faceUp := false } : TableauCard))
      let marked := markTopFaceUp slots
      let (more, stockTopFirst) := dealSeven columns (len + 1) rest'
      (marked :: more, stockTopFirst)

/-- Deal from a bottom-to-top deck without validating its length. -/
def dealUnchecked (config : Config) (bottomToTop : List Card) : Game :=
  let topFirst := bottomToTop.reverse
  let dealt := dealSeven 7 1 topFirst
  { config := config
    tableau := dealt.1
    stock := dealt.2.reverse
    waste := []
    foundations := [[], [], [], []] }

/-- Deal from an explicit bottom-to-top deck, rejecting wrong lengths. -/
def fromDeck? (config : Config) (cards : List Card) : Except DealError Game :=
  if cards.length == 52 then .ok (dealUnchecked config cards)
  else .error (.incompleteDeck cards.length)

/-- Deal from an explicit bottom-to-top permutation, rejecting duplicates. -/
def fromPermutation (config : Config) (cards : List Card) : Except DealError Game :=
  if cards.length != 52 then
    .error (.incompleteDeck cards.length)
  else
    match findDuplicate cards with
    | some card => .error (.duplicateCard card)
    | none => .ok (dealUnchecked config cards)

/-- Seeded deal: shuffle the standard deck with SplitMix64 and deal it. -/
def newGame (config : Config) : Game :=
  let shuffled := shuffleCards standardDeck config.seed
  dealUnchecked config shuffled.1

/-- The 52-card bottom-to-top deck produced by the seeded shuffle. -/
def seededDeck (seed : Nat) : List Card :=
  (shuffleCards standardDeck seed).1

theorem standardDeck_length : standardDeck.length = 52 := by
  simp [standardDeck]

/-- Golden shuffled deck fragments from `ldlt-cards` tests (seed 0). -/
theorem deck_shuffle_seed_zero_golden :
    (seededDeck 0).take 8 = [46, 36, 8, 40, 14, 24, 44, 9] ∧
    ((seededDeck 0).drop 44).map Card.index = [51, 3, 32, 43, 18, 29, 12, 35] := by
  decide

end LdltSolitaire
