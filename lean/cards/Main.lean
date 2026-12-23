import Std
import LdltCards

/-!
# Rust/Lean conformance oracle for `ldlt-cards`

Emits a deterministic report covering card encoding/decoding/display and
ordering, `CardSet` algebra/cardinality/iteration/raw bits, standard and euchre
decks, `Deck.fromCards` validation errors, draw/remove behavior, SplitMix64
vectors, and seeded Fisher–Yates shuffle vectors.

`rust_conformance/src/main.rs` emits the exact same bytes directly from the
Rust crate; `check_conformance.sh` diffs the two reports byte for byte.
-/

open LdltCards

namespace CardsConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def joinWith (sep : String) (xs : List String) : String :=
  String.intercalate sep xs

def natList (xs : List Nat) : String :=
  joinWith "," (xs.map toString)

def joinU64 (xs : List UInt64) : String :=
  joinWith "," (xs.map (fun x => toString x.toNat))

def indices (cards : List Card) : String :=
  natList (cards.map Card.index)

def displays (cards : List Card) : String :=
  joinWith "," (cards.map Card.display)

def setIndices (s : CardSet) : String :=
  indices s.iterList

def setIndicesRev (s : CardSet) : String :=
  indices s.iterRevList

def cardAt (i : Nat) : Card :=
  (Card.fromIndex i).getD (Card.new .two .clubs)

def suitName : Suit → String
  | .clubs => "clubs"
  | .diamonds => "diamonds"
  | .hearts => "hearts"
  | .spades => "spades"

def rankName : Rank → String
  | .two => "two"
  | .three => "three"
  | .four => "four"
  | .five => "five"
  | .six => "six"
  | .seven => "seven"
  | .eight => "eight"
  | .nine => "nine"
  | .ten => "ten"
  | .jack => "jack"
  | .queen => "queen"
  | .king => "king"
  | .ace => "ace"

def colorName : Color → String
  | .red => "red"
  | .black => "black"

def dashCard? : Option Card → String
  | some c => toString c.index
  | none => "-"

def dashList (xs : List (Option Card)) : String :=
  joinWith "," (xs.map dashCard?)

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hex16 (n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  let padded := List.replicate (16 - digits.length) '0' ++ digits
  String.ofList padded

def u64hex (x : UInt64) : String := hex16 x.toNat

def distinctNats : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinctNats xs

def isPermIndices (original shuffled : List Nat) : Bool :=
  (original.length == shuffled.length) &&
    distinctNats shuffled &&
    shuffled.all (fun x => original.any (fun y => decide (x = y)))

def drawSteps (d : Deck) : Nat → List (Option Card) × Deck
  | 0 => ([], d)
  | n + 1 =>
      let step := d.draw
      let rest := drawSteps step.2 n
      (step.1 :: rest.1, rest.2)

def takeU64 (s : SplitMix64) : Nat → List UInt64 × SplitMix64
  | 0 => ([], s)
  | n + 1 =>
      let step := s.nextU64
      let rest := takeU64 step.2 n
      (step.1 :: rest.1, rest.2)

def takeBounded (s : SplitMix64) (bound : Nat) :
    Nat → List Nat × SplitMix64
  | 0 => ([], s)
  | n + 1 =>
      let step := s.nextBounded bound
      let rest := takeBounded step.2 bound n
      (step.1 :: rest.1, rest.2)

def deckOrEmpty : Except DeckError Deck → Deck
  | .ok d => d
  | .error _ => Deck.empty

def fromCardsErrorLine (caseName : String) (error : DeckError) : String :=
  match error with
  | .duplicateCard c =>
      s!"from_cards|case={caseName}|result=error|kind=duplicate|card={Card.display c}|display={DeckError.display error}"
  | .tooManyCards count =>
      s!"from_cards|case={caseName}|result=error|kind=too_many|count={count}|display={DeckError.display error}"

def shuffleLine (name : String) (seed : UInt64) (deck : Deck) : String :=
  let original := deck.cards.map Card.index
  let result := deck.shuffle (SplitMix64.new seed)
  let shuffled := result.1.cards
  let shuffledIdx := shuffled.map Card.index
  let distinct := distinctNats shuffledIdx
  let permutation := isPermIndices original shuffledIdx
  s!"shuffle|deck={name}|seed={seed.toNat}|state={u64hex result.2.state}|len={shuffledIdx.length}|distinct={boolStr distinct}|permutation={boolStr permutation}|indices={natList shuffledIdx}"

def setEqBits (a b : CardSet) : Bool :=
  decide (a.bits = b.bits)

def main : IO Unit := do
  let mut lines : List String := []

  -- Cards
  lines := lines ++ ["== cards =="]
  for suit in Suit.all do
    let decoded := Suit.fromIndex suit.index == some suit
    lines := lines ++ [
      s!"suit|index={suit.index}|name={suitName suit}|symbol={String.singleton (Suit.symbol suit)}|color={colorName suit.color}|from_index_roundtrip={boolStr decoded}"
    ]
  let suit4 := match Suit.fromIndex 4 with
    | some s => suitName s
    | none => "-"
  let suit255 := match Suit.fromIndex 255 with
    | some s => suitName s
    | none => "-"
  lines := lines ++ [s!"decode|kind=suit|input=4|result={suit4}|input=255|result={suit255}"]
  for rank in Rank.all do
    let decoded := Rank.fromIndex rank.index == some rank
    lines := lines ++ [
      s!"rank|index={rank.index}|name={rankName rank}|symbol={String.singleton (Rank.symbol rank)}|from_index_roundtrip={boolStr decoded}"
    ]
  let rank13 := match Rank.fromIndex 13 with
    | some r => rankName r
    | none => "-"
  let rank255 := match Rank.fromIndex 255 with
    | some r => rankName r
    | none => "-"
  lines := lines ++ [s!"decode|kind=rank|input=13|result={rank13}|input=255|result={rank255}"]
  for i in List.range 52 do
    let c := cardAt i
    lines := lines ++ [
      s!"card|index={c.index}|display={Card.display c}|rank={rankName c.rank}|rank_index={c.rank.index}|suit={suitName c.suit}|suit_index={c.suit.index}|color={colorName c.color}|from_index_roundtrip={boolStr (Card.fromIndex c.index == some c)}"
    ]
  let card52 := match Card.fromIndex 52 with
    | some c => Card.display c
    | none => "-"
  let card255 := match Card.fromIndex 255 with
    | some c => Card.display c
    | none => "-"
  lines := lines ++ [s!"decode|kind=card|input=52|result={card52}|input=255|result={card255}"]
  let fixture := cardAt 21
  lines := lines ++ [
    s!"card_fixture|index={fixture.index}|display={Card.display fixture}|rank={rankName fixture.rank}|suit={suitName fixture.suit}|color={colorName fixture.color}|encode_eq={boolStr (Card.new fixture.rank fixture.suit == fixture)}"
  ]
  let ordered := [cardAt 51, cardAt 0, cardAt 37].mergeSort (fun a b => decide (a.index ≤ b.index))
  lines := lines ++ [
    s!"order|input=51,0,37|sorted={indices ordered}|canonical={boolStr (indices ordered == "0,37,51")}"
  ]

  -- CardSet
  lines := lines ++ ["== cardset =="]
  let empty := CardSet.empty
  let full := CardSet.full
  let a := CardSet.fromList [cardAt 0, cardAt 1, cardAt 2]
  let b := CardSet.fromList [cardAt 2, cardAt 3]
  let cset := CardSet.fromList [cardAt 2]
  lines := lines ++ [
    s!"set|name=empty|bits={empty.bits}|len={empty.len}|iter={setIndices empty}|rev={setIndicesRev empty}",
    s!"set|name=full|bits={full.bits}|len={full.len}|iter={setIndices full}|rev={setIndicesRev full}",
    s!"set|name=A|bits={a.bits}|len={a.len}|iter={setIndices a}|rev={setIndicesRev a}",
    s!"set|name=B|bits={b.bits}|len={b.len}|iter={setIndices b}|rev={setIndicesRev b}"
  ]
  let u := a.union b
  let inter := a.intersection b
  let dab := a.difference b
  let dba := b.difference a
  let ca := a.complement
  lines := lines ++ [
    s!"ops|union|bits={u.bits}|len={u.len}|iter={setIndices u}",
    s!"ops|intersection|bits={inter.bits}|len={inter.len}|iter={setIndices inter}",
    s!"ops|difference_ab|bits={dab.bits}|len={dab.len}|iter={setIndices dab}",
    s!"ops|difference_ba|bits={dba.bits}|len={dba.len}|iter={setIndices dba}",
    s!"ops|complement_A|bits={ca.bits}|len={ca.len}|iter={setIndices ca}"
  ]
  let highInput : Nat := 2 ^ 64 - 1
  let fromMax := CardSet.fromBits highInput
  let highMaskInput : Nat := 2 ^ 60 + 2 ^ 51
  let fromHigh := CardSet.fromBits highMaskInput
  lines := lines ++ [
    s!"from_bits|input={highInput}|bits={fromMax.bits}|len={fromMax.len}|iter_len={fromMax.iterList.length}",
    s!"from_bits|input={highMaskInput}|bits={fromHigh.bits}|len={fromHigh.len}|iter={setIndices fromHigh}"
  ]
  let s0 := CardSet.empty
  let ins1 := s0.insert (cardAt 51)
  let s1 := ins1.1
  let ins2 := s1.insert (cardAt 51)
  let s2 := ins2.1
  let rem1 := s2.remove (cardAt 51)
  let s3 := rem1.1
  let rem2 := s3.remove (cardAt 51)
  let s4 := rem2.1
  lines := lines ++ [
    s!"insert|step=insert_AS|returned={boolStr ins1.2}|len={s1.len}|contains={boolStr (s1.contains (cardAt 51))}",
    s!"insert|step=insert_AS_again|returned={boolStr ins2.2}|len={s2.len}|contains={boolStr (s2.contains (cardAt 51))}",
    s!"insert|step=remove_AS|returned={boolStr rem1.2}|len={s3.len}|contains={boolStr (s3.contains (cardAt 51))}",
    s!"insert|step=remove_AS_again|returned={boolStr rem2.2}|len={s4.len}|contains={boolStr (s4.contains (cardAt 51))}"
  ]
  let iterSet := CardSet.fromList [cardAt 0, cardAt 7, cardAt 51]
  let it0 := CardSetIter.new iterSet
  let hint := it0.sizeHint
  let n1 := it0.next
  let it1 := n1.2
  let n2 := it1.nextBack
  let it2 := n2.2
  let l1 := it2.exactLen
  let n3 := it2.next
  let it3 := n3.2
  let n4 := it3.next
  let it4 := n4.2
  let n5 := it4.nextBack
  let it5 := n5.2
  let l2 := it5.exactLen
  lines := lines ++ [
    s!"iter_mix|set={setIndices iterSet}|hint={hint.1},{hint.2.getD 0}|next={dashCard? n1.1}|back={dashCard? n2.1}|len={l1}|next2={dashCard? n3.1}|next3={dashCard? n4.1}|back2={dashCard? n5.1}|final_len={l2}"
  ]
  let laws : List (String × Bool) :=
    [ ("union_comm", setEqBits (a.union b) (b.union a))
    , ("union_assoc", setEqBits ((a.union b).union cset) (a.union (b.union cset)))
    , ("union_idem", setEqBits (a.union a) a)
    , ("union_empty", setEqBits (empty.union a) a)
    , ("intersection_comm", setEqBits (a.intersection b) (b.intersection a))
    , ("intersection_assoc",
        setEqBits ((a.intersection b).intersection cset) (a.intersection (b.intersection cset)))
    , ("intersection_idem", setEqBits (a.intersection a) a)
    , ("intersection_full", setEqBits (full.intersection a) a)
    , ("complement_involution", setEqBits ca.complement a)
    , ("difference_eq_intersection_complement",
        setEqBits (a.difference b) (a.intersection b.complement))
    , ("union_difference_intersection",
        setEqBits ((a.difference b).union (a.intersection b)) a)
    , ("union_complement_full", setEqBits (a.union ca) full)
    , ("intersection_complement_empty", setEqBits (a.intersection ca) empty)
    , ("len_union_add_intersection", u.len + inter.len == a.len + b.len)
    , ("len_complement_add", ca.len + a.len == 52)
    , ("len_difference_add_intersection", dab.len + inter.len == a.len)
    , ("de_morgan_union",
        setEqBits (a.union b).complement (a.complement.intersection b.complement))
    , ("de_morgan_intersection",
        setEqBits (a.intersection b).complement (a.complement.union b.complement))
    ]
  lines := lines ++ [
    "laws|" ++ joinWith "|" (laws.map (fun (name, value) => s!"{name}={boolStr value}"))
  ]

  -- Decks
  lines := lines ++ ["== decks =="]
  let standard := Deck.standard
  let euchre := Deck.euchre
  let standardDistinct := distinctNats (standard.cards.map Card.index)
  let standardContainsAll :=
    (List.range 52).all (fun i => standard.contains (cardAt i))
  let standardTop := standard.cards.getLast?.map Card.display |>.getD "-"
  lines := lines ++ [
    s!"deck|kind=standard|len={standard.len}|capacity={deckCapacity}|full={boolStr standard.isFull}|distinct={boolStr standardDistinct}|contains_all={boolStr standardContainsAll}|top={standardTop}|indices={indices standard.cards}|displays={displays standard.cards}"
  ]
  let euchreDistinct := distinctNats (euchre.cards.map Card.index)
  let euchreAllNine := euchre.cards.all (fun c => decide (Rank.nine.index ≤ c.rank.index))
  let euchreTop := euchre.cards.getLast?.map Card.display |>.getD "-"
  lines := lines ++ [
    s!"deck|kind=euchre|len={euchre.len}|full={boolStr euchre.isFull}|distinct={boolStr euchreDistinct}|all_nine_to_ace={boolStr euchreAllNine}|top={euchreTop}|indices={indices euchre.cards}|displays={displays euchre.cards}"
  ]
  let stdDraw5 := drawSteps standard 5
  let stdAfter := stdDraw5.2
  let stdTopAfter := stdAfter.cards.getLast?.map Card.display |>.getD "-"
  lines := lines ++ [
    s!"draw|deck=standard|draw5={dashList stdDraw5.1}|len={stdAfter.len}|contains_AS={boolStr (stdAfter.contains (cardAt 51))}|top_after={stdTopAfter}"
  ]
  let smallDeck := deckOrEmpty (Deck.fromCards [cardAt 0, cardAt 1, cardAt 2])
  let smallDraw := drawSteps smallDeck 4
  let smallAfter := smallDraw.2
  lines := lines ++ [
    s!"draw|deck=small|sequence={dashList smallDraw.1}|len={smallAfter.len}|empty={boolStr smallAfter.isEmpty}"
  ]
  let orderCards := [cardAt 51, cardAt 0, cardAt 37]
  match Deck.fromCards orderCards with
  | .ok d =>
      let draws := (drawSteps d 3).1
      lines := lines ++ [
        s!"from_cards|case=order|result=ok|len=3|indices={indices orderCards}|draws={dashList draws}"
      ]
  | .error e => lines := lines ++ [fromCardsErrorLine "order" e]
  match Deck.fromCards [cardAt 51, cardAt 0, cardAt 51] with
  | .ok _ => lines := lines ++ ["from_cards|case=duplicate|result=ok"]
  | .error e => lines := lines ++ [fromCardsErrorLine "duplicate" e]
  match Deck.fromCards [cardAt 0, cardAt 51, cardAt 37, cardAt 0] with
  | .ok _ => lines := lines ++ ["from_cards|case=duplicate_later|result=ok"]
  | .error e => lines := lines ++ [fromCardsErrorLine "duplicate_later" e]
  match Deck.fromCards (List.replicate 53 (cardAt 0)) with
  | .ok _ => lines := lines ++ ["from_cards|case=too_many|result=ok"]
  | .error e => lines := lines ++ [fromCardsErrorLine "too_many" e]
  match Deck.fromCards (List.replicate 53 (cardAt 7)) with
  | .ok _ => lines := lines ++ ["from_cards|case=too_many_precedence|result=ok"]
  | .error e => lines := lines ++ [fromCardsErrorLine "too_many_precedence" e]
  let allCards := (List.range 52).map cardAt
  match Deck.fromCards allCards with
  | .ok d =>
      let distinct := distinctNats (d.cards.map Card.index)
      lines := lines ++ [
        s!"from_cards|case=full|result=ok|len={d.len}|indices_len={d.cards.length}|distinct={boolStr distinct}"
      ]
  | .error e => lines := lines ++ [fromCardsErrorLine "full" e]
  match Deck.fromCards [] with
  | .ok d =>
      lines := lines ++ [
        s!"from_cards|case=empty|result=ok|len={d.len}|indices={indices d.cards}"
      ]
  | .error e => lines := lines ++ [fromCardsErrorLine "empty" e]
  let sevenDiamonds := cardAt 18
  let remStd := standard.remove sevenDiamonds
  let stdRemoved := remStd.1
  let stdAfterRemove := remStd.2
  lines := lines ++ [
    s!"remove|deck=standard|card={Card.display sevenDiamonds}|index={sevenDiamonds.index}|removed={boolStr stdRemoved}|len={stdAfterRemove.len}|contains={boolStr (stdAfterRemove.contains sevenDiamonds)}|indices={indices stdAfterRemove.cards}"
  ]
  let smallRemoveDeck := deckOrEmpty (Deck.fromCards [cardAt 0, cardAt 1, cardAt 2])
  let remMid := smallRemoveDeck.remove (cardAt 1)
  lines := lines ++ [
    s!"remove|deck=small|remove={Card.display (cardAt 1)}|removed={boolStr remMid.1}|len={remMid.2.len}|remaining={displays remMid.2.cards}"
  ]
  let smallAbsentDeck := deckOrEmpty (Deck.fromCards [cardAt 0, cardAt 1, cardAt 2])
  let remAbsent := smallAbsentDeck.remove (cardAt 51)
  lines := lines ++ [
    s!"remove|deck=small_absent|remove={Card.display (cardAt 51)}|removed={boolStr remAbsent.1}|len={remAbsent.2.len}|remaining={displays remAbsent.2.cards}"
  ]

  -- RNG vectors
  lines := lines ++ ["== rng =="]
  let r0 := takeU64 (SplitMix64.new 0) 3
  lines := lines ++ [s!"rng|seed=0|u64={joinWith "," (r0.1.map u64hex)}"]
  let r42 := takeU64 (SplitMix64.new 42) 3
  lines := lines ++ [s!"rng|seed=42|u64={joinWith "," (r42.1.map u64hex)}"]
  let rb := takeBounded (SplitMix64.new 0) 6 10
  lines := lines ++ [
    s!"rng|seed=0|bounded6={natList rb.1}|state={u64hex rb.2.state}"
  ]

  -- Shuffle vectors
  lines := lines ++ ["== shuffle =="]
  lines := lines ++ [shuffleLine "standard" 0 Deck.standard]
  lines := lines ++ [shuffleLine "standard" 1 Deck.standard]
  lines := lines ++ [shuffleLine "standard" 42 Deck.standard]
  lines := lines ++ [shuffleLine "standard" 12345 Deck.standard]
  lines := lines ++ [shuffleLine "standard" 51966 Deck.standard]
  lines := lines ++ [shuffleLine "standard" (UInt64.ofNat (2 ^ 64 - 1)) Deck.standard]
  lines := lines ++ [shuffleLine "euchre" 0 Deck.euchre]
  lines := lines ++ [shuffleLine "euchre" 42 Deck.euchre]
  lines := lines ++ [shuffleLine "euchre" (UInt64.ofNat 81985529216486895) Deck.euchre]
  let customCards := [cardAt 51, cardAt 0, cardAt 18, cardAt 37, cardAt 21, cardAt 46]
  let customDeck := deckOrEmpty (Deck.fromCards customCards)
  lines := lines ++ [shuffleLine "custom6" 7 customDeck]
  lines := lines ++ [shuffleLine "custom6" 99 customDeck]
  lines := lines ++ [shuffleLine "empty" 7 Deck.empty]
  let singletonDeck := deckOrEmpty (Deck.fromCards [cardAt 51])
  lines := lines ++ [shuffleLine "singleton" 7 singletonDeck]

  for line in lines do
    IO.println line

end CardsConformance

def main : IO Unit := CardsConformance.main
