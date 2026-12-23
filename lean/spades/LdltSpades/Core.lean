import LdltSpades.Types

/-!
# Executable rule model for `ldlt-spades`

This module mirrors `crates/ldlt-spades/src/game.rs`,
`crates/ldlt-spades/src/rules.rs`, `crates/ldlt-spades/src/state.rs`,
`crates/ldlt-spades/src/view.rs`, and the deterministic `SplitMix64` /
Fisher-Yates deal used by `ldlt-spades` through `ldlt-cards`.
-/

namespace LdltSpades

def DECK_LEN : Nat := 52
def HAND_SIZE : Nat := 13
def TRICKS_PER_HAND : Nat := 13
def MAX_BIDS : Nat := 4
def MAX_TRICKS : Nat := 13
def DEFAULT_WINNING_SCORE : Int := 500
def BAGS_PER_PENALTY : Nat := 10
def BAG_PENALTY : Int := 100
def NIL_BONUS : Int := 100
def MAX_LEGAL_MOVES : Nat := 14
def NEXT_BOUNDED_FUEL : Nat := 64

/-! ## SplitMix64 and seeded Fisher-Yates shuffle -/

structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace SplitMix64

def new (seed : UInt64) : SplitMix64 := { state := seed }

/-- One SplitMix64 output and updated state. Arithmetic wraps modulo 2^64. -/
def nextU64 (s : SplitMix64) : UInt64 × SplitMix64 :=
  let state := s.state + 0x9E3779B97F4A7C15
  let z0 := state
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  (z2 ^^^ (z2 >>> 31), { state := state })

/-- Bounded unbiased draw modeled with an explicit rejection fuel, matching
`SplitMix64::next_bounded` on every draw that accepts within the fuel. -/
def nextBoundedFuel (s : SplitMix64) (bound : Nat) : Nat → Nat × SplitMix64
  | 0 => (0, s)
  | fuel + 1 =>
      if bound ≤ 1 then
        (0, s)
      else
        let b : UInt64 := UInt64.ofNat bound
        let threshold : UInt64 := ((0 : UInt64) - b) % b
        let (v, s') := s.nextU64
        if v ≥ threshold then
          ((v % b).toNat, s')
        else
          nextBoundedFuel s' bound fuel

def nextBounded (s : SplitMix64) (bound : Nat) : Nat × SplitMix64 :=
  nextBoundedFuel s bound NEXT_BOUNDED_FUEL

end SplitMix64

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

def swapAt {α : Type} (xs : List α) (i j : Nat) : List α :=
  match listGet? xs i, listGet? xs j with
  | some a, some b => listSet (listSet xs i b) j a
  | _, _ => xs

/-- Fisher-Yates shuffle over a list, matching `ldlt_cards::shuffle`:
for index `i` from `len - 1` down to `1`, draw `j` in `0..i` and swap. -/
def shuffleAux : Nat → List Card → SplitMix64 → List Card × SplitMix64
  | 0, cards, rng => (cards, rng)
  | i + 1, cards, rng =>
      let (j, rng') := SplitMix64.nextBounded rng (i + 2)
      shuffleAux i (swapAt cards (i + 1) j) rng'

def shuffleList (cards : List Card) (rng : SplitMix64) : List Card × SplitMix64 :=
  if cards.length ≤ 1 then
    (cards, rng)
  else
    shuffleAux (cards.length - 1) cards rng

/-- Deterministic 52-card permutation for `seed`: canonical deck shuffled in
place with `SplitMix64::new(seed)`. -/
def shuffledPermutation (seed : UInt64) : List Card :=
  (shuffleList Card.all (SplitMix64.new seed)).1

/-! ## Permutation validation, sorted hands, and dealing -/

def findDuplicateAux : List Card → List Card → Option Card
  | [], _ => none
  | c :: cs, seen => if c ∈ seen then some c else findDuplicateAux cs (c :: seen)

def validatePermutationList (p : List Card) : Except DealError Unit :=
  if p.length ≠ DECK_LEN then
    .error (.wrongCardCount DECK_LEN p.length)
  else
    match findDuplicateAux p [] with
    | some c => .error (.duplicateCard c)
    | none => .ok ()

def permutationFromDeck (cards : List Card) : Except DealError (List Card) :=
  if cards.length ≠ DECK_LEN then
    .error (.wrongCardCount DECK_LEN cards.length)
  else
    match findDuplicateAux cards [] with
    | some c => .error (.duplicateCard c)
    | none => .ok cards

def defaultCard : Card := ⟨0, by decide⟩

/-- Insertion into a canonically sorted list (duplicates are impossible for
validated 52-card permutations). -/
def insertSortedTotal (c : Card) : List Card → List Card
  | [] => [c]
  | x :: xs =>
      if c.val < x.val then c :: x :: xs
      else x :: insertSortedTotal c xs

def sortCards (xs : List Card) : List Card :=
  xs.foldl (fun acc c => insertSortedTotal c acc) []

def removeFirst (c : Card) : List Card → List Card × Bool
  | [] => ([], false)
  | x :: xs =>
      if x = c then
        (xs, true)
      else
        match removeFirst c xs with
        | (rest, found) => (x :: rest, found)

def removeCard (hand : List Card) (c : Card) : List Card × Bool :=
  removeFirst c hand

/-- The thirteen cards at positions `seat, seat+4, ..., seat+48`, sorted
canonically. For validated 52-card permutations this is exactly the result of
the crate's round-robin `Hand::insert_sorted` deal. -/
def dealCardsFor (perm : List Card) (seat : Seat) : List Card :=
  sortCards ((List.range 13).map (fun k => perm.getD (seat.index + 4 * k) defaultCard))

/-- Card `i` is dealt to seat `i % 4` and each hand is sorted canonically. -/
def dealHands (perm : List Card) : Quad (List Card) :=
  { q0 := dealCardsFor perm .zero
    q1 := dealCardsFor perm .one
    q2 := dealCardsFor perm .two
    q3 := dealCardsFor perm .three }

/-! ## Bidding totals and contract selection -/

def knownBid : Option Nat → Nat
  | none => 0
  | some b => b

def satAddNat (limit : Nat) (a b : Nat) : Nat := min limit (a + b)

def satAddU8 (a b : Nat) : Nat := satAddNat 255 a b
def satAddU16 (a b : Nat) : Nat := satAddNat 65535 a b
def satAddU32 (a b : Nat) : Nat := satAddNat 4294967295 a b

def i32Max : Int := 2147483647
def i32Min : Int := -2147483648

def satAddI32 (a b : Int) : Int :=
  let s := a + b
  if s > i32Max then i32Max
  else if s < i32Min then i32Min
  else s

def teamBidsOf (bids : Quad (Option Nat)) : Pair Nat :=
  { a0 := satAddU8 (knownBid (bids.get .zero)) (knownBid (bids.get .two))
    a1 := satAddU8 (knownBid (bids.get .one)) (knownBid (bids.get .three)) }

def biddingOrder (dealer : Seat) : List Seat :=
  let first := dealer.next
  let second := first.next
  let third := second.next
  [first, second, third, third.next]

def teamCompletion (dealer : Seat) (bids : Quad (Option Nat)) (team : Team) : Nat :=
  let rec go : List Seat → Nat → Option Nat → Option Nat → Nat
    | [], _, firstPos, lastPos =>
        match lastPos with
        | some p => p
        | none => firstPos.getD 0
    | s :: rest, pos, firstPos, lastPos =>
        if s.team = team then
          let firstPos' :=
            match firstPos with
            | none => some pos
            | some _ => firstPos
          let lastPos' :=
            if knownBid (bids.get s) > 0 then some pos else lastPos
          go rest (pos + 1) firstPos' lastPos'
        else
          go rest (pos + 1) firstPos lastPos
  go (biddingOrder dealer) 0 none none

/-- Contract team and bid from four bids. Higher partnership total wins;
ties go to the team whose last positive bid appears first in bidding order,
or whose first seat appears first when its total is zero. -/
def contractFromBids (dealer : Seat) (bids : Quad (Option Nat)) : Team × Nat :=
  let totals := teamBidsOf bids
  let t0 := totals.get .zero
  let t1 := totals.get .one
  if t0 > t1 then
    (Team.zero, t0)
  else if t1 > t0 then
    (Team.one, t1)
  else if teamCompletion dealer bids Team.zero ≤ teamCompletion dealer bids Team.one then
    (Team.zero, t0)
  else
    (Team.one, t1)

/-! ## Trick resolution -/

def cardBeats (card incumbent : Card) (ledSuit : Suit) : Bool :=
  let cardSpade := card.suit == .spades
  let incSpade := incumbent.suit == .spades
  if cardSpade && !incSpade then
    true
  else if !cardSpade && incSpade then
    false
  else if cardSpade then
    card.rank > incumbent.rank
  else if card.suit == ledSuit && incumbent.suit == ledSuit then
    card.rank > incumbent.rank
  else if card.suit == ledSuit then
    true
  else if incumbent.suit == ledSuit then
    false
  else
    false

def trickWinner (plays : List TrickPlay) : Option Seat :=
  match plays with
  | [] => none
  | first :: rest =>
      let ledSuit := first.card.suit
      let best := rest.foldl
        (fun best play =>
          if cardBeats play.card best.card ledSuit then play else best)
        first
      some best.player

/-! ## Game queries -/

namespace Game

def matchResult (g : Game) : MatchResult :=
  let threshold := g.config.winningScore
  let s0 := g.scores.get .zero
  let s1 := g.scores.get .one
  let reached0 := s0 ≥ threshold
  let reached1 := s1 ≥ threshold
  if reached0 && reached1 then
    if s0 > s1 then .win .zero
    else if s1 > s0 then .win .one
    else .tie
  else if reached0 then .win .zero
  else if reached1 then .win .one
  else .ongoing

def isMatchOver (g : Game) : Bool := g.matchResult.isOver

def hand (g : Game) (seat : Seat) : List Card := g.hands.get seat

def bid (g : Game) (seat : Seat) : Option Nat := g.bids.get seat

def teamBids (g : Game) : Pair Nat := teamBidsOf g.bids

def currentBid (g : Game) : Option Nat :=
  if (g.bids.toList).all (fun b => b.isNone) then
    none
  else
    some (max (g.teamBids.get .zero) (g.teamBids.get .one))

def teamTricks (g : Game) : Pair Nat :=
  { a0 := g.tricksWon.get .zero + g.tricksWon.get .two
    a1 := g.tricksWon.get .one + g.tricksWon.get .three }

def tricksWonBy (g : Game) (seat : Seat) : Nat := g.tricksWon.get seat

/-- Whether `card` passes the play-phase lead/follow-suit filter for `seat`. -/
def playAllowed (g : Game) (seat : Seat) (card : Card) : Bool :=
  match g.currentTrick with
  | [] =>
      g.spadesBroken || card.suit != .spades ||
        (g.hand seat).all (fun c => c.suit == .spades)
  | first :: _ =>
      let ledSuit := first.card.suit
      let mustFollow := (g.hand seat).any (fun c => c.suit == ledSuit)
      !mustFollow || card.suit == ledSuit

/-- Legal moves for the active seat in canonical order. -/
def legalMovesFor (g : Game) (seat : Seat) : List Action :=
  if g.isMatchOver || g.currentPlayer != some seat then
    []
  else
    match g.phase with
    | .bidding =>
        let firstBid := if g.config.nilBidsEnabled then 0 else 1
        (List.range (14 - firstBid)).map (fun k => Action.bid (firstBid + k))
    | .playing =>
        ((g.hand seat).filter (fun c => g.playAllowed seat c)).map Action.playCard
    | .handComplete => []

/-- Legal moves for the current active seat. -/
def legalMoves (g : Game) : List Action :=
  match g.currentPlayer with
  | some seat => g.legalMovesFor seat
  | none => []

/-! ## Hand scoring -/

/-- Scoring for a two-seat partnership in the crate's seat order
(`[seatA, seatB]`: `[0,2]` for team 0 and `[1,3]` for team 1). Nil bidders
contribute to `totalTricks` and nil points only; their tricks never enter the
regular contract bid, eligible tricks, overtricks, or bags. -/
def scoreTwoSeats (bagsBefore : Nat) (team : Team)
    (bidA tricksA bidB tricksB : Nat) : TeamHandScore :=
  let totalA := satAddU8 0 tricksA
  let total := satAddU8 totalA tricksB
  let nilA :=
    if bidA = 0 then (if tricksA = 0 then NIL_BONUS else -NIL_BONUS) else 0
  let regularBidA := if bidA = 0 then 0 else satAddU8 0 bidA
  let regularTricksA := if bidA = 0 then 0 else satAddU8 0 tricksA
  let nilB :=
    if bidB = 0 then
      nilA + (if tricksB = 0 then NIL_BONUS else -NIL_BONUS)
    else nilA
  let bid := if bidB = 0 then regularBidA else satAddU8 regularBidA bidB
  let eligible :=
    if bidB = 0 then regularTricksA else satAddU8 regularTricksA tricksB
  let made := eligible ≥ bid
  let signedContract := Int.ofNat bid * 10
  let contractPoints := if made then signedContract else -signedContract
  let overtricks := if made then eligible - bid else 0
  let rawBags := satAddU16 bagsBefore overtricks
  let penaltySets := rawBags / BAGS_PER_PENALTY
  let bagPenalty : Int := -(Int.ofNat penaltySets * BAG_PENALTY)
  let bagsAfter := rawBags % BAGS_PER_PENALTY
  let scoreDelta := contractPoints + nilB + bagPenalty
  { team := team
    bid := bid
    tricks := eligible
    totalTricks := total
    made := made
    contractPoints := contractPoints
    overtricks := overtricks
    nilPoints := nilB
    bagPenalty := bagPenalty
    scoreDelta := scoreDelta
    bagsBefore := bagsBefore
    bagsAfter := bagsAfter }

def scoreTeamValues (g : Game) (team : Team) (bids tricks : Quad Nat) : TeamHandScore :=
  match team with
  | .zero =>
      scoreTwoSeats (g.bags.get .zero) .zero
        (bids.get .zero) (tricks.get .zero) (bids.get .two) (tricks.get .two)
  | .one =>
      scoreTwoSeats (g.bags.get .one) .one
        (bids.get .one) (tricks.get .one) (bids.get .three) (tricks.get .three)

def nilResultFor (bid tricks : Nat) : Option NilResult :=
  if bid = 0 then
    if tricks = 0 then some .success else some .failed
  else
    none

def nilResultsOf (bids tricks : Quad Nat) : Quad (Option NilResult) :=
  { q0 := nilResultFor (bids.get .zero) (tricks.get .zero)
    q1 := nilResultFor (bids.get .one) (tricks.get .one)
    q2 := nilResultFor (bids.get .two) (tricks.get .two)
    q3 := nilResultFor (bids.get .three) (tricks.get .three) }

def scoreHand (g : Game) : Game × HandResult :=
  let bids : Quad Nat :=
    { q0 := (g.bids.get .zero).getD 0
      q1 := (g.bids.get .one).getD 0
      q2 := (g.bids.get .two).getD 0
      q3 := (g.bids.get .three).getD 0 }
  let tricks := g.tricksWon
  let t0 := scoreTeamValues g Team.zero bids tricks
  let t1 := scoreTeamValues g Team.one bids tricks
  let scores :=
    { a0 := satAddI32 (g.scores.get .zero) t0.scoreDelta
      a1 := satAddI32 (g.scores.get .one) t1.scoreDelta }
  let bags :=
    { a0 := t0.bagsAfter
      a1 := t1.bagsAfter }
  let g' := { g with scores := scores, bags := bags }
  let result : HandResult :=
    { bids := bids
      tricks := tricks
      contractTeam := g.contractTeam.getD Team.zero
      contractBid := g.contractBid.getD 0
      nilResults := nilResultsOf bids tricks
      teams := { a0 := t0, a1 := t1 }
      scores := scores
      matchResult := g'.matchResult }
  (g', result)

/-! ## Applying actions -/

def pushBounded {α : Type} (xs : List α) (capacity : Nat) (x : α) : List α :=
  if xs.length < capacity then xs ++ [x] else xs

def trickRecordOf (leader : Seat) (winner : Seat) (ledSuit : Suit)
    (plays : List TrickPlay) : TrickRecord :=
  let p0 := plays.getD 0 ⟨Seat.zero, 0⟩
  let p1 := plays.getD 1 p0
  let p2 := plays.getD 2 p0
  let p3 := plays.getD 3 p0
  { leader := leader
    winner := winner
    ledSuit := ledSuit
    plays := { q0 := p0, q1 := p1, q2 := p2, q3 := p3 } }

def applyBid (g : Game) (actor : Seat) (bid : Nat) : Except IllegalMove (Game × Event) :=
  if bid > 13 then
    .error (.invalidBid bid)
  else if bid = 0 && !g.config.nilBidsEnabled then
    .error .nilBidsDisabled
  else
    let phaseBefore := g.phase
    let bids' := g.bids.set actor (some bid)
    let history' := pushBounded g.biddingHistory MAX_BIDS { player := actor, bid := bid }
    let g' :=
      if history'.length = MAX_BIDS then
        let (team, total) := contractFromBids g.dealer bids'
        let leader := g.dealer.next
        { g with bids := bids'
                 biddingHistory := history'
                 contractTeam := some team
                 contractBid := some total
                 phase := .playing
                 leader := some leader
                 currentPlayer := some leader }
      else
        { g with bids := bids'
                 biddingHistory := history'
                 currentPlayer := some actor.next }
    let event : Event :=
      { actor := actor
        action := .bid bid
        phaseBefore := phaseBefore
        phaseAfter := g'.phase
        trickWinner := none
        handResult := none
        matchOver := g'.isMatchOver }
    .ok (g', event)

def playPlay (actor : Seat) (card : Card) : TrickPlay :=
  { player := actor, card := card }

def playHandAfter (g : Game) (actor : Seat) (card : Card) : List Card :=
  (removeCard (g.hand actor) card).1

def playHands (g : Game) (actor : Seat) (card : Card) : Quad (List Card) :=
  g.hands.set actor (playHandAfter g actor card)

def playTrick (g : Game) (actor : Seat) (card : Card) : List TrickPlay :=
  pushBounded g.currentTrick 4 (playPlay actor card)

def playBroken (g : Game) (card : Card) : Bool :=
  g.spadesBroken || card.suit == .spades

def playWinner (g : Game) (actor : Seat) (card : Card) : Seat :=
  (trickWinner (playTrick g actor card)).getD actor

def playLedSuit (g : Game) (actor : Seat) (card : Card) : Suit :=
  match playTrick g actor card with
  | first :: _ => first.card.suit
  | [] => card.suit

def playRecordLeader (g : Game) (actor : Seat) (card : Card) : Seat :=
  g.leader.getD
    (match playTrick g actor card with
     | first :: _ => first.player
     | [] => actor)

def playRecord (g : Game) (actor : Seat) (card : Card) : TrickRecord :=
  trickRecordOf (playRecordLeader g actor card) (playWinner g actor card)
    (playLedSuit g actor card) (playTrick g actor card)

def playHistory (g : Game) (actor : Seat) (card : Card) : List TrickRecord :=
  pushBounded g.trickHistory MAX_TRICKS (playRecord g actor card)

def playTricksWon (g : Game) (actor : Seat) (card : Card) : Quad Nat :=
  let winner := playWinner g actor card
  g.tricksWon.set winner (satAddU8 (g.tricksWon.get winner) 1)

def playG1 (g : Game) (actor : Seat) (card : Card) : Game :=
  { g with hands := playHands g actor card
           tricksWon := playTricksWon g actor card
           spadesBroken := playBroken g card
           currentTrick := []
           trickHistory := playHistory g actor card
           leader := some (playWinner g actor card) }

def playIncompleteState (g : Game) (actor : Seat) (card : Card) : Game :=
  { g with hands := playHands g actor card
           currentTrick := playTrick g actor card
           spadesBroken := playBroken g card
           currentPlayer := some actor.next }

def playCompleteState (g : Game) (actor : Seat) (card : Card) : Game :=
  let (scored, result) := scoreHand (playG1 g actor card)
  { scored with phase := .handComplete
                currentPlayer := none
                handResult := some result }

def playNormalState (g : Game) (actor : Seat) (card : Card) : Game :=
  { playG1 g actor card with currentPlayer := some (playWinner g actor card) }

/-- State transition after a play passes validation. -/
def applyPlaySuccess (g : Game) (actor : Seat) (card : Card) : Game × Event :=
  let phaseBefore := g.phase
  if (playTrick g actor card).length < 4 then
    let g' := playIncompleteState g actor card
    let event : Event :=
      { actor := actor, action := .playCard card,
        phaseBefore := phaseBefore, phaseAfter := g'.phase,
        trickWinner := none, handResult := none,
        matchOver := g'.isMatchOver }
    (g', event)
  else if (playHistory g actor card).length ≥ MAX_TRICKS then
    let g' := playCompleteState g actor card
    let result := (scoreHand (playG1 g actor card)).2
    let event : Event :=
      { actor := actor, action := .playCard card,
        phaseBefore := phaseBefore, phaseAfter := g'.phase,
        trickWinner := some (playWinner g actor card),
        handResult := some result,
        matchOver := g'.isMatchOver }
    (g', event)
  else
    let g' := playNormalState g actor card
    let event : Event :=
      { actor := actor, action := .playCard card,
        phaseBefore := phaseBefore, phaseAfter := g'.phase,
        trickWinner := some (playWinner g actor card),
        handResult := none,
        matchOver := g'.isMatchOver }
    (g', event)

def playLeadError? (g : Game) (actor : Seat) (card : Card) : Option IllegalMove :=
  let hand := g.hand actor
  match g.currentTrick with
  | [] =>
      if card.suit == .spades && !g.spadesBroken then
        if hand.any (fun held => held.suit != .spades) then
          some (.mustNotLeadSpades card)
        else none
      else none
  | first :: _ =>
      let ledSuit := first.card.suit
      let mustFollow := hand.any (fun held => held.suit == ledSuit)
      if mustFollow && card.suit != ledSuit then
        some (.mustFollowSuit card ledSuit)
      else none

def applyPlayCard (g : Game) (actor : Seat) (card : Card) :
    Except IllegalMove (Game × Event) :=
  if !(g.hand actor).contains card then
    .error (.cardNotInHand actor card)
  else
    match playLeadError? g actor card with
    | some err => .error err
    | none => .ok (applyPlaySuccess g actor card)

def applyForCurrent (g : Game) (actor : Seat) (action : Action) :
    Except IllegalMove (Game × Event) :=
  match g.phase with
  | .bidding =>
      match action with
      | .bid bid => applyBid g actor bid
      | other => .error (.actionNotAllowed .bidding other)
  | .playing =>
      match action with
      | .playCard card => applyPlayCard g actor card
      | other => .error (.actionNotAllowed .playing other)
  | .handComplete => .error .handComplete

def apply (g : Game) (action : Action) : Except IllegalMove (Game × Event) :=
  if g.isMatchOver then
    .error .matchOver
  else if g.phase == .handComplete then
    .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some seat => applyForCurrent g seat action

def applyAs (g : Game) (seat : Seat) (action : Action) :
    Except IllegalMove (Game × Event) :=
  if g.isMatchOver then
    .error .matchOver
  else if g.phase == .handComplete then
    .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some current =>
        if seat != current then
          .error (.notYourTurn current seat)
        else
          applyForCurrent g seat action

/-- State-only transition: errors return the original state unchanged. -/
def applyState (g : Game) (action : Action) : Game :=
  match g.apply action with
  | .ok (g', _) => g'
  | .error _ => g

def applyAsState (g : Game) (seat : Seat) (action : Action) : Game :=
  match g.applyAs seat action with
  | .ok (g', _) => g'
  | .error _ => g

/-! ## Construction, redeal, and next-hand entry points -/

def emptyGame (config : Config) : Game :=
  let config := config.normalize
  { config := config
    seed := config.seed
    handNumber := 0
    phase := .handComplete
    dealer := config.dealer
    leader := none
    currentPlayer := none
    bids := Quad.same none
    biddingHistory := []
    contractTeam := none
    contractBid := none
    scores := Pair.same 0
    bags := Pair.same 0
    tricksWon := Quad.same 0
    hands := Quad.same []
    spadesBroken := false
    currentTrick := []
    trickHistory := []
    handResult := none }

def setupHand (g : Game) (perm : List Card) : Game :=
  let first := g.dealer.next
  { g with
      phase := .bidding
      leader := some first
      currentPlayer := some first
      bids := Quad.same none
      biddingHistory := []
      contractTeam := none
      contractBid := none
      tricksWon := Quad.same 0
      hands := dealHands perm
      spadesBroken := false
      currentTrick := []
      trickHistory := []
      handResult := none }

def newGame (config : Config) : Game :=
  let base := emptyGame config
  (setupHand { base with handNumber := 1 } (shuffledPermutation base.config.seed))

def fromPermutationGame (config : Config) (perm : List Card) :
    Except DealError Game :=
  match validatePermutationList perm with
  | .error e => .error e
  | .ok _ =>
      let base := emptyGame config
      .ok (setupHand { base with handNumber := 1 } perm)

def fromDeckGame (config : Config) (cards : List Card) : Except DealError Game :=
  match permutationFromDeck cards with
  | .error e => .error e
  | .ok perm => fromPermutationGame config perm

def startNextHand (g : Game) (seed : UInt64) : Except IllegalMove Game :=
  if g.isMatchOver then
    .error .matchOver
  else if g.phase != .handComplete then
    .error (.handNotComplete g.phase)
  else
    let g1 :=
      { g with dealer := g.dealer.next
               seed := seed
               handNumber := satAddU32 g.handNumber 1 }
    .ok (setupHand g1 (shuffledPermutation seed))

def startNextHandWithPermutation (g : Game) (perm : List Card) :
    Except DealError Game :=
  if g.isMatchOver then
    .error .matchOver
  else if g.phase != .handComplete then
    .error (.handNotComplete g.phase)
  else
    match validatePermutationList perm with
    | .error e => .error e
    | .ok _ =>
        let g1 :=
          { g with dealer := g.dealer.next
                   handNumber := satAddU32 g.handNumber 1 }
        .ok (setupHand g1 perm)

def dealWithPermutation (g : Game) (perm : List Card) : Except DealError Game :=
  if g.isMatchOver then
    .error .matchOver
  else
    match validatePermutationList perm with
    | .error e => .error e
    | .ok _ => .ok (setupHand g perm)

def dealWithDeck (g : Game) (cards : List Card) : Except DealError Game :=
  if g.isMatchOver then
    .error .matchOver
  else
    match permutationFromDeck cards with
    | .error e => .error e
    | .ok perm => .ok (setupHand g perm)

end Game

/-! ## Masked view -/

def MaskedView.build (g : Game) (viewer : Seat) : MaskedView :=
  let counts : Quad Nat :=
    { q0 := (g.hand .zero).length
      q1 := (g.hand .one).length
      q2 := (g.hand .two).length
      q3 := (g.hand .three).length }
  { viewer := viewer
    viewerTeam := viewer.team
    partner := viewer.partner
    phase := g.phase
    dealer := g.dealer
    leader := g.leader
    currentPlayer := g.currentPlayer
    handNumber := g.handNumber
    winningScore := g.config.winningScore
    nilBidsEnabled := g.config.nilBidsEnabled
    bids := g.bids
    teamBids := g.teamBids
    contractTeam := g.contractTeam
    contractBid := g.contractBid
    scores := g.scores
    bags := g.bags
    tricksWon := g.teamTricks
    tricksBySeat := g.tricksWon
    spadesBroken := g.spadesBroken
    handCounts := counts
    viewerHand := g.hand viewer
    legalMoves := g.legalMovesFor viewer
    biddingHistory := g.biddingHistory
    currentTrick := g.currentTrick
    trickHistory := g.trickHistory
    handResult := g.handResult
    matchResult := g.matchResult
    isMatchOver := g.isMatchOver }

def Game.maskedView (g : Game) (viewer : Seat) : MaskedView :=
  MaskedView.build g viewer

def MaskedView.handCount (v : MaskedView) (seat : Seat) : Nat :=
  v.handCounts.get seat

def MaskedView.handIsVisible (v : MaskedView) (seat : Seat) : Bool :=
  v.viewer = seat

def MaskedView.ledSuit (v : MaskedView) : Option Suit :=
  match v.currentTrick with
  | [] => none
  | first :: _ => some first.card.suit

end LdltSpades
