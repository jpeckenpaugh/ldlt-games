import LdltCribbage.Basic
import LdltCribbage.Scoring

/-!
# Deterministic Cribbage engine model

Mirrors the state machine in `crates/ldlt-cribbage/src/game.rs` plus the
SplitMix64 / Fisher–Yates deal from `ldlt-rng` and `ldlt-cards`.
-/

namespace LdltCribbage

/-! ## SplitMix64 and deterministic shuffle -/

def smGamma : UInt64 := 0x9E3779B97F4A7C15
def smMulA : UInt64 := 0xBF58476D1CE4E5B9
def smMulB : UInt64 := 0x94D049BB133111EB

/-- One SplitMix64 draw: returns `(output, newState)`. -/
def splitMixNext (state : UInt64) : UInt64 × UInt64 :=
  let s := state + smGamma
  let z1 := (s ^^^ (s >>> 30)) * smMulA
  let z2 := (z1 ^^^ (z1 >>> 27)) * smMulB
  let out := z2 ^^^ (z2 >>> 31)
  (out, s)

def nextBoundedLoop (bound threshold : UInt64) :
    Nat → UInt64 → Option (UInt64 × UInt64)
  | 0, _ => none
  | fuel + 1, st =>
      let (v, st') := splitMixNext st
      if v ≥ threshold then some (v % bound, st')
      else nextBoundedLoop bound threshold fuel st'

/-- Bounded rejection sampling. The fuel is a documented finite bound (64
draws per sample); for all bounds and every sample in this project's corpora the
first draw is accepted. The Rust implementation loops without a bound. -/
def nextBoundedFuel (fuel : Nat) (state : UInt64) (bound : UInt64) :
    UInt64 × UInt64 :=
  if bound = 0 then (0, state)
  else if bound = 1 then (0, state)
  else
    let threshold := (0 - bound) % bound
    match nextBoundedLoop bound threshold fuel state with
    | some r => r
    | none => (0, state)

def nextBounded (state : UInt64) (bound : UInt64) : UInt64 × UInt64 :=
  nextBoundedFuel 64 state bound

def listGetD {α : Type} (l : List α) (i : Nat) (d : α) : α := l.getD i d

def listSet {α : Type} (l : List α) (i : Nat) (v : α) : List α := l.set i v

def swapPositions {α : Type} [Inhabited α] (l : List α) (i j : Nat) : List α :=
  let a := listGetD l i default
  let b := listGetD l j default
  listSet (listSet l i b) j a

def standardDeck : List Card := List.finRange 52

def shuffleLoop : Nat → List Card → UInt64 → List Card × UInt64
  | 0, deck, st => (deck, st)
  | i + 1, deck, st =>
      match nextBounded st (UInt64.ofNat (i + 2)) with
      | (j, st1) =>
          shuffleLoop i (swapPositions deck (i + 1) j.toNat) st1

/-- The deterministic 52-card deal permutation for `seed`:
`Deck::standard()` shuffled with descending Fisher–Yates using
`SplitMix64::new(seed)`. -/
def shuffledPermutation (seed : UInt64) : List Card :=
  (shuffleLoop 51 standardDeck seed).1

/-! ## Game state -/

structure Game where
  config : Config
  seed : UInt64
  handNumber : Nat
  phase : Phase
  showStage : Option ShowStage
  dealer : Seat
  currentPlayer : Option Seat
  scores : Nat × Nat
  hands : List Card × List Card
  keptHands : List Card × List Card
  discarded : Bool × Bool
  crib : List Card
  starter : Card
  runningCount : Nat
  roundStart : Nat
  roundLastPlayer : Option Seat
  goSaid : Bool × Bool
  pegging : List PegPlay
  handResult : Option HandResult
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Game

def hand (g : Game) (seat : Seat) : List Card := pairGet g.hands seat
def keptHand (g : Game) (seat : Seat) : List Card := pairGet g.keptHands seat
def score (g : Game) (seat : Seat) : Nat := pairGet g.scores seat
def hasSaidGo (g : Game) (seat : Seat) : Bool := pairGet g.goSaid seat

def winner (g : Game) : Option Seat :=
  if pairGet g.scores .zero ≥ g.config.winningScore then some .zero
  else if pairGet g.scores .one ≥ g.config.winningScore then some .one
  else none

def isMatchOver (g : Game) : Bool := (g.winner).isSome

def starter? (g : Game) : Option Card :=
  if g.phase = .discard then none else some g.starter

def cribOwner (g : Game) : Seat := g.dealer

def nonDealer (g : Game) : Seat := g.dealer.other

def phaseTag (g : Game) : Nat := g.phase.tag

/-! ## Deal helpers -/

/-- Split a dealt-cards list into adjacent pairs: the first component holds
positions `0, 2, 4, ...`, the second holds `1, 3, 5, ...`. For the first 12
cards these are the non-dealer and dealer cards respectively. -/
def splitPairs : List Card → List Card × List Card
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
      let (xs, ys) := splitPairs rest
      (a :: xs, b :: ys)

/-- Stable insertion sort of a hand, using the canonical card index order. -/
def sortCards : List Card → List Card
  | [] => []
  | c :: cs => insertSorted c (sortCards cs)

def firstDuplicate : List Card → Option Card
  | [] => none
  | c :: cs => if c ∈ cs then some c else firstDuplicate cs

def validatePermutation (perm : List Card) : Option DealError :=
  if perm.length ≠ deckLen then some (.wrongDeckSize perm.length)
  else
    match firstDuplicate perm with
    | some c => some (.duplicateCard c)
    | none => none

/-- Shared state used before the first deal. -/
def fromConfig (config : Config) : Game :=
  { config := config
    seed := config.seed
    handNumber := 0
    phase := .handComplete
    showStage := none
    dealer := config.firstDealer
    currentPlayer := none
    scores := (0, 0)
    hands := ([], [])
    keptHands := ([], [])
    discarded := (false, false)
    crib := []
    starter := defaultCard
    runningCount := 0
    roundStart := 0
    roundLastPlayer := none
    goSaid := (false, false)
    pegging := []
    handResult := none }

/-- Deal from an already-validated permutation without changing score, seed,
config, or dealer; increments the one-based hand number (saturating at `u32`). -/
def dealFromPermutation (g : Game) (perm : List Card) : Game :=
  { g with
    phase := .discard
    showStage := none
    currentPlayer := some g.dealer.other
    hands :=
      let first12 := perm.take 12
      let pairs := splitPairs first12
      let nonDealerHand := sortCards pairs.1
      let dealerHand := sortCards pairs.2
      if g.dealer = .zero then (dealerHand, nonDealerHand)
      else (nonDealerHand, dealerHand)
    keptHands := ([], [])
    discarded := (false, false)
    crib := []
    starter := perm.getD starterIndex defaultCard
    runningCount := 0
    roundStart := 0
    roundLastPlayer := none
    goSaid := (false, false)
    pegging := []
    handResult := none
    handNumber := satIncrU32 g.handNumber }

def dealSeeded (g : Game) (seed : UInt64) : Game :=
  dealFromPermutation { g with seed := seed } (shuffledPermutation seed)

def normalizeConfig (c : Config) : Config :=
  if c.winningScore = 0 then { c with winningScore := 1 } else c

def new (config : Config) : Game :=
  let config := normalizeConfig config
  dealSeeded (fromConfig config) config.seed

def newWithPermutation (config : Config) (perm : List Card) :
    Except DealError Game :=
  match validatePermutation perm with
  | some e => .error e
  | none =>
      let config := normalizeConfig config
      .ok (dealFromPermutation (fromConfig config) perm)

def fromPermutation (config : Config) (perm : List Card) :
    Except DealError Game :=
  newWithPermutation config perm

def fromDeck (config : Config) (perm : List Card) : Except DealError Game :=
  newWithPermutation config perm

def startNextHand (g : Game) (seed : UInt64) : Except IllegalMove Game :=
  if g.winner.isSome then .error .matchOver
  else if g.phase ≠ .handComplete then .error (.handInProgress g.phase)
  else .ok (dealSeeded { g with dealer := g.dealer.other } seed)

def startNextHandWithPermutation (g : Game) (perm : List Card) :
    Except DealError Game :=
  if g.winner.isSome then .error .matchOver
  else if g.phase ≠ .handComplete then .error (.handInProgress g.phase)
  else
    match validatePermutation perm with
    | some e => .error e
    | none => .ok (dealFromPermutation { g with dealer := g.dealer.other } perm)

def dealWithPermutation (g : Game) (perm : List Card) : Except DealError Game :=
  if g.winner.isSome then .error .matchOver
  else
    match validatePermutation perm with
    | some e => .error e
    | none => .ok (dealFromPermutation g perm)

/-! ## Legal moves -/

def discardPairsFrom (cards : List Card) : List Action :=
  match cards with
  | [] => []
  | a :: rest =>
      rest.map (fun b => Action.discard a b) ++ discardPairsFrom rest

def legalMovesFor (g : Game) (seat : Seat) : List Action :=
  if g.winner.isSome then []
  else if g.currentPlayer ≠ some seat then []
  else
    match g.phase with
    | .discard => discardPairsFrom (g.hand seat)
    | .pegging =>
        let plays := (g.hand seat).filter
          (fun c => decide (g.runningCount + cardValue c ≤ 31))
          |>.map Action.playCard
        if plays.isEmpty then [.go] else plays
    | .show => [.countNext]
    | .handComplete => []

def legalMoves (g : Game) : List Action :=
  match g.currentPlayer with
  | none => []
  | some seat => g.legalMovesFor seat

/-! ## Pegging score helpers -/

def trailingSameRank (rank : Nat) : List PegPlay → Nat
  | [] => 0
  | p :: ps =>
      if cardRankCanonical p.card = rank then
        1 + trailingSameRank rank ps
      else 0

def peggingPairPoints (round : List PegPlay) : Nat :=
  match round.reverse with
  | [] => 0
  | last :: rest =>
      let count := trailingSameRank (cardRankCanonical last.card) (last :: rest)
      if count ≥ 2 then count * (count - 1) else 0

def rankSeenCheck : Nat → Nat → Nat → List Nat → Option (Nat × Nat)
  | _, _, _, [] => none
  | seen, mn, mx, r :: rs =>
      if (seen / (2 ^ r)) % 2 = 1 then none
      else rankSeenCheck (seen + 2 ^ r) (min mn r) (max mx r) rs

def rankSuffixCheck (seen : Nat) : List Nat → Option (Nat × Nat × Nat)
  | [] => some (seen, 13, 0)
  | r :: rs =>
      if (seen / (2 ^ r)) % 2 = 1 then none
      else
        match rankSuffixCheck (seen + 2 ^ r) rs with
        | none => none
        | some (s, mn, mx) => some (s, min mn r, max mx r)

def isRunSuffix (tail : List PegPlay) : Bool :=
  let ranks := tail.map (fun p => runRankIndex p.card)
  match rankSuffixCheck 0 ranks with
  | none => false
  | some (_, mn, mx) => mx - mn + 1 = ranks.length

def runSearch (round : List PegPlay) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      if n + 1 < 3 then 0
      else if isRunSuffix (round.drop (round.length - (n + 1))) then n + 1
      else runSearch round n

def peggingRunPoints (round : List PegPlay) : Nat :=
  runSearch round round.length

/-! ## Outcomes and transitions -/

structure Outcome where
  points : Nat × Nat
  revealedStarter : Option Card
  countedStage : Option ShowStage
  handResult : Option HandResult
  deriving DecidableEq, BEq, Repr, Inhabited

def Outcome.empty : Outcome :=
  { points := (0, 0), revealedStarter := none, countedStage := none, handResult := none }

def replaceLast {α : Type} : List α → α → List α
  | [], _ => []
  | [_], v => [v]
  | x :: xs, v => x :: replaceLast xs v

def mapLast {α : Type} (f : α → α) : List α → List α
  | [] => []
  | [x] => [f x]
  | x :: xs => x :: mapLast f xs

structure PegSums where
  points : Nat × Nat
  fifteens : Nat × Nat
  thirtyOnes : Nat × Nat
  pairs : Nat × Nat
  runs : Nat × Nat
  lastCard : Nat × Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def sumPegging (pegging : List PegPlay) : PegSums :=
  pegging.foldl
    (fun acc p =>
      let s := p.player
      { points := pairSet acc.points s (pairGet acc.points s + p.points)
        fifteens := if p.fifteen then
            pairSet acc.fifteens s (pairGet acc.fifteens s + 2)
          else acc.fifteens
        thirtyOnes := if p.thirtyOne then
            pairSet acc.thirtyOnes s (pairGet acc.thirtyOnes s + 2)
          else acc.thirtyOnes
        pairs := pairSet acc.pairs s (pairGet acc.pairs s + p.pairs)
        runs := pairSet acc.runs s (pairGet acc.runs s + p.runs)
        lastCard := pairSet acc.lastCard s (pairGet acc.lastCard s + p.lastCard) })
    { points := (0, 0), fifteens := (0, 0), thirtyOnes := (0, 0)
      pairs := (0, 0), runs := (0, 0), lastCard := (0, 0) }

def buildHandResult (g : Game) (stagesCounted : Nat) : HandResult :=
  let dealer := g.dealer
  let nonDealer := dealer.other
  let heels := if isHeels g.starter then 2 else 0
  let sums := sumPegging g.pegging
  let ndScore :=
    if stagesCounted ≥ 1 then
      scoreHeld (g.keptHand nonDealer) g.starter false
    else HandScore.zero
  let dScore :=
    if stagesCounted ≥ 2 then
      scoreHeld (g.keptHand dealer) g.starter false
    else HandScore.zero
  let handScores : HandScore × HandScore :=
    pairSet (pairSet (HandScore.zero, HandScore.zero) nonDealer ndScore) dealer dScore
  let cribScore :=
    if stagesCounted ≥ 3 then scoreHeld g.crib g.starter true else HandScore.zero
  let peggingPoints := sums.points
  let basePoints : Nat × Nat :=
    pairSet (pairSet (0, 0) dealer heels) nonDealer 0
  -- Add heels to dealer, pegging to both, hand scores to both, crib to dealer.
  let withPeg (s : Seat) (p : Nat × Nat) : Nat × Nat :=
    pairSet p s (pairGet p s + pairGet peggingPoints s)
  let p1 := withPeg .zero (withPeg .one basePoints)
  let withHand (s : Seat) (p : Nat × Nat) : Nat × Nat :=
    pairSet p s (pairGet p s + (pairGet handScores s).total)
  let p2 := withHand .zero (withHand .one p1)
  let p3 := pairSet p2 dealer (pairGet p2 dealer + cribScore.total)
  let winner := g.winner
  { dealer := dealer
    starter := g.starter
    heels := heels
    peggingPoints := peggingPoints
    peggingFifteens := sums.fifteens
    peggingThirtyOnes := sums.thirtyOnes
    peggingPairs := sums.pairs
    peggingRuns := sums.runs
    peggingLastCard := sums.lastCard
    handScores := handScores
    cribScore := cribScore
    cribOwner := dealer
    pointsThisHand := p3
    finalScores := g.scores
    winner := winner
    gameOver := winner.isSome
    stagesCounted := stagesCounted }

def finishHandNow (g : Game) (stagesCounted : Nat) (points : Nat × Nat) :
    Game × Outcome :=
  let result := g.buildHandResult stagesCounted
  let g' :=
    { g with
      phase := .handComplete
      showStage := none
      currentPlayer := none
      handResult := some result }
  (g', { points := points
         revealedStarter := none
         countedStage := none
         handResult := some result })

def beginShow (g : Game) : Game :=
  { g with
    phase := .show
    showStage := some .nonDealerHand
    currentPlayer := some g.dealer.other
    runningCount := 0
    roundStart := g.pegging.length
    roundLastPlayer := none
    goSaid := (false, false) }

def resetCount (g : Game) (leader : Seat) : Game :=
  let next := if (g.hand leader).isEmpty then leader.other else leader
  { g with
    runningCount := 0
    roundStart := g.pegging.length
    roundLastPlayer := none
    goSaid := (false, false)
    currentPlayer := some next }

def discard (g : Game) (actor : Seat) (first second : Card) :
    Except IllegalMove (Game × Outcome) :=
  let hand := g.hand actor
  if first = second then
    .error (.cannotDiscardSameCard actor first)
  else if !(hand.contains first) then
    .error (.cardNotInHand actor first)
  else if !(hand.contains second) then
    .error (.cardNotInHand actor second)
  else
    let hand' := listRemove second (listRemove first hand)
    let crib' := insertSorted second (insertSorted first g.crib)
    let g1 :=
      { g with
        hands := pairSet g.hands actor hand'
        crib := crib'
        discarded := pairSet g.discarded actor true
        keptHands := pairSet g.keptHands actor hand' }
    let other := actor.other
    if pairGet g1.discarded other = false then
      .ok ({ g1 with currentPlayer := some other }, Outcome.empty)
    else
      let starter := g1.starter
      let g2 := { g1 with phase := .pegging, currentPlayer := some g1.dealer.other }
      if isHeels starter then
        let dealer := g1.dealer
        let g3 :=
          { g2 with
            scores := pairSet g2.scores dealer
              (satU16 (pairGet g2.scores dealer + 2)) }
        let points := pairSet (0, 0) dealer 2
        if g3.winner.isSome then
          let (g4, out) := g3.finishHandNow 0 points
          .ok (g4, { out with revealedStarter := some starter })
        else
          .ok (g3, { points := points
                     revealedStarter := some starter
                     countedStage := none
                     handResult := none })
      else
        .ok (g2, { points := (0, 0)
                   revealedStarter := some starter
                   countedStage := none
                   handResult := none })

def playCard (g : Game) (actor : Seat) (card : Card) :
    Except IllegalMove (Game × Outcome) :=
  let actorHand := g.hand actor
  if !(actorHand.contains card) then
    .error (.cardNotInHand actor card)
  else
    let value := cardValue card
    if g.runningCount + value > 31 then
      .error (.exceedsThirtyOne card g.runningCount)
    else
      let other := actor.other
      let hand1 := pairSet g.hands actor (listRemove card actorHand)
      let count1 := g.runningCount + value
      let newPlay : PegPlay :=
        { player := actor, card := card, count := count1, fifteen := false
          thirtyOne := false, pairs := 0, runs := 0, lastCard := 0, points := 0 }
      let pegging1 := g.pegging ++ [newPlay]
      let round := pegging1.drop g.roundStart
      let pairs := peggingPairPoints round
      let runs := peggingRunPoints round
      let fifteen := count1 = 15
      let thirtyOne := count1 = 31
      let actorHasCards := !(pairGet hand1 actor).isEmpty
      let otherHasCards := !(pairGet hand1 other).isEmpty
      let bothEmpty := !actorHasCards && !otherHasCards
      let otherSaidGo := pairGet g.goSaid other
      let countEnds := thirtyOne || bothEmpty || (otherSaidGo && !actorHasCards)
      let lastCard := if !thirtyOne && countEnds then 1 else 0
      let points :=
        (if fifteen then 2 else 0) + (if thirtyOne then 2 else 0) + pairs + runs + lastCard
      let updatedPlay :=
        { newPlay with
          fifteen := fifteen, thirtyOne := thirtyOne, pairs := pairs, runs := runs
          lastCard := lastCard, points := points }
      let pegging2 := replaceLast pegging1 updatedPlay
      let g1 :=
        { g with
          hands := hand1
          runningCount := count1
          roundLastPlayer := some actor
          pegging := pegging2 }
      let actorPoints := pairSet (0, 0) actor points
      let g2 :=
        { g1 with
          scores := pairSet g1.scores actor
            (satU16 (pairGet g1.scores actor + points)) }
      if g2.winner.isSome then
        .ok (g2.finishHandNow 0 actorPoints)
      else if countEnds then
        if bothEmpty then
          .ok (g2.beginShow, { Outcome.empty with points := actorPoints })
        else
          .ok (g2.resetCount actor, { Outcome.empty with points := actorPoints })
      else
        let next := if otherHasCards && !otherSaidGo then other else actor
        .ok ({ g2 with currentPlayer := some next },
             { Outcome.empty with points := actorPoints })

def markLastCard (p : PegPlay) : PegPlay :=
  if p.lastCard = 0 && !p.thirtyOne then
    { p with lastCard := 1, points := min (p.points + 1) 255 }
  else p

def go (g : Game) (actor : Seat) : Except IllegalMove (Game × Outcome) :=
  let hand := g.hand actor
  if hand.any (fun c => decide (g.runningCount + cardValue c ≤ 31)) then
    .error (.mustPlay actor)
  else
    let other := actor.other
    let otherHand := g.hand other
    let go1 := pairSet g.goSaid actor true
    let g1 := { g with goSaid := go1 }
    let otherBlocked := pairGet go1 other || otherHand.isEmpty
    if !otherBlocked then
      .ok ({ g1 with currentPlayer := some other }, Outcome.empty)
    else
      let lastPlayer := g.roundLastPlayer
      let (g2, points) :=
        match lastPlayer with
        | none => (g1, (0, 0))
        | some last =>
            let pegging' := mapLast markLastCard g1.pegging
            let gScore :=
              { g1 with
                pegging := pegging'
                scores := pairSet g1.scores last
                  (satU16 (pairGet g1.scores last + 1)) }
            (gScore, pairSet (0, 0) last 1)
      if g2.winner.isSome then
        .ok (g2.finishHandNow 0 points)
      else
        let gReset :=
          { g2 with
            runningCount := 0
            goSaid := (false, false)
            roundLastPlayer := none
            roundStart := g2.pegging.length }
        if (gReset.hand .zero).isEmpty && (gReset.hand .one).isEmpty then
          .ok (gReset.beginShow, { Outcome.empty with points := points })
        else
          let leader :=
            match lastPlayer with
            | some last =>
                if !(gReset.hand last).isEmpty then last
                else if !(gReset.hand actor).isEmpty then actor
                else other
            | none =>
                if !(gReset.hand actor).isEmpty then actor else other
          .ok ({ gReset with currentPlayer := some leader },
               { Outcome.empty with points := points })

def countNext (g : Game) (_actor : Seat) : Except IllegalMove (Game × Outcome) :=
  match g.showStage with
  | none => .error (.actionNotAllowed g.phase .countNext)
  | some stage =>
      let dealer := g.dealer
      let (owner, stageIndex, isCrib) :=
        match stage with
        | .nonDealerHand => (dealer.other, 1, false)
        | .dealerHand => (dealer, 2, false)
        | .crib => (dealer, 3, true)
      let score :=
        if isCrib then scoreHeld g.crib g.starter true
        else scoreHeld (g.keptHand owner) g.starter false
      let scored := score.total
      let g1 :=
        { g with
          scores := pairSet g.scores owner
            (satU16 (pairGet g.scores owner + scored)) }
      let points := pairSet (0, 0) owner scored
      if g1.winner.isSome || stage = .crib then
        let result := g1.buildHandResult stageIndex
        let g2 :=
          { g1 with
            phase := .handComplete
            showStage := none
            currentPlayer := none
            handResult := some result }
        .ok (g2, { points := points
                   revealedStarter := none
                   countedStage := some stage
                   handResult := some result })
      else
        let nextStage :=
          match stage with
          | .nonDealerHand => ShowStage.dealerHand
          | _ => ShowStage.crib
        .ok ({ g1 with showStage := some nextStage, currentPlayer := some dealer },
             { points := points
               revealedStarter := none
               countedStage := some stage
               handResult := none })

def applyForCurrent (g : Game) (actor : Seat) (action : Action) :
    Except IllegalMove (Game × Event) :=
  let phaseBefore := g.phase
  let result : Except IllegalMove (Game × Outcome) :=
    match phaseBefore with
    | .discard =>
        match action with
        | .discard a b => g.discard actor a b
        | other => .error (.actionNotAllowed phaseBefore other)
    | .pegging =>
        match action with
        | .playCard c => g.playCard actor c
        | .go => g.go actor
        | other => .error (.actionNotAllowed phaseBefore other)
    | .show =>
        match action with
        | .countNext => g.countNext actor
        | other => .error (.actionNotAllowed phaseBefore other)
    | .handComplete => .error .handComplete
  match result with
  | .error e => .error e
  | .ok (g', out) =>
      .ok (g', { actor := actor
                 action := action
                 phaseBefore := phaseBefore
                 phaseAfter := g'.phase
                 points := out.points
                 revealedStarter := out.revealedStarter
                 countedStage := out.countedStage
                 handResult := out.handResult
                 matchOver := g'.winner.isSome })

def apply (g : Game) (action : Action) : Except IllegalMove (Game × Event) :=
  if g.winner.isSome then .error .matchOver
  else if g.phase = .handComplete then .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some seat => g.applyForCurrent seat action

def applyAs (g : Game) (seat : Seat) (action : Action) :
    Except IllegalMove (Game × Event) :=
  if g.winner.isSome then .error .matchOver
  else if g.phase = .handComplete then .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some current =>
        if seat ≠ current then .error (.notYourTurn current seat)
        else g.applyForCurrent seat action

/-- State-transformer wrapper: on rejection the original state is returned
along with the rejection, making rejection immutability explicit. -/
def applyWithState (g : Game) (action : Action) :
    Game × Except IllegalMove Event :=
  match g.apply action with
  | .ok (g', e) => (g', .ok e)
  | .error e => (g, .error e)

end Game

end LdltCribbage
