import Std
import LdltHearts.Basic
import LdltHearts.Rng

/-!
# `ldlt-hearts` state machine

Executable transcription of the deterministic Hearts engine in
`crates/ldlt-hearts/src/game.rs`, `state.rs`, and `rules.rs`.
-/

namespace LdltHearts

abbrev Scores := Seat → Nat
abbrev PerSeatCards := Seat → List Card
abbrev Hands := Seat → Hand

structure TrickPlay where
  player : Seat
  card : Card
  deriving DecidableEq, BEq, Repr, Inhabited

structure Trick where
  plays : List TrickPlay
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Trick

def empty : Trick := { plays := [] }

def len (t : Trick) : Nat := t.plays.length

def isEmpty (t : Trick) : Bool := t.plays.isEmpty

def first? (t : Trick) : Option TrickPlay := t.plays.head?

def push (t : Trick) (p : TrickPlay) : Trick :=
  if t.plays.length < 4 then { plays := t.plays ++ [p] } else t

end Trick

structure TrickRecord where
  leader : Seat
  winner : Seat
  ledSuit : Suit
  points : Nat
  plays : List TrickPlay
  deriving DecidableEq, BEq, Repr, Inhabited

structure PassedCards where
  bySeat : PerSeatCards

namespace PassedCards

def cardsFor (p : PassedCards) (s : Seat) : List Card := p.bySeat s

end PassedCards

structure HandResult where
  handNumber : Nat
  pointsTaken : Scores
  scoreDeltas : Scores
  shooter : Option Seat
  scores : Scores
  matchOver : Bool
  winner : Option Seat

structure Outcome where
  trickWinner : Option Seat := none
  trickPoints : Option Nat := none
  handResult : Option HandResult := none

namespace Outcome

def none : Outcome := {}

end Outcome

structure Event where
  actor : Seat
  action : Action
  phaseBefore : Phase
  phaseAfter : Phase
  trickWinner : Option Seat
  trickPoints : Option Nat
  handResult : Option HandResult
  matchOver : Bool
  winner : Option Seat

structure Game where
  config : Config
  seed : Nat
  handNumber : Nat
  phase : Phase
  dealer : Seat
  leader : Option Seat
  currentPlayer : Option Seat
  passDirection : PassDirection
  heartsBroken : Bool
  scores : Scores
  tricksWon : Scores
  pointsTaken : Scores
  hands : Hands
  pendingPasses : PerSeatCards
  passSubmitted : Seat → Bool
  passedCards : Option PassedCards
  currentTrick : Trick
  trickHistory : List TrickRecord
  handResult : Option HandResult

def zeroScores : Scores := fun _ => 0

def emptyHands : Hands := fun _ => Hand.empty

def emptyPending : PerSeatCards := fun _ => []

def falseBySeat : Seat → Bool := fun _ => false

def setSeat {α : Type} (f : Seat → α) (s : Seat) (v : α) : Seat → α :=
  fun t => if t = s then v else f t

@[simp] theorem setSeat_same {α : Type} (f : Seat → α) (s : Seat) (v : α) :
    setSeat f s v s = v := by
  unfold setSeat
  simp

theorem setSeat_other {α : Type} (f : Seat → α) (s t : Seat) (v : α) (h : t ≠ s) :
    setSeat f s v t = f t := by
  unfold setSeat
  simp [h]

def saturatingAddU8 (a b : Nat) : Nat := min 255 (a + b)

def saturatingAddU16 (a b : Nat) : Nat := min 65535 (a + b)

def Seat.mod4 (i : Nat) : Seat :=
  match i % 4 with
  | 0 => .zero
  | 1 => .one
  | 2 => .two
  | _ => .three

def lowestScoreSeatStep (scores : Scores) (idx best : Seat) : Seat :=
  if scores idx < scores best then idx else best

def lowestScoreSeat (scores : Scores) : Seat :=
  let b1 := lowestScoreSeatStep scores .one .zero
  let b2 := lowestScoreSeatStep scores .two b1
  lowestScoreSeatStep scores .three b2

def scoreReached (winningScore : Nat) (scores : Scores) : Bool :=
  Seat.all.any (fun s => scores s ≥ winningScore)

def PassDirection.upstreamSeat : PassDirection → Seat → Option Seat
  | .left, t => some t.previous
  | .right, t => some t.next
  | .across, t => some t.across
  | .hold, _ => none

def insertCardsHand (h : Hand) (cards : List Card) : Hand :=
  cards.foldl (fun acc card => acc.insertSorted card) h

def passDestHand (direction : PassDirection) (old : Hands) (bySeat : PerSeatCards)
    (dest : Seat) : Hand :=
  let base := (old dest).removeCards (bySeat dest)
  match direction.upstreamSeat dest with
  | none => base
  | some src => insertCardsHand base (bySeat src)

namespace Game

def hand (g : Game) (s : Seat) : Hand := g.hands s

def score (g : Game) (s : Seat) : Nat := g.scores s

def handLen (g : Game) (s : Seat) : Nat := (g.hands s).len

def pendingPass (g : Game) (s : Seat) : Option (List Card) :=
  if g.phase != .passing || !(g.passSubmitted s) then none
  else some (g.pendingPasses s)

def passedFor (g : Game) (s : Seat) : Option (List Card) :=
  match g.passedCards with
  | none => none
  | some p => some (p.cardsFor s)

def isMatchOver (g : Game) : Bool :=
  if g.phase != .handComplete then false
  else
    let reachedScore := scoreReached g.config.winningScore g.scores
    let reachedLimit := g.config.maxHands != 0 && g.handNumber ≥ g.config.maxHands
    reachedScore || reachedLimit

def winner (g : Game) : Option Seat :=
  if g.isMatchOver then some (lowestScoreSeat g.scores) else none

def passDirectionForHand (g : Game) (handNumber : Nat) : PassDirection :=
  if !g.config.passingEnabled then .hold
  else
    let steps := (handNumber - 1) % 4
    let rec advance (d : PassDirection) : Nat → PassDirection
      | 0 => d
      | k + 1 => advance d.next k
    advance g.config.firstPassDirection steps

def fromConfig (config : Config) : Game :=
  let cfg := if config.winningScore == 0 then { config with winningScore := 1 } else config
  { config := cfg
    seed := cfg.seed
    handNumber := 0
    phase := .handComplete
    dealer := cfg.dealer
    leader := none
    currentPlayer := none
    passDirection := .hold
    heartsBroken := false
    scores := zeroScores
    tricksWon := zeroScores
    pointsTaken := zeroScores
    hands := emptyHands
    pendingPasses := emptyPending
    passSubmitted := falseBySeat
    passedCards := none
    currentTrick := Trick.empty
    trickHistory := []
    handResult := none }

def dealHandsLoop (idx : Nat) (hands : Hands) : List Card → Hands
  | [] => hands
  | card :: rest =>
      let seat := Seat.mod4 idx
      let h := (hands seat).insertSorted card
      dealHandsLoop (idx + 1) (setSeat hands seat h) rest

def dealFromPermutation (g : Game) (permutation : List Card) : Game :=
  let handNumber := g.handNumber + 1
  let passDirection := g.passDirectionForHand handNumber
  let hands := dealHandsLoop 0 emptyHands permutation
  let leader := g.dealer.next
  { g with
      handNumber := handNumber
      passDirection := passDirection
      heartsBroken := false
      tricksWon := zeroScores
      pointsTaken := zeroScores
      hands := hands
      pendingPasses := emptyPending
      passSubmitted := falseBySeat
      passedCards := none
      currentTrick := Trick.empty
      trickHistory := []
      handResult := none
      leader := some leader
      currentPlayer := some leader
      phase := if passDirection == .hold then .playing else .passing }

def dealSeeded (g : Game) (seed : Nat) : Game :=
  let g1 := { g with seed := seed }
  g1.dealFromPermutation (shuffledPermutation seed)

def new (config : Config) : Game :=
  let g := fromConfig config
  g.dealSeeded config.seed

def findDuplicateAux (seen : List Card) : List Card → Option Card
  | [] => none
  | c :: cs => if seen.contains c then some c else findDuplicateAux (c :: seen) cs

def findDuplicate (cards : List Card) : Option Card :=
  findDuplicateAux [] cards

def validatePermutationList (cards : List Card) : Except DealError Unit :=
  if cards.length != 52 then .error (.wrongCardCount cards.length)
  else
    match findDuplicate cards with
    | some c => .error (.duplicateCard c)
    | none => .ok ()

def newWithPermutation (config : Config) (permutation : List Card) : Except DealError Game :=
  match validatePermutationList permutation with
  | .error e => .error e
  | .ok _ =>
      let g := fromConfig config
      .ok (g.dealFromPermutation permutation)

def fromPermutation (config : Config) (permutation : List Card) : Except DealError Game :=
  newWithPermutation config permutation

def fromDeck (config : Config) (deck : List Card) : Except DealError Game :=
  if deck.length != 52 then .error (.wrongCardCount deck.length)
  else
    match findDuplicate deck with
    | some c => .error (.duplicateCard c)
    | none =>
        let g := fromConfig config
        .ok (g.dealFromPermutation deck)

def startNextHand (g : Game) (seed : Nat) : Except IllegalMove Game :=
  if g.isMatchOver then .error .matchOver
  else if g.phase != .handComplete then .error .handInProgress
  else
    let g1 := { g with dealer := g.dealer.next }
    .ok (g1.dealSeeded seed)

def startNextHandWithPermutation (g : Game) (permutation : List Card) : Except DealError Game :=
  if g.isMatchOver then .error .matchOver
  else if g.phase != .handComplete then .error .handInProgress
  else
    match validatePermutationList permutation with
    | .error e => .error e
    | .ok _ =>
        let g1 := { g with dealer := g.dealer.next }
        .ok (g1.dealFromPermutation permutation)

def dealWithPermutation (g : Game) (permutation : List Card) : Except DealError Game :=
  if g.isMatchOver then .error .matchOver
  else
    match validatePermutationList permutation with
    | .error e => .error e
    | .ok _ => .ok (g.dealFromPermutation permutation)

def dealWithDeck (g : Game) (deck : List Card) : Except DealError Game :=
  if g.isMatchOver then .error .matchOver
  else if deck.length != 52 then .error (.wrongCardCount deck.length)
  else
    match findDuplicate deck with
    | some c => .error (.duplicateCard c)
    | none => .ok (g.dealFromPermutation deck)

def hasNonPointCard (hand : Hand) : Bool :=
  hand.cards.any (fun c => !isPointCard c)

def hasNonHeart (hand : Hand) : Bool :=
  hand.cards.any (fun c => cardSuit c != .hearts)

def hasSuit (hand : Hand) (suit : Suit) : Bool :=
  hand.cards.any (fun c => cardSuit c == suit)

/-- Exact validation order of Rust `Game::validate_play`. -/
def validatePlay (g : Game) (actor : Seat) (card : Card) : Option IllegalMove :=
  let hand := g.hand actor
  let firstTrick := g.trickHistory.isEmpty
  match g.currentTrick.first? with
  | some leading =>
      let ledSuit := cardSuit leading.card
      if hasSuit hand ledSuit then
        if cardSuit card != ledSuit then
          some (.mustFollowSuit actor card ledSuit)
        else none
      else if firstTrick && isPointCard card && hasNonPointCard hand then
        some (.firstTrickPointCard actor card)
      else none
  | none =>
      let heartsBlocked :=
        if cardSuit card == .hearts && !g.heartsBroken then
          if hasNonHeart hand then some (.heartsNotBroken actor card) else none
        else none
      match heartsBlocked with
      | some e => some e
      | none =>
          if firstTrick && isPointCard card && hasNonPointCard hand then
            some (.firstTrickPointCard actor card)
          else none

def passCombos (cards : List Card) : List Action :=
  let n := cards.length
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      if i < j then
        (List.range n).flatMap fun k =>
          if j < k then
            [.pass (cards.getD i default) (cards.getD j default) (cards.getD k default)]
          else []
      else []

def legalMovesFor (g : Game) (seat : Seat) : List Action :=
  if g.isMatchOver || g.currentPlayer != some seat then []
  else
    match g.phase with
    | .passing => passCombos (g.hand seat).cards
    | .playing =>
        ((g.hand seat).cards.filter (fun card => (validatePlay g seat card).isNone)).map
          Action.playCard
    | .handComplete => []

def legalMoves (g : Game) : List Action :=
  match g.currentPlayer with
  | some seat => g.legalMovesFor seat
  | none => []

def betterPlay (ledSuit : Suit) (win p : TrickPlay) : TrickPlay :=
  if (cardSuit p.card == ledSuit && decide (cardRank p.card > cardRank win.card)) = true
  then p else win

def trickWinnerAux (ledSuit : Suit) (win : TrickPlay) : List TrickPlay → TrickPlay
  | [] => win
  | p :: ps => trickWinnerAux ledSuit (betterPlay ledSuit win p) ps

def trickWinner (plays : List TrickPlay) : Seat :=
  match plays with
  | [] => .zero
  | p :: ps => (trickWinnerAux (cardSuit p.card) p ps).player

def trickPoints (plays : List TrickPlay) : Nat :=
  (plays.map (fun p => pointsForCard p.card)).sum

def findShooter (points : Scores) : Option Seat :=
  if points .zero == 26 then some .zero
  else if points .one == 26 then some .one
  else if points .two == 26 then some .two
  else if points .three == 26 then some .three
  else none

def scoreHand (g : Game) : Game × HandResult :=
  let shooter := findShooter g.pointsTaken
  let deltas : Scores :=
    match shooter with
    | some shoot => match g.config.moonRule with
        | .addToOpponents => fun s => if s = shoot then 0 else 26
        | .addToShooter => fun s => if s = shoot then 26 else 0
    | none => fun s => g.pointsTaken s
  let scores' : Scores := fun s => saturatingAddU16 (g.scores s) (deltas s)
  let g1 := { g with scores := scores' }
  let matchOver := g1.isMatchOver
  let winner := if matchOver then some (lowestScoreSeat scores') else none
  (g1,
    { handNumber := g.handNumber
      pointsTaken := g.pointsTaken
      scoreDeltas := deltas
      shooter := shooter
      scores := scores'
      matchOver := matchOver
      winner := winner })

def passCards (g : Game) (actor : Seat) (a b c : Card) : Except IllegalMove Game :=
  if a = b || a = c then .error (.duplicatePassCard actor a)
  else if b = c then .error (.duplicatePassCard actor b)
  else
    let hand := g.hand actor
    if !hand.contains a then .error (.cardNotInHand actor a)
    else if !hand.contains b then .error (.cardNotInHand actor b)
    else if !hand.contains c then .error (.cardNotInHand actor c)
    else
      let sorted := sortCards3 a b c
      let g1 :=
        { g with
            pendingPasses := setSeat g.pendingPasses actor sorted
            passSubmitted := setSeat g.passSubmitted actor true }
      let allSubmitted := Seat.all.all (fun s => g1.passSubmitted s)
      if allSubmitted then
        let bySeat : PerSeatCards := fun s => g1.pendingPasses s
        let passed : PassedCards := { bySeat := bySeat }
        let newHands : Hands := fun dest =>
          passDestHand g1.passDirection g1.hands bySeat dest
        let leader := g1.leader.getD g1.dealer.next
        .ok
          { g1 with
              hands := newHands
              passedCards := some passed
              pendingPasses := emptyPending
              leader := some leader
              currentPlayer := some leader
              phase := .playing }
      else
        .ok { g1 with currentPlayer := some actor.next }

def playCardPre (g : Game) (actor : Seat) (card : Card) : Game :=
  { g with
      hands := setSeat g.hands actor ((g.hand actor).remove card)
      currentTrick := g.currentTrick.push { player := actor, card := card }
      heartsBroken := g.heartsBroken || (cardSuit card == .hearts) }

def trickRecordFor (g : Game) : TrickRecord :=
  let plays := g.currentTrick.plays
  { leader := g.leader.getD .zero
    winner := trickWinner plays
    ledSuit :=
      match plays with
      | [] => .clubs
      | p :: _ => cardSuit p.card
    points := trickPoints plays
    plays := plays }

def finishTrickBase (g1 : Game) : Game :=
  let record := trickRecordFor g1
  let winner := trickWinner g1.currentTrick.plays
  let points := trickPoints g1.currentTrick.plays
  { g1 with
      tricksWon := setSeat g1.tricksWon winner
        (saturatingAddU8 (g1.tricksWon winner) 1)
      pointsTaken := setSeat g1.pointsTaken winner
        (saturatingAddU8 (g1.pointsTaken winner) points)
      trickHistory :=
        if g1.trickHistory.length < 13 then g1.trickHistory ++ [record]
        else g1.trickHistory
      currentTrick := Trick.empty
      leader := some winner }

def finishTrick (g1 : Game) : Game × Outcome :=
  let g2 := finishTrickBase g1
  let winner := trickWinner g1.currentTrick.plays
  let points := trickPoints g1.currentTrick.plays
  if (g2.trickHistory.length == 13) then
    let g3 := { g2 with phase := .handComplete, currentPlayer := none }
    let (gScored, result) := scoreHand g3
    let g4 := { gScored with handResult := some result }
    (g4,
      { trickWinner := some winner
        trickPoints := some points
        handResult := some result })
  else
    ({ g2 with currentPlayer := some winner },
      { trickWinner := some winner
        trickPoints := some points
        handResult := none })

def playCard (g : Game) (actor : Seat) (card : Card) : Except IllegalMove (Game × Outcome) :=
  if !(g.hand actor).contains card then
    .error (.cardNotInHand actor card)
  else
    match g.validatePlay actor card with
    | some e => .error e
    | none =>
        let g1 := playCardPre g actor card
        if g1.currentTrick.plays.length < 4 then
          .ok ({ g1 with currentPlayer := some actor.next }, Outcome.none)
        else
          .ok (finishTrick g1)

end Game

/-- Internal action dispatch after the top-level phase/turn checks. -/
def applyForCurrentRaw (g : Game) (actor : Seat) (action : Action) :
    Except IllegalMove (Game × Outcome) :=
  match g.phase with
  | .passing =>
      match action with
      | .pass a b c => (Game.passCards g actor a b c).map (fun g' => (g', Outcome.none))
      | other => .error (.actionNotAllowed .passing other)
  | .playing =>
      match action with
      | .playCard card => Game.playCard g actor card
      | other => .error (.actionNotAllowed .playing other)
  | .handComplete => .error .handComplete

def applyRaw (g : Game) (action : Action) : Except IllegalMove (Seat × Game × Outcome) :=
  if g.isMatchOver then .error .matchOver
  else if g.phase == .handComplete then .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some actor =>
        match applyForCurrentRaw g actor action with
        | .error e => .error e
        | .ok (g', outcome) => .ok (actor, g', outcome)

def applyAsRaw (g : Game) (seat : Seat) (action : Action) :
    Except IllegalMove (Seat × Game × Outcome) :=
  if g.isMatchOver then .error .matchOver
  else if g.phase == .handComplete then .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some current =>
        if seat != current then .error (.notYourTurn current seat)
        else
          match applyForCurrentRaw g current action with
          | .error e => .error e
          | .ok (g', outcome) => .ok (current, g', outcome)

def finishTransition (g : Game) (action : Action) :
    Game × Except IllegalMove Event :=
  match applyRaw g action with
  | .error e => (g, .error e)
  | .ok (actor, g', outcome) =>
      (g',
        .ok
          { actor := actor
            action := action
            phaseBefore := g.phase
            phaseAfter := g'.phase
            trickWinner := outcome.trickWinner
            trickPoints := outcome.trickPoints
            handResult := outcome.handResult
            matchOver := g'.isMatchOver
            winner := g'.winner })

def finishTransitionAs (g : Game) (seat : Seat) (action : Action) :
    Game × Except IllegalMove Event :=
  match applyAsRaw g seat action with
  | .error e => (g, .error e)
  | .ok (actor, g', outcome) =>
      (g',
        .ok
          { actor := actor
            action := action
            phaseBefore := g.phase
            phaseAfter := g'.phase
            trickWinner := outcome.trickWinner
            trickPoints := outcome.trickPoints
            handResult := outcome.handResult
            matchOver := g'.isMatchOver
            winner := g'.winner })

def apply (g : Game) (action : Action) : Except IllegalMove Event :=
  (finishTransition g action).2

def applyAs (g : Game) (seat : Seat) (action : Action) : Except IllegalMove Event :=
  (finishTransitionAs g seat action).2

end LdltHearts
