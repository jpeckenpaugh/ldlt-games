import LdltEuchre.Types
import LdltEuchre.Rules
import LdltEuchre.Rng

/-!
# Deterministic Euchre game state machine

Mirrors `crates/ldlt-euchre/src/{game,state,view}.rs`.  State is a pure value;
rejected actions return `.error` and therefore have no successor state.
-/

namespace LdltEuchre

def containsCard [DecidableEq α] (xs : List α) (x : α) : Bool :=
  xs.any (fun y => decide (y = x))

theorem containsCard_eq_true_iff [DecidableEq α] {xs : List α} {x : α} :
    containsCard xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [containsCard]
  | cons y ys ih =>
      change (decide (y = x) || containsCard ys x) = true ↔ x ∈ y :: ys
      rw [Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h

def removeFirstCard : List Card → Card → List Card
  | [], _ => []
  | x :: xs, card =>
      if x = card then xs else x :: removeFirstCard xs card

def insertSortedListAux (card : Card) : List Card → List Card
  | [] => [card]
  | y :: ys =>
      if card.index < y.index then card :: y :: ys
      else y :: insertSortedListAux card ys

def insertSortedList (xs : List Card) (card : Card) : List Card :=
  insertSortedListAux card xs

def insertSortedCard (hand : List Card) (card : Card) : List Card :=
  if containsCard hand card then hand
  else if hand.length ≥ 6 then hand
  else insertSortedList hand card

def sortCards (xs : List Card) : List Card :=
  xs.foldl (fun acc c => insertSortedList acc c) []

def pushBounded {α : Type} (limit : Nat) (xs : List α) (x : α) : List α :=
  if xs.length < limit then xs ++ [x] else xs

def satSucc8 (n : Nat) : Nat := min (n + 1) 255
def satSucc16 (n : Nat) : Nat := min (n + 1) 65535
def satSucc32 (n : Nat) : Nat := min (n + 1) 4294967295
def satAdd8 (a b : Nat) : Nat := min (a + b) 255
def satAdd16 (a b : Nat) : Nat := min (a + b) 65535

def permAt (p : Permutation) (n : Nat) : Card :=
  if h : n < 24 then p ⟨n, h⟩ else defaultCard

def handPositions (seatIndex : Nat) : List Nat :=
  [seatIndex, seatIndex + 4, seatIndex + 8, seatIndex + 12, seatIndex + 16]

def dealtHand (p : Permutation) (seatIndex : Nat) : List Card :=
  sortCards ((handPositions seatIndex).map (permAt p))

def validatePermutation (p : Permutation) : Except DealError Unit :=
  let rec go (seen : List Card) : List Card → Except DealError Unit
    | [] => .ok ()
    | c :: cs =>
        if !c.rank.isEuchreRank then
          .error (.invalidCard c)
        else if containsCard seen c then
          .error (.duplicateCard c)
        else
          go (c :: seen) cs
  go [] (permutationList p)

structure Outcome where
  trickWinner : Option Seat
  handResult : Option HandResult
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Outcome

def none : Outcome := { trickWinner := Option.none, handResult := Option.none }

end Outcome

structure Game where
  config : Config
  seed : UInt64
  handNumber : Nat
  phase : Phase
  dealer : Seat
  leader : Option Seat
  currentPlayer : Option Seat
  callingRound : Nat
  upcard : Option Card
  trump : Option Suit
  maker : Option Seat
  orderedUpBy : Option Seat
  scores : Fin 2 → Nat
  tricksWon : Fin 2 → Nat
  hands : Fin 4 → List Card
  buried : List Card
  biddingHistory : List BidRecord
  currentTrick : List TrickPlay
  trickHistory : List TrickRecord
  handResult : Option HandResult

namespace Game

def teamFin (t : Team) : Fin 2 :=
  match t with
  | .zero => ⟨0, by decide⟩
  | .one => ⟨1, by decide⟩

def score (g : Game) (team : Team) : Nat := g.scores (teamFin team)
def hand (g : Game) (seat : Seat) : List Card := g.hands seat.toFin

def setScore (g : Game) (team : Team) (value : Nat) : Game :=
  { g with scores := fun i => if i = teamFin team then value else g.scores i }

def setTricksWon (g : Game) (team : Team) (value : Nat) : Game :=
  { g with tricksWon := fun i => if i = teamFin team then value else g.tricksWon i }

def setHand (g : Game) (seat : Seat) (cards : List Card) : Game :=
  { g with hands := fun i => if i = seat.toFin then cards else g.hands i }

theorem setScore_eq (g : Game) (t : Team) (v : Nat) :
    (setScore g t v).score t = v := by
  simp [setScore, score, teamFin]

theorem setTricksWon_eq (g : Game) (t : Team) (v : Nat) :
    (setTricksWon g t v).tricksWon (teamFin t) = v := by
  simp [setTricksWon]

theorem setHand_eq (g : Game) (s : Seat) (cards : List Card) :
    (setHand g s cards).hand s = cards := by
  simp [setHand, hand]

def emptyFromConfig (raw : Config) : Game :=
  let c := Config.normalize raw
  { config := c
    seed := raw.seed
    handNumber := 0
    phase := .handComplete
    dealer := c.dealer
    leader := none
    currentPlayer := none
    callingRound := 0
    upcard := none
    trump := none
    maker := none
    orderedUpBy := none
    scores := fun _ => 0
    tricksWon := fun _ => 0
    hands := fun _ => []
    buried := []
    biddingHistory := []
    currentTrick := []
    trickHistory := []
    handResult := none }

def dealFromPermutation (g : Game) (p : Permutation) : Game :=
  let left := g.dealer.next
  { g with
    phase := .orderUp
    leader := some left
    currentPlayer := some left
    callingRound := 1
    upcard := some (permAt p 20)
    trump := none
    maker := none
    orderedUpBy := none
    tricksWon := fun _ => 0
    hands := fun i : Fin 4 => dealtHand p i.val
    buried := [permAt p 21, permAt p 22, permAt p 23]
    biddingHistory := []
    currentTrick := []
    trickHistory := []
    handResult := none
    handNumber := satSucc32 g.handNumber }

def dealSeeded (g : Game) (seed : UInt64) : Game :=
  dealFromPermutation { g with seed := seed } (shuffledPermutation seed)

def new (config : Config) : Game :=
  dealSeeded (emptyFromConfig config) config.seed

def newWithPermutation (config : Config) (p : Permutation) :
    Except DealError Game :=
  match validatePermutation p with
  | .error e => .error e
  | .ok () => .ok (dealFromPermutation (emptyFromConfig config) p)

def winningTeam (g : Game) : Option Team :=
  if g.config.winningScore ≤ g.score .zero then
    some .zero
  else if g.config.winningScore ≤ g.score .one then
    some .one
  else
    none

def isMatchOver (g : Game) : Bool := (g.winningTeam).isSome

theorem isMatchOver_iff (g : Game) :
    g.isMatchOver = true ↔
      g.config.winningScore ≤ g.score .zero ∨
        g.config.winningScore ≤ g.score .one := by
  unfold isMatchOver winningTeam
  by_cases h0 : g.config.winningScore ≤ g.score .zero
  · simp [h0]
  · by_cases h1 : g.config.winningScore ≤ g.score .one
    · simp [h0, h1]
    · simp [h0, h1]

def startNextHand (g : Game) (seed : UInt64) : Except IllegalMove Game :=
  if g.isMatchOver then
    .error .matchOver
  else
    .ok (dealSeeded { g with dealer := g.dealer.next } seed)

def startNextHandWithPermutation (g : Game) (p : Permutation) :
    Except DealError Game :=
  if g.isMatchOver then
    .error .matchOver
  else
    match validatePermutation p with
    | .error e => .error e
    | .ok () => .ok (dealFromPermutation { g with dealer := g.dealer.next } p)

def dealWithPermutation (g : Game) (p : Permutation) :
    Except DealError Game :=
  if g.isMatchOver then
    .error .matchOver
  else
    match validatePermutation p with
    | .error e => .error e
    | .ok () => .ok (dealFromPermutation g p)

/-- Effective card legality during trick play, preserving sorted hand order. -/
def legalPlayCards (trump : Option Suit) (hand : List Card)
    (trick : List TrickPlay) : List Card :=
  match trick with
  | [] => hand
  | first :: _ =>
      let led := effectiveSuit first.card trump
      let hasFollower := hand.any (fun c => decide (effectiveSuit c trump = led))
      if hasFollower then
        hand.filter (fun c => decide (effectiveSuit c trump = led))
      else
        hand

def legalMovesFor (g : Game) (seat : Seat) : List Action :=
  if g.isMatchOver then []
  else
    match g.currentPlayer with
    | none => []
    | some current =>
        if current ≠ seat then []
        else
          match g.phase with
          | .orderUp => [.pass, .orderUp]
          | .callTrump =>
              let forced := g.config.stickTheDealer && decide (seat = g.dealer)
              let base := if forced then [] else [.pass]
              let upSuit := g.upcard.map (fun c => c.suit)
              let calls := Suit.all.filterMap (fun s =>
                if upSuit = some s then none else some (.callTrump s))
              base ++ calls
          | .dealerDiscard =>
              if seat ≠ g.dealer then []
              else (g.hand seat).map Action.discard
          | .playing =>
              (legalPlayCards g.trump (g.hand seat) g.currentTrick).map Action.playCard
          | .handComplete => []

def legalMoves (g : Game) : List Action :=
  match g.currentPlayer with
  | none => []
  | some seat => g.legalMovesFor seat

def pushBid (g : Game) (r : BidRecord) : Game :=
  if g.biddingHistory.length < 8 then
    { g with biddingHistory := g.biddingHistory ++ [r] }
  else g

def addBuried (g : Game) (c : Card) : Game :=
  if g.buried.length < 4 then
    { g with buried := g.buried ++ [c] }
  else g

def pushCurrentTrick (g : Game) (p : TrickPlay) : Game :=
  if g.currentTrick.length < 4 then
    { g with currentTrick := g.currentTrick ++ [p] }
  else g

def pushTrickHistory (g : Game) (r : TrickRecord) : Game :=
  if g.trickHistory.length < 5 then
    { g with trickHistory := g.trickHistory ++ [r] }
  else g

def passOrderUp (g : Game) (actor : Seat) : Outcome × Game :=
  let g1 := pushBid g { player := actor, round := 1, action := .pass }
  if actor = g.dealer then
    (Outcome.none,
      { g1 with
        phase := .callTrump
        callingRound := 2
        currentPlayer := some g.dealer.next })
  else
    (Outcome.none, { g1 with currentPlayer := some actor.next })

def orderUp (g : Game) (actor : Seat) : Except IllegalMove (Outcome × Game) :=
  match g.upcard with
  | none => .error .noUpcard
  | some upcard =>
      let trump := upcard.suit
      let dealer := g.dealer
      let g1 :=
        { g with
          trump := some trump
          maker := some actor
          orderedUpBy := some actor
          phase := .dealerDiscard
          currentPlayer := some dealer
          hands := fun i : Fin 4 =>
            if i = dealer.toFin then insertSortedCard (g.hands i) upcard
            else g.hands i }
      let g2 := pushBid g1
        { player := actor, round := 1, action := .orderUp trump dealer }
      .ok (Outcome.none, g2)

def passCallTrump (g : Game) (actor : Seat) :
    Except IllegalMove (Outcome × Game) :=
  if g.config.stickTheDealer && decide (actor = g.dealer) then
    .error (.dealerMustCall actor)
  else
    let g1 := pushBid g { player := actor, round := 2, action := .pass }
    if actor = g.dealer then
      let out : Outcome := { trickWinner := none, handResult := some .passedOut }
      .ok (out,
        { g1 with
          phase := .handComplete
          currentPlayer := none
          handResult := some .passedOut })
    else
      .ok (Outcome.none, { g1 with currentPlayer := some actor.next })

def callTrump (g : Game) (actor : Seat) (suit : Suit) :
    Except IllegalMove (Outcome × Game) :=
  match g.upcard with
  | some c =>
      if c.suit = suit then
        .error (.cannotCallUpcardSuit suit)
      else
        let leader := g.dealer.next
        let g1 :=
          { g with
            trump := some suit
            maker := some actor
            callingRound := 2
            phase := .playing
            leader := some leader
            currentPlayer := some leader }
        let g2 := pushBid g1
          { player := actor, round := 2, action := .callTrump suit }
        .ok (Outcome.none, g2)
  | none =>
      let leader := g.dealer.next
      let g1 :=
        { g with
          trump := some suit
          maker := some actor
          callingRound := 2
          phase := .playing
          leader := some leader
          currentPlayer := some leader }
      let g2 := pushBid g1
        { player := actor, round := 2, action := .callTrump suit }
      .ok (Outcome.none, g2)

def discard (g : Game) (actor : Seat) (card : Card) :
    Except IllegalMove (Outcome × Game) :=
  if actor ≠ g.dealer then
    .error (.notYourTurn g.dealer actor)
  else if !containsCard (g.hand actor) card then
    .error (.cardNotInHand actor card)
  else
    let leader := g.dealer.next
    let g1 :=
      { g with
        hands := fun i : Fin 4 =>
          if i = actor.toFin then removeFirstCard (g.hands i) card else g.hands i }
    let g2 := addBuried g1 card
    .ok (Outcome.none,
      { g2 with
        phase := .playing
        leader := some leader
        currentPlayer := some leader })

/-- Left fold choosing the strictly strongest play, keeping the earlier play on ties. -/
def bestFold (led trump : Suit) (best : TrickPlay) : List TrickPlay → TrickPlay
  | [] => best
  | play :: rest =>
      if strengthBeats (trickStrength play.card led trump)
          (trickStrength best.card led trump) then
        bestFold led trump play rest
      else
        bestFold led trump best rest

/-- Resolve the winner of a non-empty played trick using `trick_strength`. -/
def resolveTrickPlays (trump : Suit) (plays : List TrickPlay) : Option TrickPlay :=
  match plays with
  | [] => none
  | first :: rest =>
      let led := effectiveSuit first.card (some trump)
      some (bestFold led trump first rest)

def checkFollowSuit (hand : List Card) (trick : List TrickPlay)
    (trump : Suit) (card : Card) : Except IllegalMove Unit :=
  match trick with
  | [] => .ok ()
  | first :: _ =>
      let led := effectiveSuit first.card (some trump)
      let hasFollower :=
        hand.any (fun c => decide (effectiveSuit c (some trump) = led))
      if hasFollower && decide (effectiveSuit card (some trump) ≠ led) then
        .error (.mustFollowSuit card led)
      else .ok ()

def scoreFields (makerTeam : Team) (makerTricks _defenderTricks : Nat) :
    Team × Nat × Bool × Bool :=
  if 3 ≤ makerTricks then
    let march := decide (makerTricks = 5)
    (makerTeam, if march then 2 else 1, false, march)
  else
    (makerTeam.opponent, 2, true, false)

theorem scoreFields_ge3 (makerTeam : Team) (makerTricks defenderTricks : Nat)
    (h : 3 ≤ makerTricks) :
    scoreFields makerTeam makerTricks defenderTricks =
      (makerTeam, if makerTricks = 5 then 2 else 1, false,
        decide (makerTricks = 5)) := by
  unfold scoreFields
  simp [h]

theorem scoreFields_lt3 (makerTeam : Team) (makerTricks defenderTricks : Nat)
    (h : ¬ 3 ≤ makerTricks) :
    scoreFields makerTeam makerTricks defenderTricks =
      (makerTeam.opponent, 2, true, false) := by
  unfold scoreFields
  simp [h]

def scoreHand (g : Game) (maker : Seat) : Game × HandResult :=
  let makerTeam := maker.team
  let defenderTeam := makerTeam.opponent
  let makerTricks := g.tricksWon (teamFin makerTeam)
  let defenderTricks := g.tricksWon (teamFin defenderTeam)
  let (winnerTeam, points, euchred, isMarch) :=
    scoreFields makerTeam makerTricks defenderTricks
  let gScored := setScore g winnerTeam (satAdd16 (g.score winnerTeam) points)
  let gameOver := gScored.winningTeam.isSome
  let scored : ScoredHand :=
    { winnerTeam := winnerTeam
      makerTeam := makerTeam
      makerTricks := makerTricks
      defenderTricks := defenderTricks
      points := points
      euchred := euchred
      march := isMarch
      gameOver := gameOver }
  (gScored, .scored scored)

def playCard (g : Game) (actor : Seat) (card : Card) :
    Except IllegalMove (Outcome × Game) :=
  match g.trump with
  | none => .error .noTrump
  | some trump =>
      match g.maker with
      | none => .error .noMaker
      | some maker =>
          if !containsCard (g.hand actor) card then
            .error (.cardNotInHand actor card)
          else
            match checkFollowSuit (g.hand actor) g.currentTrick trump card with
            | .error e => .error e
            | .ok () =>
                let hand1 := removeFirstCard (g.hand actor) card
                let g1 :=
                  { g with
                    hands := fun i : Fin 4 =>
                      if i = actor.toFin then hand1 else g.hands i }
                let g2 := pushCurrentTrick g1 { player := actor, card := card }
                if g2.currentTrick.length < 4 then
                  .ok (Outcome.none, { g2 with currentPlayer := some actor.next })
                else
                  let trick := g2.currentTrick
                  let fallback : TrickPlay := { player := actor, card := card }
                  let firstPlay := trick.getD 0 fallback
                  let led := effectiveSuit firstPlay.card (some trump)
                  let winnerPlay :=
                    (resolveTrickPlays trump trick).getD fallback
                  let winner := winnerPlay.player
                  let winnerTeam := winner.team
                  let oldTricks := g2.tricksWon (teamFin winnerTeam)
                  let g3 := setTricksWon g2 winnerTeam (satSucc8 oldTricks)
                  let record : TrickRecord :=
                    { leader := g2.leader.getD firstPlay.player
                      winner := winner
                      ledSuit := led
                      plays := trick }
                  let g4 := pushTrickHistory g3 record
                  let g5 :=
                    { g4 with
                      currentTrick := []
                      leader := some winner }
                  let totalTricks :=
                    satAdd8 (g5.tricksWon (teamFin .zero))
                      (g5.tricksWon (teamFin .one))
                  if totalTricks ≥ 5 then
                    let gComplete :=
                      { g5 with phase := .handComplete, currentPlayer := none }
                    let (gScored, result) := scoreHand gComplete maker
                    let gFinal := { gScored with handResult := some result }
                    .ok ({ trickWinner := some winner, handResult := some result },
                      gFinal)
                  else
                    .ok ({ trickWinner := some winner, handResult := none },
                      { g5 with currentPlayer := some winner })

def makeEvent (actor : Seat) (action : Action) (phaseBefore : Phase)
    (outcome : Outcome) (gAfter : Game) : Event :=
  { actor := actor
    action := action
    phaseBefore := phaseBefore
    phaseAfter := gAfter.phase
    trickWinner := outcome.trickWinner
    handResult := outcome.handResult
    matchOver := gAfter.isMatchOver }

def applyForCurrent (g : Game) (actor : Seat) (action : Action) :
    Except IllegalMove (Event × Game) :=
  let phaseBefore := g.phase
  match phaseBefore with
  | .orderUp =>
      match action with
      | .pass =>
          let (out, g') := passOrderUp g actor
          .ok (makeEvent actor action phaseBefore out g', g')
      | .orderUp =>
          match orderUp g actor with
          | .error e => .error e
          | .ok (out, g') =>
              .ok (makeEvent actor action phaseBefore out g', g')
      | other => .error (.actionNotAllowed phaseBefore other)
  | .callTrump =>
      match action with
      | .pass =>
          match passCallTrump g actor with
          | .error e => .error e
          | .ok (out, g') =>
              .ok (makeEvent actor action phaseBefore out g', g')
      | .callTrump suit =>
          match callTrump g actor suit with
          | .error e => .error e
          | .ok (out, g') =>
              .ok (makeEvent actor action phaseBefore out g', g')
      | other => .error (.actionNotAllowed phaseBefore other)
  | .dealerDiscard =>
      match action with
      | .discard card =>
          match discard g actor card with
          | .error e => .error e
          | .ok (out, g') =>
              .ok (makeEvent actor action phaseBefore out g', g')
      | other => .error (.actionNotAllowed phaseBefore other)
  | .playing =>
      match action with
      | .playCard card =>
          match playCard g actor card with
          | .error e => .error e
          | .ok (out, g') =>
              .ok (makeEvent actor action phaseBefore out g', g')
      | other => .error (.actionNotAllowed phaseBefore other)
  | .handComplete => .error .handComplete

def apply (g : Game) (action : Action) :
    Except IllegalMove (Event × Game) :=
  if g.isMatchOver then
    .error .matchOver
  else if g.phase = .handComplete then
    .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some seat => applyForCurrent g seat action

def applyAs (g : Game) (seat : Seat) (action : Action) :
    Except IllegalMove (Event × Game) :=
  if g.isMatchOver then
    .error .matchOver
  else if g.phase = .handComplete then
    .error .handComplete
  else
    match g.currentPlayer with
    | none => .error (.noCurrentPlayer g.phase)
    | some current =>
        if seat ≠ current then
          .error (.notYourTurn current seat)
        else
          applyForCurrent g seat action

def maskedView (g : Game) (viewer : Seat) : MaskedView :=
  { viewer := viewer
    viewerTeam := viewer.team
    partner := viewer.partner
    phase := g.phase
    dealer := g.dealer
    leader := g.leader
    currentPlayer := g.currentPlayer
    callingRound := g.callingRound
    handNumber := g.handNumber
    winningScore := g.config.winningScore
    stickTheDealer := g.config.stickTheDealer
    scores := g.scores
    tricksWon := g.tricksWon
    upcard := g.upcard
    trump := g.trump
    maker := g.maker
    orderedUpBy := g.orderedUpBy
    handCounts := fun i : Fin 4 => (g.hands i).length
    viewerHand := g.hand viewer
    buriedCount := g.buried.length
    legalMoves := g.legalMovesFor viewer
    biddingHistory := g.biddingHistory
    currentTrick := g.currentTrick
    trickHistory := g.trickHistory
    handResult := g.handResult
    winningTeam := g.winningTeam
    isMatchOver := g.isMatchOver }

end Game

end LdltEuchre
