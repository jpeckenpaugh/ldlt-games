import LdltPoker.Evaluate

/-!
# Deterministic heads-up fixed-limit Texas Hold'em state machine

This module models the engine in `crates/ldlt-poker/src/{game,rules,state,config,view}.rs`.
The transition functions are pure: `apply` returns `(newState, Except Reject Event)`
and always returns the original state together with the rejection on failure.
-/

namespace LdltPoker

def DEFAULT_STARTING_STACK : Nat := 200
def DEFAULT_SMALL_BLIND : Nat := 1
def DEFAULT_BIG_BLIND : Nat := 2
def DEFAULT_SMALL_BET : Nat := 1
def DEFAULT_BIG_BET : Nat := 2
def DEFAULT_MAX_RAISES : Nat := 4

structure Config where
  seed : Nat
  startingStack : Nat
  smallBlind : Nat
  bigBlind : Nat
  smallBet : Nat
  bigBet : Nat
  maxRaises : Nat
  deriving DecidableEq, Repr, Inhabited

def Config.new (seed : Nat) : Config :=
  { seed := seed
    startingStack := DEFAULT_STARTING_STACK
    smallBlind := DEFAULT_SMALL_BLIND
    bigBlind := DEFAULT_BIG_BLIND
    smallBet := DEFAULT_SMALL_BET
    bigBet := DEFAULT_BIG_BET
    maxRaises := DEFAULT_MAX_RAISES }

inductive ConfigError where
  | smallBlindZero
  | bigBlindZero
  | smallBlindExceedsBigBlind (smallBlind bigBlind : Nat)
  | smallBetZero
  | bigBetZero
  | smallBetExceedsBigBet (smallBet bigBet : Nat)
  | startingStackBelowBigBlind (startingStack bigBlind : Nat)
  | maxRaisesZero
  deriving DecidableEq, Repr, Inhabited

def Config.validate (c : Config) : Option ConfigError :=
  if c.smallBlind == 0 then some .smallBlindZero
  else if c.bigBlind == 0 then some .bigBlindZero
  else if c.smallBlind > c.bigBlind then
    some (.smallBlindExceedsBigBlind c.smallBlind c.bigBlind)
  else if c.smallBet == 0 then some .smallBetZero
  else if c.bigBet == 0 then some .bigBetZero
  else if c.smallBet > c.bigBet then
    some (.smallBetExceedsBigBet c.smallBet c.bigBet)
  else if c.startingStack < c.bigBlind then
    some (.startingStackBelowBigBlind c.startingStack c.bigBlind)
  else if c.maxRaises == 0 then some .maxRaisesZero
  else none

inductive SetupError where
  | config (error : ConfigError)
  | deckLength (len : Nat)
  | duplicateCard (card : Card)
  deriving DecidableEq, Repr, Inhabited

inductive Seat where
  | zero
  | one
  deriving DecidableEq, BEq, Repr, Inhabited

def Seat.index : Seat → Nat
  | .zero => 0
  | .one => 1

def Seat.other : Seat → Seat
  | .zero => .one
  | .one => .zero

def Seat.ofIndex? : Nat → Option Seat
  | 0 => some .zero
  | 1 => some .one
  | _ => none

inductive Street where
  | preflop
  | flop
  | turn
  | river
  deriving DecidableEq, BEq, Repr, Inhabited

def Street.index : Street → Nat
  | .preflop => 0
  | .flop => 1
  | .turn => 2
  | .river => 3

def Street.name : Street → String
  | .preflop => "preflop"
  | .flop => "flop"
  | .turn => "turn"
  | .river => "river"

def Street.next? : Street → Option Street
  | .preflop => some .flop
  | .flop => some .turn
  | .turn => some .river
  | .river => none

def Street.boardCardCount : Street → Nat
  | .preflop => 0
  | .flop => 3
  | .turn => 4
  | .river => 5

inductive Phase where
  | betting (street : Street)
  | handComplete
  deriving DecidableEq, BEq, Repr, Inhabited

def Phase.street? : Phase → Option Street
  | .betting s => some s
  | .handComplete => none

def Phase.isComplete : Phase → Bool
  | .handComplete => true
  | .betting _ => false

inductive Action where
  | fold
  | check
  | call
  | bet
  | raise
  | nextHand
  deriving DecidableEq, BEq, Repr, Inhabited

def Action.name : Action → String
  | .fold => "fold"
  | .check => "check"
  | .call => "call"
  | .bet => "bet"
  | .raise => "raise"
  | .nextHand => "next_hand"

inductive Reject where
  | wrongPlayer (expected actual : Seat)
  | illegalAction (action : Action)
  | handInProgress
  | handComplete
  | matchOver
  deriving DecidableEq, Repr, Inhabited

structure ShowdownHand where
  seat : Seat
  hole0 : Card
  hole1 : Card
  value : HandValue
  bestFive : List Card
  deriving DecidableEq, Repr, Inhabited

structure Showdown where
  board : List Card
  hand0 : ShowdownHand
  hand1 : ShowdownHand
  deriving DecidableEq, Repr, Inhabited

structure HandResult where
  handNumber : Nat
  pot : Nat
  awards0 : Nat
  awards1 : Nat
  folded : Option Seat
  showdown : Option Showdown
  oddChip : Option Seat
  deriving DecidableEq, Repr, Inhabited

def HandResult.isFold (r : HandResult) : Bool := r.folded.isSome
def HandResult.isShowdown (r : HandResult) : Bool := r.showdown.isSome
def HandResult.isSplit (r : HandResult) : Bool := r.awards0 > 0 && r.awards1 > 0

def HandResult.winner? (r : HandResult) : Option Seat :=
  if r.awards0 > 0 && r.awards1 == 0 then some .zero
  else if r.awards1 > 0 && r.awards0 == 0 then some .one
  else none

def HandResult.winners (r : HandResult) : Bool × Bool :=
  (r.awards0 > 0, r.awards1 > 0)

structure Player where
  stack : Nat
  committed : Nat
  streetCommitted : Nat
  hole0 : Card
  hole1 : Card
  folded : Bool
  deriving DecidableEq, Repr, Inhabited

def Player.isAllIn (p : Player) : Bool := p.stack == 0

inductive Event where
  | fold (seat : Seat) (street : Street) (result : HandResult)
  | check (seat : Seat) (street : Street) (streetComplete : Bool)
  | call (seat : Seat) (street : Street) (amount : Nat) (allIn : Bool) (streetComplete : Bool)
  | bet (seat : Seat) (street : Street) (amount : Nat) (to : Nat) (allIn : Bool)
  | raise (seat : Seat) (street : Street) (amount : Nat) (to : Nat) (allIn : Bool)
  | nextHand (handNumber : Nat) (button : Seat) (seed : Nat)
  deriving DecidableEq, Repr, Inhabited

def Event.action : Event → Action
  | .fold .. => .fold
  | .check .. => .check
  | .call .. => .call
  | .bet .. => .bet
  | .raise .. => .raise
  | .nextHand .. => .nextHand

def Event.seat? : Event → Option Seat
  | .fold seat .. => some seat
  | .check seat .. => some seat
  | .call seat .. => some seat
  | .bet seat .. => some seat
  | .raise seat .. => some seat
  | .nextHand .. => none

structure Game where
  config : Config
  handNumber : Nat
  handSeed : Nat
  rngState : Nat
  button : Seat
  street : Street
  phase : Phase
  p0 : Player
  p1 : Player
  board : List Card
  deck : List Card
  burned : List Card
  currentPlayer : Option Seat
  currentBet : Nat
  betUnits : Nat
  needsToAct : Bool × Bool
  handResult : Option HandResult
  deriving DecidableEq, Repr, Inhabited

def Game.player (g : Game) : Seat → Player
  | .zero => g.p0
  | .one => g.p1

def Game.setPlayer (g : Game) (seat : Seat) (p : Player) : Game :=
  match seat with
  | .zero => { g with p0 := p }
  | .one => { g with p1 := p }

def Game.needsFor (g : Game) : Seat → Bool
  | .zero => g.needsToAct.1
  | .one => g.needsToAct.2

def Game.setNeeds (g : Game) (seat : Seat) (b : Bool) : Game :=
  match seat with
  | .zero => { g with needsToAct := (b, g.needsToAct.2) }
  | .one => { g with needsToAct := (g.needsToAct.1, b) }

def Game.isHandComplete (g : Game) : Bool := g.phase.isComplete

def Game.isMatchOver (g : Game) : Bool :=
  g.isHandComplete && (g.p0.stack == 0 || g.p1.stack == 0)

def Game.matchWinner? (g : Game) : Option Seat :=
  if g.isMatchOver then
    if g.p0.stack > 0 then some .zero
    else if g.p1.stack > 0 then some .one
    else none
  else none

def Game.pot (g : Game) : Nat := g.p0.committed + g.p1.committed
def Game.totalChips (g : Game) : Nat :=
  g.p0.stack + g.p1.stack + g.p0.committed + g.p1.committed

def Game.betSize (g : Game) : Nat :=
  match g.street with
  | .preflop | .flop => g.config.smallBet
  | .turn | .river => g.config.bigBet

def Game.toCallFor (g : Game) (seat : Seat) : Nat :=
  g.currentBet - (g.player seat).streetCommitted

def Game.toCall (g : Game) : Nat :=
  match g.currentPlayer with
  | some seat => g.toCallFor seat
  | none => 0

def Game.anyAllIn (g : Game) : Bool := g.p0.stack == 0 || g.p1.stack == 0

def Game.legalActions (g : Game) : List Action :=
  if g.isHandComplete then
    if g.isMatchOver then [] else [.nextHand]
  else
    match g.currentPlayer with
    | none => []
    | some seat =>
        let actor := g.player seat
        let opponent := g.player seat.other
        let toCall := g.currentBet - actor.streetCommitted
        let betSize := g.betSize
        if toCall == 0 then
          let canAdd := !opponent.isAllIn && g.betUnits < g.config.maxRaises &&
            actor.stack >= betSize
          if canAdd then
            if g.street == .preflop || g.currentBet > 0 then
              [.fold, .check, .raise]
            else
              [.fold, .check, .bet]
          else
            [.fold, .check]
        else
          let canRaise := !opponent.isAllIn && g.betUnits < g.config.maxRaises &&
            actor.stack >= toCall + betSize
          if canRaise then [.fold, .call, .raise] else [.fold, .call]

def putChips (g : Game) (seat : Seat) (amount : Nat) : Game :=
  let p := g.player seat
  g.setPlayer seat
    { p with
      stack := p.stack - amount
      committed := p.committed + amount
      streetCommitted := p.streetCommitted + amount }

def refundChips (g : Game) (seat : Seat) (amount : Nat) : Game :=
  if amount == 0 then g
  else
    let p := g.player seat
    g.setPlayer seat
      { p with
        stack := p.stack + amount
        committed := p.committed - amount
        streetCommitted := p.streetCommitted - amount }

def drawTop (g : Game) : Game × Card :=
  match g.deck with
  | [] => (g, defaultCard)
  | c :: cs => ({ g with deck := cs }, c)

def drawMany (g : Game) : Nat → Game × List Card
  | 0 => (g, [])
  | n + 1 =>
      let (g1, c) := drawTop g
      let (g2, rest) := drawMany g1 n
      (g2, c :: rest)

def advanceBoard (g : Game) (next : Street) : Game :=
  let (g1, burn) := drawTop g
  let g2 := { g1 with burned := burn :: g1.burned }
  let count := match next with
    | .preflop => 0
    | .flop => 3
    | .turn => 1
    | .river => 1
  let (g3, dealt) := drawMany g2 count
  { g3 with
    board := g3.board ++ dealt
    street := next }

def evaluateShowdownHand (seat : Seat) (hole0 hole1 : Card) (board : List Card) :
    ShowdownHand :=
  let seven := hole0 :: hole1 :: board
  match bestFive seven with
  | some best =>
      { seat := seat
        hole0 := hole0
        hole1 := hole1
        value := best.value
        bestFive := best.cards }
  | none =>
      { seat := seat
        hole0 := hole0
        hole1 := hole1
        value := HandValue.mkWith .highCard []
        bestFive := [] }

def splitAwards (pot : Nat) (button : Seat) : (Nat × Nat) × Option Seat :=
  let half := pot / 2
  if pot % 2 == 0 then ((half, half), none)
  else
    let odd := button.other
    match odd with
    | .zero => ((half + 1, half), some .zero)
    | .one => ((half, half + 1), some .one)

def finishHand (g : Game) (result : HandResult) : Game :=
  { g with
    p0 := { g.p0 with
      committed := 0
      streetCommitted := 0 }
    p1 := { g.p1 with
      committed := 0
      streetCommitted := 0 }
    currentBet := 0
    betUnits := 0
    needsToAct := (false, false)
    currentPlayer := none
    phase := .handComplete
    handResult := some result }

def awardStacks (g : Game) (a0 a1 : Nat) : Game :=
  let g1 := g.setPlayer .zero { g.p0 with stack := g.p0.stack + a0 }
  g1.setPlayer .one { g1.p1 with stack := g1.p1.stack + a1 }

def foldRefund (g : Game) (folder : Seat) : Game :=
  let winner := folder.other
  let g1 := g.setPlayer folder { g.player folder with folded := true }
  let winnerStreet := (g1.player winner).streetCommitted
  let folderStreet := (g1.player folder).streetCommitted
  let excess := winnerStreet - folderStreet
  refundChips g1 winner excess

def settleFold (g : Game) (folder : Seat) : HandResult × Game :=
  let winner := folder.other
  let g2 := foldRefund g folder
  let pot := g2.pot
  let awards0 := if winner == Seat.zero then pot else 0
  let awards1 := if winner == Seat.one then pot else 0
  let gAward := awardStacks g2 awards0 awards1
  let result : HandResult :=
    { handNumber := g.handNumber
      pot := pot
      awards0 := awards0
      awards1 := awards1
      folded := some folder
      showdown := none
      oddChip := none }
  (result, finishHand gAward result)

def showdownAwards (pot : Nat) (button : Seat) (v0 v1 : HandValue) :
    (Nat × Nat) × Option Seat :=
  if v0.code == v1.code then splitAwards pot button
  else if v0.code > v1.code then ((pot, 0), none)
  else ((0, pot), none)

def settleShowdownWith (g : Game) (hand0 hand1 : ShowdownHand)
    (aw : (Nat × Nat) × Option Seat) : HandResult × Game :=
  let board := g.board
  let pot := g.pot
  let awards := aw.1
  let oddChip := aw.2
  let gAward := awardStacks g awards.1 awards.2
  let result : HandResult :=
    { handNumber := g.handNumber
      pot := pot
      awards0 := awards.1
      awards1 := awards.2
      folded := none
      showdown := some { board := board, hand0 := hand0, hand1 := hand1 }
      oddChip := oddChip }
  (result, finishHand gAward result)

def settleShowdown (g : Game) : HandResult × Game :=
  let board := g.board
  let hand0 := evaluateShowdownHand .zero g.p0.hole0 g.p0.hole1 board
  let hand1 := evaluateShowdownHand .one g.p1.hole0 g.p1.hole1 board
  let aw := showdownAwards g.pot g.button hand0.value hand1.value
  settleShowdownWith g hand0 hand1 aw

def startStreet (g : Game) (next : Street) : Game :=
  let g1 := advanceBoard g next
  let g2 := { g1 with
    phase := .betting next
    currentBet := 0
    betUnits := 0
    p0 := { g1.p0 with streetCommitted := 0 }
    p1 := { g1.p1 with streetCommitted := 0 }
    needsToAct := (true, true)
    currentPlayer := some g.button.other }
  g2

def runOutAndShowdown (g : Game) : Game :=
  match g.street with
  | .river => (settleShowdown g).2
  | .turn => (settleShowdown (advanceBoard g .river)).2
  | .flop =>
      let g1 := advanceBoard g .turn
      (settleShowdown (advanceBoard g1 .river)).2
  | .preflop =>
      let g1 := advanceBoard g .flop
      let g2 := advanceBoard g1 .turn
      (settleShowdown (advanceBoard g2 .river)).2

def finishBettingRound (g : Game) : Game :=
  if g.anyAllIn then runOutAndShowdown g
  else
    match g.street with
    | .preflop => startStreet g .flop
    | .flop => startStreet g .turn
    | .turn => startStreet g .river
    | .river => (settleShowdown g).2

def beginHandBase (g : Game) (handNumber handSeed rngState : Nat)
    (button : Seat) (deckTop : List Card) : Game :=
  { g with
    handNumber := handNumber
    handSeed := handSeed
    rngState := rngState
    button := button
    street := .preflop
    phase := .betting .preflop
    board := []
    deck := deckTop
    burned := []
    currentPlayer := none
    currentBet := 0
    betUnits := 0
    needsToAct := (false, false)
    handResult := none
    p0 := { g.p0 with
      committed := 0
      streetCommitted := 0
      hole0 := defaultCard
      hole1 := defaultCard
      folded := false }
    p1 := { g.p1 with
      committed := 0
      streetCommitted := 0
      hole0 := defaultCard
      hole1 := defaultCard
      folded := false } }

def dealHoles (g : Game) (button : Seat) : Game :=
  let (g1, draws) := drawMany g 4
  let d0 := draws.getD 0 defaultCard
  let d1 := draws.getD 1 defaultCard
  let d2 := draws.getD 2 defaultCard
  let d3 := draws.getD 3 defaultCard
  let sb := button
  let bb := button.other
  let g2 := g1.setPlayer sb { g1.player sb with
    hole0 := d0
    hole1 := d2 }
  g2.setPlayer bb { g2.player bb with
    hole0 := d1
    hole1 := d3 }

def postBlindsChips (g : Game) (button : Seat) : Game :=
  let sb := button
  let bb := button.other
  let smallPost := min g.config.smallBlind (g.player sb).stack
  let g3 := putChips g sb smallPost
  let bigPost := min g.config.bigBlind (g3.player bb).stack
  putChips g3 bb bigPost

def postBlindsAllIn (g : Game) (button : Seat) : Game :=
  let sb := button
  let bb := button.other
  let sbCommit := (g.player sb).streetCommitted
  let bbCommit := (g.player bb).streetCommitted
  let lowCommit := min sbCommit bbCommit
  let highCommit := max sbCommit bbCommit
  let highSeat := if sbCommit >= bbCommit then sb else bb
  let lowSeat := highSeat.other
  let lowAllIn := (g.player lowSeat).stack == 0
  if sbCommit == bbCommit then
    runOutAndShowdown { g with currentBet := sbCommit }
  else if lowAllIn then
    let g5 := refundChips g highSeat (highCommit - lowCommit)
    runOutAndShowdown { g5 with currentBet := lowCommit }
  else
    { g with
      currentBet := highCommit
      betUnits := 1
      needsToAct := (lowSeat == Seat.zero, lowSeat == Seat.one)
      currentPlayer := some lowSeat }

def postBlinds (g : Game) (button : Seat) : Game :=
  let sb := button
  let bb := button.other
  let g4 := postBlindsChips g button
  let sbAllIn := (g4.player sb).stack == 0
  let bbAllIn := (g4.player bb).stack == 0
  if sbAllIn || bbAllIn then postBlindsAllIn g4 button
  else
    { g4 with
      currentBet := max (g4.player sb).streetCommitted (g4.player bb).streetCommitted
      betUnits := 1
      needsToAct := (true, true)
      currentPlayer := some sb }

def beginHand (g : Game) (handNumber : Nat) (handSeed : Nat) (rngState : Nat)
    (button : Seat) (deckTop : List Card) : Game :=
  let base := beginHandBase g handNumber handSeed rngState button deckTop
  postBlinds (dealHoles base button) button

def validateDeckCards (cards : List Card) : Option SetupError :=
  if cards.length != 52 then some (.deckLength cards.length)
  else
    let rec check (seen : List Card) : List Card → Option SetupError
      | [] => none
      | c :: cs =>
          if seen.contains c then some (.duplicateCard c)
          else check (c :: seen) cs
    check [] cards

def initialGame (config : Config) : Game :=
  { config := config
    handNumber := 0
    handSeed := 0
    rngState := 0
    button := .zero
    street := .preflop
    phase := .handComplete
    p0 := { stack := config.startingStack
            committed := 0
            streetCommitted := 0
            hole0 := defaultCard
            hole1 := defaultCard
            folded := false }
    p1 := { stack := config.startingStack
            committed := 0
            streetCommitted := 0
            hole0 := defaultCard
            hole1 := defaultCard
            folded := false }
    board := []
    deck := []
    burned := []
    currentPlayer := none
    currentBet := 0
    betUnits := 0
    needsToAct := (false, false)
    handResult := none }

def fromDeckTop (config : Config) (deckTop : List Card) (rngState : Nat) : Game :=
  let g := initialGame config
  beginHand g 1 config.seed rngState .zero deckTop

def newGame (config : Config) : Except ConfigError Game :=
  match config.validate with
  | some err => .error err
  | none =>
      let (bottom, rngState) := shuffledDeckAndState config.seed
      .ok (fromDeckTop config bottom.reverse rngState)

def fromDeck (config : Config) (bottomToTop : List Card) : Except SetupError Game :=
  match config.validate with
  | some err => .error (.config err)
  | none =>
      match validateDeckCards bottomToTop with
      | some err => .error err
      | none =>
          let rngState := shuffledRngState config.seed
          .ok (fromDeckTop config bottomToTop.reverse rngState)

def fromPermutation (config : Config) (cards : List Card) : Except SetupError Game :=
  fromDeck config cards

def startNextHandCore (g : Game) (seed : Nat) : Except Reject (Event × Game) :=
  if !g.isHandComplete then .error .handInProgress
  else if g.isMatchOver then .error .matchOver
  else
    let newNumber := g.handNumber + 1
    let newButton := g.button.other
    let (bottom, rngState) := shuffledDeckAndState seed
    let g2 := beginHand g newNumber seed rngState newButton bottom.reverse
    .ok (.nextHand newNumber newButton seed, g2)

def applyActionCore (g : Game) (seat : Seat) (action : Action) :
    Except Reject (Event × Game) :=
  if !(g.legalActions.contains action) then
    .error (.illegalAction action)
  else
    let street := g.street
    let opponent := seat.other
    let betSize := g.betSize
    match action with
    | .fold =>
        let (result, g1) := settleFold g seat
        .ok (.fold seat street result, g1)
    | .check =>
        let g1 := g.setNeeds seat false
        let complete := !g1.needsToAct.1 && !g1.needsToAct.2
        let g2 := if complete then finishBettingRound g1
          else { g1 with currentPlayer := some opponent }
        .ok (.check seat street complete, g2)
    | .call =>
        let toCall := g.toCallFor seat
        let stack := (g.player seat).stack
        let amount := min toCall stack
        let g1 := putChips g seat amount
        let g2 := g1.setNeeds seat false
        let allIn := (g2.player seat).stack == 0
        let g3 :=
          if amount < toCall then
            let opponentStreet := (g2.player opponent).streetCommitted
            let actorStreet := (g2.player seat).streetCommitted
            let excess := opponentStreet - actorStreet
            let gRefund := refundChips g2 opponent excess
            { gRefund with currentBet := actorStreet }
          else g2
        if g3.anyAllIn then
          let g4 := runOutAndShowdown g3
          .ok (.call seat street amount allIn true, g4)
        else
          let complete := !g3.needsToAct.1 && !g3.needsToAct.2
          let g4 := if complete then finishBettingRound g3
            else { g3 with currentPlayer := some opponent }
          .ok (.call seat street amount allIn complete, g4)
    | .bet =>
        let g1 := putChips g seat betSize
        let newBet := (g1.player seat).streetCommitted
        let g2 := { g1 with
          currentBet := newBet
          betUnits := g1.betUnits + 1
          needsToAct := (if seat == Seat.zero then false else g1.needsToAct.1,
                         if seat == Seat.one then false else g1.needsToAct.2) }
        let g3 := g2.setNeeds opponent true
        let g4 := { g3 with currentPlayer := some opponent }
        let allIn := (g4.player seat).stack == 0
        .ok (.bet seat street betSize newBet allIn, g4)
    | .raise =>
        let toCall := g.toCallFor seat
        let amount := toCall + betSize
        let g1 := putChips g seat amount
        let newBet := (g1.player seat).streetCommitted
        let g2 := { g1 with
          currentBet := newBet
          betUnits := g1.betUnits + 1
          needsToAct := (if seat == Seat.zero then false else g1.needsToAct.1,
                         if seat == Seat.one then false else g1.needsToAct.2) }
        let g3 := g2.setNeeds opponent true
        let g4 := { g3 with currentPlayer := some opponent }
        let allIn := (g4.player seat).stack == 0
        .ok (.raise seat street amount newBet allIn, g4)
    | .nextHand => .error (.illegalAction .nextHand)

def applyCore (g : Game) (action : Action) : Except Reject (Event × Game) :=
  if g.isHandComplete then
    match action with
    | .nextHand =>
        let nextNumber := g.handNumber + 1
        let seed := handSeedFor g.config.seed nextNumber
        startNextHandCore g seed
    | _ => .error .handComplete
  else if action == .nextHand then .error .handInProgress
  else
    match g.currentPlayer with
    | none => .error .handComplete
    | some seat => applyActionCore g seat action

def apply (g : Game) (action : Action) : Game × Except Reject Event :=
  match applyCore g action with
  | .error r => (g, .error r)
  | .ok (event, g1) => (g1, .ok event)

def applyAsCore (g : Game) (seat : Seat) (action : Action) :
    Except Reject (Event × Game) :=
  if action == .nextHand then applyCore g action
  else if g.isHandComplete then .error .handComplete
  else
    match g.currentPlayer with
    | none => .error .handComplete
    | some expected =>
        if expected != seat then .error (.wrongPlayer expected seat)
        else applyCore g action

def applyAs (g : Game) (seat : Seat) (action : Action) :
    Game × Except Reject Event :=
  match applyAsCore g seat action with
  | .error r => (g, .error r)
  | .ok (event, g1) => (g1, .ok event)

def startNextHand (g : Game) (seed : Nat) : Game × Except Reject Event :=
  match startNextHandCore g seed with
  | .error r => (g, .error r)
  | .ok (event, g1) => (g1, .ok event)

/-- Hole-card visibility in a masked view. -/
inductive HoleCardView where
  | visible (card : Card)
  | hidden
  deriving DecidableEq, Repr, Inhabited

structure MaskedResult where
  handNumber : Nat
  pot : Nat
  awards0 : Nat
  awards1 : Nat
  folded : Option Seat
  isShowdown : Bool
  winners : Bool × Bool
  viewerHandValue : Option HandValue
  oddChip : Option Seat
  deriving DecidableEq, Repr, Inhabited

def maskedResult (result : HandResult) (viewer : Seat) : MaskedResult :=
  let viewerValue :=
    match result.showdown with
    | none => none
    | some sd =>
        some (match viewer with
          | .zero => sd.hand0.value
          | .one => sd.hand1.value)
  { handNumber := result.handNumber
    pot := result.pot
    awards0 := result.awards0
    awards1 := result.awards1
    folded := result.folded
    isShowdown := result.isShowdown
    winners := result.winners
    viewerHandValue := viewerValue
    oddChip := result.oddChip }

structure MaskedView where
  viewer : Seat
  handNumber : Nat
  street : Street
  phase : Phase
  button : Seat
  smallBlind : Nat
  bigBlind : Nat
  smallBet : Nat
  bigBet : Nat
  maxRaises : Nat
  board : List (Option Card)
  boardLen : Nat
  viewerHoleCards : Card × Card
  opponentHoleCount : Nat
  stacks : Nat × Nat
  committed : Nat × Nat
  streetCommitted : Nat × Nat
  pot : Nat
  currentBet : Nat
  toCall : Nat
  betUnits : Nat
  currentPlayer : Option Seat
  legalActions : List Action
  isHandComplete : Bool
  isMatchOver : Bool
  matchWinner : Option Seat
  handResult : Option MaskedResult
  deriving DecidableEq, Repr, Inhabited

def MaskedView.build (g : Game) (viewer : Seat) : MaskedView :=
  let viewerHole :=
    match viewer with
    | .zero => (g.p0.hole0, g.p0.hole1)
    | .one => (g.p1.hole0, g.p1.hole1)
  let boardOpts := g.board.map (fun c => some c) ++
    List.replicate (5 - g.board.length) none
  { viewer := viewer
    handNumber := g.handNumber
    street := g.street
    phase := g.phase
    button := g.button
    smallBlind := g.config.smallBlind
    bigBlind := g.config.bigBlind
    smallBet := g.config.smallBet
    bigBet := g.config.bigBet
    maxRaises := g.config.maxRaises
    board := boardOpts
    boardLen := g.board.length
    viewerHoleCards := viewerHole
    opponentHoleCount := 2
    stacks := (g.p0.stack, g.p1.stack)
    committed := (g.p0.committed, g.p1.committed)
    streetCommitted := (g.p0.streetCommitted, g.p1.streetCommitted)
    pot := g.pot
    currentBet := g.currentBet
    toCall := g.toCall
    betUnits := g.betUnits
    currentPlayer := g.currentPlayer
    legalActions := g.legalActions
    isHandComplete := g.isHandComplete
    isMatchOver := g.isMatchOver
    matchWinner := g.matchWinner?
    handResult := g.handResult.map (fun r => maskedResult r viewer) }

def Game.maskedView (g : Game) (viewer : Seat) : MaskedView :=
  MaskedView.build g viewer

def MaskedView.holeCards (v : MaskedView) : Card × Card := v.viewerHoleCards

def MaskedView.opponentHoleCards (v : MaskedView) : List HoleCardView :=
  [.hidden, .hidden]

def MaskedView.seatHoleCards (v : MaskedView) (seat : Seat) : List HoleCardView :=
  if seat == v.viewer then
    [.visible v.viewerHoleCards.1, .visible v.viewerHoleCards.2]
  else [.hidden, .hidden]

def MaskedView.stack (v : MaskedView) (seat : Seat) : Nat :=
  match seat with
  | .zero => v.stacks.1
  | .one => v.stacks.2

def MaskedView.viewerLegalActions (v : MaskedView) : List Action :=
  if v.isHandComplete || v.currentPlayer == some v.viewer then v.legalActions
  else []

end LdltPoker
