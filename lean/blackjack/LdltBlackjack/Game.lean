import Std
import Init.Omega
import LdltBlackjack.Rng
import LdltBlackjack.Hand
import LdltBlackjack.Shoe

/-!
# Blackjack configuration, state machine, transitions, and views

Mirrors `crates/ldlt-blackjack/src/{config,game}.rs`: deal order, natural
resolution, player actions and rejection order, dealer play (S17/H17),
settlement, cut-card reshuffle, legal actions, and the masked player view.
-/

namespace LdltBlackjack

def MIN_DECKS : Nat := 1
def MAX_DECKS : Nat := 8
def DEFAULT_CUT_CARD : Nat := 26
def wrap32 (n : Nat) : Nat := n % 4294967296

/-- Dealer soft-17 rule. -/
inductive DealerRule
  | standsOnSoft17
  | hitsSoft17
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DealerRule

def hitsSoft17Flag : DealerRule → Bool
  | .hitsSoft17 => true
  | .standsOnSoft17 => false

def code : DealerRule → Nat
  | .standsOnSoft17 => 0
  | .hitsSoft17 => 1

end DealerRule

/-- Configuration errors matching `ConfigError`. -/
inductive ConfigError
  | decksOutOfRange (decks : Nat)
  | cutCardExceedsShoe (cutCard shoeCards : Nat)
  deriving DecidableEq, Repr

/-- Game configuration matching `GameConfig`. -/
structure Config where
  seed : UInt64
  decks : Nat
  dealerRule : DealerRule
  allowDoubleDown : Bool
  cutCard : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Config

def new (seed : UInt64) : Config :=
  { seed := seed, decks := MIN_DECKS, dealerRule := .standsOnSoft17,
    allowDoubleDown := true, cutCard := DEFAULT_CUT_CARD }

def withDecks (c : Config) (decks : Nat) : Config := { c with decks := decks }
def withDealerRule (c : Config) (rule : DealerRule) : Config := { c with dealerRule := rule }
def withDoubleDown (c : Config) (allow : Bool) : Config := { c with allowDoubleDown := allow }
def withCutCard (c : Config) (cut : Nat) : Config := { c with cutCard := cut }

def decksInRange (decks : Nat) : Bool :=
  decide (MIN_DECKS ≤ decks ∧ decks ≤ MAX_DECKS)

def cutCardWithin (c : Config) : Bool :=
  decide (c.cutCard ≤ c.decks * 52)

def validate (c : Config) : Except ConfigError Unit :=
  if !decksInRange c.decks then
    .error (.decksOutOfRange c.decks)
  else if !cutCardWithin c then
    .error (.cutCardExceedsShoe c.cutCard (c.decks * 52))
  else
    .ok ()

end Config

inductive Status
  | playerTurn
  | settled
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Status

def isPlayerTurn : Status → Bool
  | .playerTurn => true
  | .settled => false

def isSettled : Status → Bool
  | .settled => true
  | .playerTurn => false

def code : Status → Nat
  | .playerTurn => 0
  | .settled => 1

end Status

inductive Outcome
  | playerBlackjack
  | playerWin
  | push
  | dealerWin
  | dealerBlackjack
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Outcome

def isPlayerWin : Outcome → Bool
  | .playerBlackjack | .playerWin => true
  | _ => false

def isDealerWin : Outcome → Bool
  | .dealerWin | .dealerBlackjack => true
  | _ => false

def isPush : Outcome → Bool
  | .push => true
  | _ => false

def code : Outcome → Nat
  | .playerBlackjack => 0
  | .playerWin => 1
  | .push => 2
  | .dealerWin => 3
  | .dealerBlackjack => 4

def hashCode : Option Outcome → Nat
  | none => 0
  | some o => o.code + 1

end Outcome

inductive Action
  | hit
  | stand
  | doubleDown
  | nextHand
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Action

def toString : Action → String
  | .hit => "hit"
  | .stand => "stand"
  | .doubleDown => "double_down"
  | .nextHand => "next_hand"

end Action

inductive Reject
  | handInProgress
  | handOver
  | doubleDownNotAllowed
  | cannotDouble
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Reject

def toString : Reject → String
  | .handInProgress => "hand_in_progress"
  | .handOver => "hand_over"
  | .doubleDownNotAllowed => "double_down_not_allowed"
  | .cannotDouble => "cannot_double"

end Reject

inductive Event
  | hit (card : Card) (handValue : HandValue) (outcome : Option Outcome)
  | stand (outcome : Outcome)
  | double (card : Card) (handValue : HandValue) (outcome : Outcome)
  | nextHand (handNumber : Nat) (reshuffled : Bool) (shoeRemaining : Nat)
      (outcome : Option Outcome)
  deriving DecidableEq, Repr

namespace Event

def outcome : Event → Option Outcome
  | .hit _ _ o => o
  | .stand o => some o
  | .double _ _ o => some o
  | .nextHand _ _ _ o => o

end Event

/-- Full deterministic game state. -/
structure State where
  config : Config
  rng : SplitMix64
  shoe : List Card
  player : Hand
  dealer : Hand
  status : Status
  outcome : Option Outcome
  handNumber : Nat
  shoeReshuffles : Nat
  deriving DecidableEq, Repr

/-- Masked player view: no dealer hole card, seed, RNG state, or shoe order. -/
structure PlayerView where
  status : Status
  playerHand : Hand
  dealerUpcard : Card
  dealerCardCount : Nat
  shoeRemaining : Nat
  outcome : Option Outcome
  legalActions : List Action
  deriving DecidableEq, Repr

namespace State

def fallback (cfg : Config) : State :=
  { config := cfg, rng := SplitMix64.new cfg.seed, shoe := [],
    player := Hand.empty, dealer := Hand.empty, status := .playerTurn,
    outcome := none, handNumber := 0, shoeReshuffles := 0 }

def reshuffleShoe (s : State) : State :=
  let res := shuffle (freshShoe s.config.decks) s.rng
  { s with shoe := res.1, rng := res.2, shoeReshuffles := wrap32 (s.shoeReshuffles + 1) }

/-- Draw the top card, rebuilding and reshuffling on an empty shoe. -/
def drawCard (s : State) : Card × State :=
  match drawTop s.shoe with
  | some (c, rest) => (c, { s with shoe := rest })
  | none =>
      let s1 := s.reshuffleShoe
      match drawTop s1.shoe with
      | some (c, rest) => (c, { s1 with shoe := rest })
      | none => (cardOfIndex 0, s1)

def finish (s : State) (outcome : Outcome) : State :=
  { s with status := .settled, outcome := some outcome }

def legalActions (s : State) : List Action :=
  match s.status with
  | .playerTurn =>
      if s.config.allowDoubleDown && s.player.cards.length == 2 then
        [.hit, .stand, .doubleDown]
      else
        [.hit, .stand]
  | .settled => [.nextHand]

def dealerUpcard (s : State) : Card :=
  s.dealer.cards.getD 0 (0 : Card)

def maskedView (s : State) : PlayerView :=
  { status := s.status
    playerHand := s.player
    dealerUpcard := s.dealerUpcard
    dealerCardCount := s.dealer.cards.length
    shoeRemaining := s.shoe.length
    outcome := s.outcome
    legalActions := s.legalActions }

def resolveNaturals (s : State) : State × Option Outcome :=
  if s.player.isBlackjack then
    if s.dealer.isBlackjack then
      let s1 := s.finish .push
      (s1, some .push)
    else
      let s1 := s.finish .playerBlackjack
      (s1, some .playerBlackjack)
  else
    if s.dealer.isBlackjack then
      let s1 := s.finish .dealerBlackjack
      (s1, some .dealerBlackjack)
    else
      ({ s with status := .playerTurn, outcome := none }, none)

/-- Draw `n` cards in order, returning the final state and the drawn cards. -/
def drawN (s : State) : Nat → State × List Card
  | 0 => (s, [])
  | n + 1 =>
      let (c, s1) := s.drawCard
      let (s2, cs) := s1.drawN n
      (s2, c :: cs)

/-- Build player/dealer hands from the four cards in deal order
`playerFirst, dealerUpcard, playerSecond, dealerHole`. -/
def handsFromDrawn : List Card → Hand × Hand
  | p1 :: d1 :: p2 :: h :: _ =>
      ((Hand.empty.push p1).push p2, (Hand.empty.push d1).push h)
  | _ => (Hand.empty, Hand.empty)

def dealFrom (s : State) : State × Option Outcome :=
  let s2 := { s with player := Hand.empty, dealer := Hand.empty, outcome := none, status := .playerTurn }
  let res := s2.drawN 4
  let (player, dealer) := handsFromDrawn res.2
  let s7 := { res.1 with player := player, dealer := dealer }
  s7.resolveNaturals

/-- Deal a fresh hand: player, dealer upcard, player, dealer hole. -/
def dealHand (s : State) : State × Bool × Option Outcome :=
  let s0 := { s with handNumber := wrap32 (s.handNumber + 1) }
  let minimumRemaining := max s.config.cutCard 4
  if s0.shoe.length < minimumRemaining then
    let s1 := s0.reshuffleShoe
    let (s2, outcome) := s1.dealFrom
    (s2, true, outcome)
  else
    let (s2, outcome) := s0.dealFrom
    (s2, false, outcome)

/-- Whether the dealer must draw from this hand value. -/
def dealerShouldHit (rule : DealerRule) (v : HandValue) : Bool :=
  decide (v.total < 17) ||
    ((v.total == 17) && v.soft && rule.hitsSoft17Flag)

/-- Dealer draw loop with explicit fuel.  Reachable hands stop well within
this bound (hard total strictly increases until standing or busting). -/
def playDealerAux (s : State) : Nat → State
  | 0 => s
  | fuel + 1 =>
      if dealerShouldHit s.config.dealerRule s.dealer.value then
        let (card, s1) := s.drawCard
        playDealerAux { s1 with dealer := s1.dealer.push card } fuel
      else
        s

def playDealer (s : State) : State :=
  playDealerAux s 64

def settleOutcome (playerTotal dealerTotal : Nat) : Outcome :=
  if dealerTotal > 21 || playerTotal > dealerTotal then
    .playerWin
  else if playerTotal < dealerTotal then
    .dealerWin
  else
    .push

def playDealerAndSettle (s : State) : State × Outcome :=
  let s1 := s.playDealer
  let outcome := settleOutcome s1.player.value.total s1.dealer.value.total
  let s2 := s1.finish outcome
  (s2, outcome)

def hit (s : State) : State × Except Reject Event :=
  if s.status ≠ .playerTurn then
    (s, .error .handOver)
  else
    let (card, s1) := s.drawCard
    let player1 := s1.player.push card
    let s2 := { s1 with player := player1 }
    let v := player1.value
    if v.total > 21 then
      let s3 := s2.finish .dealerWin
      (s3, .ok (.hit card v (some .dealerWin)))
    else if v.total = 21 then
      let (s3, outcome) := s2.playDealerAndSettle
      (s3, .ok (.hit card v (some outcome)))
    else
      (s2, .ok (.hit card v none))

def stand (s : State) : State × Except Reject Event :=
  if s.status ≠ .playerTurn then
    (s, .error .handOver)
  else
    let (s1, outcome) := s.playDealerAndSettle
    (s1, .ok (.stand outcome))

def doubleDown (s : State) : State × Except Reject Event :=
  if s.status ≠ .playerTurn then
    (s, .error .handOver)
  else if !s.config.allowDoubleDown then
    (s, .error .doubleDownNotAllowed)
  else if s.player.cards.length ≠ 2 then
    (s, .error .cannotDouble)
  else
    let player1 := s.player.markDoubled
    let (card, s1) := s.drawCard
    let player2 := player1.push card
    let s2 := { s1 with player := player2 }
    let v := player2.value
    if v.total > 21 then
      let s3 := s2.finish .dealerWin
      (s3, .ok (.double card v .dealerWin))
    else
      let (s3, outcome) := s2.playDealerAndSettle
      (s3, .ok (.double card v outcome))

def startNextHand (s : State) : State × Except Reject Event :=
  if s.status ≠ .settled then
    (s, .error .handInProgress)
  else
    let (s1, reshuffled, outcome) := s.dealHand
    (s1, .ok (.nextHand s1.handNumber reshuffled s1.shoe.length outcome))

def apply (s : State) (a : Action) : State × Except Reject Event :=
  match a with
  | .hit => s.hit
  | .stand => s.stand
  | .doubleDown => s.doubleDown
  | .nextHand => s.startNextHand

def newHand (s : State) : State × Except Reject Event := s.startNextHand

def new (cfg : Config) : Except ConfigError State :=
  match cfg.validate with
  | .error e => .error e
  | .ok () =>
      let rng0 := SplitMix64.new cfg.seed
      let res := shuffle (freshShoe cfg.decks) rng0
      let base : State :=
        { config := cfg, rng := res.2, shoe := res.1,
          player := Hand.empty, dealer := Hand.empty,
          status := .playerTurn, outcome := none,
          handNumber := 0, shoeReshuffles := 0 }
      let (s1, _, _) := base.dealHand
      .ok s1

def newState (cfg : Config) : State :=
  match State.new cfg with
  | .ok s => s
  | .error _ => State.fallback cfg

end State

end LdltBlackjack
