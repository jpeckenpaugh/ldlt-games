import Std
import LdltHearts.State

/-!
# Viewer-specific masked views

Mirrors `crates/ldlt-hearts/src/view.rs`.  The structure stores only the
viewer's own hand and own pending pass, public table state, public histories,
and the viewer's legal moves.  Other hands appear only as counts, other
pending pass selections are absent, and no seed or RNG state is stored.
-/

namespace LdltHearts

structure MaskedView where
  viewer : Seat
  phase : Phase
  dealer : Seat
  leader : Option Seat
  currentPlayer : Option Seat
  handNumber : Nat
  winningScore : Nat
  maxHands : Nat
  passingEnabled : Bool
  passDirection : PassDirection
  passSubmitted : Seat → Bool
  viewerPendingPass : Option (List Card)
  scores : Scores
  tricksWon : Scores
  pointsTaken : Scores
  heartsBroken : Bool
  handCounts : Scores
  viewerHand : Hand
  passedCards : Option PassedCards
  legalMoves : List Action
  currentTrick : Trick
  trickHistory : List TrickRecord
  handResult : Option HandResult
  isMatchOver : Bool
  winner : Option Seat

namespace MaskedView

def handCount (v : MaskedView) (s : Seat) : Nat := v.handCounts s

def handIsVisible (v : MaskedView) (s : Seat) : Bool := v.viewer == s

def build (g : Game) (viewer : Seat) : MaskedView :=
  let handCounts : Scores := fun s => (g.hand s).len
  { viewer := viewer
    phase := g.phase
    dealer := g.dealer
    leader := g.leader
    currentPlayer := g.currentPlayer
    handNumber := g.handNumber
    winningScore := g.config.winningScore
    maxHands := g.config.maxHands
    passingEnabled := g.config.passingEnabled
    passDirection := g.passDirection
    passSubmitted := g.passSubmitted
    viewerPendingPass := g.pendingPass viewer
    scores := g.scores
    tricksWon := g.tricksWon
    pointsTaken := g.pointsTaken
    heartsBroken := g.heartsBroken
    handCounts := handCounts
    viewerHand := g.hand viewer
    passedCards := g.passedCards
    legalMoves := g.legalMovesFor viewer
    currentTrick := g.currentTrick
    trickHistory := g.trickHistory
    handResult := g.handResult
    isMatchOver := g.isMatchOver
    winner := g.winner }

end MaskedView

def Game.maskedView (g : Game) (viewer : Seat) : MaskedView :=
  MaskedView.build g viewer

end LdltHearts
