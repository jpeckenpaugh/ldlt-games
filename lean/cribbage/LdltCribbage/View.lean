import LdltCribbage.Game

/-!
# Viewer-specific masked views

Mirrors `crates/ldlt-cribbage/src/view.rs` and proves the phased redaction
obligations: opponent cards and crib identities are absent before their reveal
points, and the starter is absent during discards.
-/

namespace LdltCribbage

structure MaskedView where
  viewer : Seat
  phase : Phase
  dealer : Seat
  currentPlayer : Option Seat
  handNumber : Nat
  winningScore : Nat
  scores : Nat × Nat
  runningCount : Nat
  starter : Option Card
  viewerHand : List Card
  viewerKeptHand : List Card
  opponentHandCount : Nat
  opponentHand : Option (List Card)
  cribCount : Nat
  crib : Option (List Card)
  pegging : List PegPlay
  showStage : Option ShowStage
  handResult : Option HandResult
  winner : Option Seat
  isMatchOver : Bool
  legalMoves : List Action
  deriving DecidableEq, BEq, Repr, Inhabited

namespace MaskedView

def showOrDone (g : Game) : Bool :=
  decide (g.phase = .show ∨ g.phase = .handComplete)

def cribRevealed (g : Game) : Bool :=
  decide (g.phase = .handComplete ∨
    (g.phase = .show ∧ g.showStage = some .crib))

def build (g : Game) (viewer : Seat) : MaskedView :=
  let opponent := viewer.other
  let viewerHand :=
    if showOrDone g then g.keptHand viewer else g.hand viewer
  let opponentHand :=
    if showOrDone g then some (g.keptHand opponent) else none
  let crib := if cribRevealed g then some g.crib else none
  { viewer := viewer
    phase := g.phase
    dealer := g.dealer
    currentPlayer := g.currentPlayer
    handNumber := g.handNumber
    winningScore := g.config.winningScore
    scores := g.scores
    runningCount := g.runningCount
    starter := g.starter?
    viewerHand := viewerHand
    viewerKeptHand := g.keptHand viewer
    opponentHandCount := (g.hand opponent).length
    opponentHand := opponentHand
    cribCount := g.crib.length
    crib := crib
    pegging := g.pegging
    showStage := g.showStage
    handResult := g.handResult
    winner := g.winner
    isMatchOver := g.winner.isSome
    legalMoves := g.legalMovesFor viewer }

def peggingSequence (v : MaskedView) : List PegPlay := v.pegging

def handCount (v : MaskedView) (seat : Seat) : Nat :=
  if seat = v.viewer then v.viewerHand.length
  else
    match v.opponentHand with
    | some h => h.length
    | none => v.opponentHandCount

def handIsVisible (v : MaskedView) (seat : Seat) : Bool :=
  (seat == v.viewer) || v.opponentHand.isSome

def cribIsRevealed (v : MaskedView) : Bool := v.crib.isSome

/-! ## Phased redaction proofs -/

theorem opponentHand_none_of_hidden (g : Game) (viewer : Seat)
    (h1 : g.phase ≠ .show) (h2 : g.phase ≠ .handComplete) :
    (build g viewer).opponentHand = none := by
  simp [build, showOrDone, h1, h2]

theorem opponentHand_none_discard (g : Game) (viewer : Seat)
    (h : g.phase = .discard) :
    (build g viewer).opponentHand = none := by
  apply opponentHand_none_of_hidden g viewer <;> simp [h]

theorem opponentHand_none_pegging (g : Game) (viewer : Seat)
    (h : g.phase = .pegging) :
    (build g viewer).opponentHand = none := by
  apply opponentHand_none_of_hidden g viewer <;> simp [h]

theorem opponentHand_revealed_show (g : Game) (viewer : Seat)
    (h : g.phase = .show) :
    (build g viewer).opponentHand = some (g.keptHand viewer.other) := by
  simp [build, showOrDone, h]

theorem opponentHand_revealed_complete (g : Game) (viewer : Seat)
    (h : g.phase = .handComplete) :
    (build g viewer).opponentHand = some (g.keptHand viewer.other) := by
  simp [build, showOrDone, h]

theorem crib_none_of_hidden (g : Game) (viewer : Seat)
    (h1 : g.phase ≠ .handComplete)
    (h2 : ¬ (g.phase = .show ∧ g.showStage = some .crib)) :
    (build g viewer).crib = none := by
  simp [build, cribRevealed, h1, h2]

theorem crib_none_discard (g : Game) (viewer : Seat) (h : g.phase = .discard) :
    (build g viewer).crib = none := by
  apply crib_none_of_hidden g viewer <;> simp [h]

theorem crib_none_pegging (g : Game) (viewer : Seat) (h : g.phase = .pegging) :
    (build g viewer).crib = none := by
  apply crib_none_of_hidden g viewer <;> simp [h]

theorem crib_none_show_before_crib_stage (g : Game) (viewer : Seat)
    (h : g.phase = .show) (hs : g.showStage ≠ some .crib) :
    (build g viewer).crib = none := by
  apply crib_none_of_hidden g viewer
  · simp [h]
  · intro hc; exact hs hc.2

theorem crib_revealed_at_crib_stage (g : Game) (viewer : Seat)
    (h : g.phase = .show) (hs : g.showStage = some .crib) :
    (build g viewer).crib = some g.crib := by
  simp [build, cribRevealed, h, hs]

theorem crib_revealed_complete (g : Game) (viewer : Seat)
    (h : g.phase = .handComplete) :
    (build g viewer).crib = some g.crib := by
  simp [build, cribRevealed, h]

theorem starter_none_discard (g : Game) (viewer : Seat)
    (h : g.phase = .discard) :
    (build g viewer).starter = none := by
  simp [build, Game.starter?, h]

theorem starter_revealed_after_discard (g : Game) (viewer : Seat)
    (h : g.phase ≠ .discard) :
    (build g viewer).starter = some g.starter := by
  simp [build, Game.starter?, h]

theorem viewerHand_own_discard_pegging (g : Game) (viewer : Seat)
    (h : ¬ (g.phase = .show ∨ g.phase = .handComplete)) :
    (build g viewer).viewerHand = g.hand viewer := by
  simp [build, showOrDone, h]

theorem viewerHand_own_show_complete (g : Game) (viewer : Seat)
    (h : g.phase = .show ∨ g.phase = .handComplete) :
    (build g viewer).viewerHand = g.keptHand viewer := by
  simp [build, showOrDone, h]

theorem build_legalMoves (g : Game) (viewer : Seat) :
    (build g viewer).legalMoves = g.legalMovesFor viewer := rfl

theorem build_no_seed (g : Game) (viewer : Seat) :
    (build g viewer).handNumber = g.handNumber ∧
    (build g viewer).scores = g.scores ∧
    (build g viewer).opponentHandCount = (g.hand viewer.other).length := by
  simp [build]

end MaskedView

end LdltCribbage
