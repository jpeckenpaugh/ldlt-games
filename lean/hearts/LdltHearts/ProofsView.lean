import LdltHearts.Basic
import LdltHearts.State
import LdltHearts.Hash
import LdltHearts.View
import LdltHearts.ProofsBasic
import LdltHearts.ProofsRules
import LdltHearts.ProofsGame

/-!
# Masked-view redaction proofs for `ldlt-hearts`
-/

namespace LdltHearts

open Game

@[simp] theorem maskedView_viewer (g : Game) (viewer : Seat) :
    (g.maskedView viewer).viewer = viewer := rfl

@[simp] theorem maskedView_phase (g : Game) (viewer : Seat) :
    (g.maskedView viewer).phase = g.phase := rfl

@[simp] theorem maskedView_dealer (g : Game) (viewer : Seat) :
    (g.maskedView viewer).dealer = g.dealer := rfl

@[simp] theorem maskedView_leader (g : Game) (viewer : Seat) :
    (g.maskedView viewer).leader = g.leader := rfl

@[simp] theorem maskedView_currentPlayer (g : Game) (viewer : Seat) :
    (g.maskedView viewer).currentPlayer = g.currentPlayer := rfl

@[simp] theorem maskedView_handNumber (g : Game) (viewer : Seat) :
    (g.maskedView viewer).handNumber = g.handNumber := rfl

@[simp] theorem maskedView_winningScore (g : Game) (viewer : Seat) :
    (g.maskedView viewer).winningScore = g.config.winningScore := rfl

@[simp] theorem maskedView_maxHands (g : Game) (viewer : Seat) :
    (g.maskedView viewer).maxHands = g.config.maxHands := rfl

@[simp] theorem maskedView_passingEnabled (g : Game) (viewer : Seat) :
    (g.maskedView viewer).passingEnabled = g.config.passingEnabled := rfl

@[simp] theorem maskedView_passDirection (g : Game) (viewer : Seat) :
    (g.maskedView viewer).passDirection = g.passDirection := rfl

@[simp] theorem maskedView_passSubmitted (g : Game) (viewer : Seat) :
    (g.maskedView viewer).passSubmitted = g.passSubmitted := rfl

@[simp] theorem maskedView_viewerPendingPass (g : Game) (viewer : Seat) :
    (g.maskedView viewer).viewerPendingPass = g.pendingPass viewer := rfl

@[simp] theorem maskedView_scores (g : Game) (viewer : Seat) :
    (g.maskedView viewer).scores = g.scores := rfl

@[simp] theorem maskedView_tricksWon (g : Game) (viewer : Seat) :
    (g.maskedView viewer).tricksWon = g.tricksWon := rfl

@[simp] theorem maskedView_pointsTaken (g : Game) (viewer : Seat) :
    (g.maskedView viewer).pointsTaken = g.pointsTaken := rfl

@[simp] theorem maskedView_heartsBroken (g : Game) (viewer : Seat) :
    (g.maskedView viewer).heartsBroken = g.heartsBroken := rfl

@[simp] theorem maskedView_handCount (g : Game) (viewer seat : Seat) :
    (g.maskedView viewer).handCount seat = (g.hand seat).len := rfl

@[simp] theorem maskedView_handCounts (g : Game) (viewer seat : Seat) :
    (g.maskedView viewer).handCounts seat = (g.hand seat).len := rfl

@[simp] theorem maskedView_viewerHand (g : Game) (viewer : Seat) :
    (g.maskedView viewer).viewerHand = g.hand viewer := rfl

@[simp] theorem maskedView_passedCards (g : Game) (viewer : Seat) :
    (g.maskedView viewer).passedCards = g.passedCards := rfl

@[simp] theorem maskedView_legalMoves (g : Game) (viewer : Seat) :
    (g.maskedView viewer).legalMoves = g.legalMovesFor viewer := rfl

@[simp] theorem maskedView_currentTrick (g : Game) (viewer : Seat) :
    (g.maskedView viewer).currentTrick = g.currentTrick := rfl

@[simp] theorem maskedView_trickHistory (g : Game) (viewer : Seat) :
    (g.maskedView viewer).trickHistory = g.trickHistory := rfl

@[simp] theorem maskedView_handResult (g : Game) (viewer : Seat) :
    (g.maskedView viewer).handResult = g.handResult := rfl

@[simp] theorem maskedView_isMatchOver (g : Game) (viewer : Seat) :
    (g.maskedView viewer).isMatchOver = g.isMatchOver := rfl

@[simp] theorem maskedView_winner (g : Game) (viewer : Seat) :
    (g.maskedView viewer).winner = g.winner := rfl

theorem maskedView_handIsVisible_iff (g : Game) (viewer seat : Seat) :
    (g.maskedView viewer).handIsVisible seat = true ↔ seat = viewer := by
  unfold MaskedView.handIsVisible
  constructor
  · intro h
    cases hb : (viewer == seat) with
    | false => simp [hb] at h
    | true => exact (beq_iff_eq.mp hb).symm
  · intro h
    have hb : (viewer == seat) = true := beq_iff_eq.mpr h.symm
    exact hb

theorem maskedView_handIsVisible_ne (g : Game) (viewer seat : Seat)
    (h : seat ≠ viewer) :
    (g.maskedView viewer).handIsVisible seat = false := by
  unfold MaskedView.handIsVisible
  have hbeq : (viewer == seat) = false := by
    cases hb : (viewer == seat) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb).symm h
  simp [hbeq]

theorem maskedView_viewerHand_mem_iff (g : Game) (viewer : Seat) (c : Card) :
    c ∈ (g.maskedView viewer).viewerHand.cards ↔ c ∈ (g.hand viewer).cards := by
  rw [maskedView_viewerHand]

theorem maskedView_otherHand_not_viewerHand (g : Game) (viewer other : Seat)
    (hdisj : HandsDisjoint g.hands) (hne : other ≠ viewer) (c : Card)
    (hc : c ∈ (g.maskedView viewer).viewerHand.cards) :
    c ∉ (g.hand other).cards := by
  have hc' : c ∈ (g.hand viewer).cards := (maskedView_viewerHand_mem_iff g viewer c).mp hc
  exact hdisj viewer other c (Ne.symm hne) hc'

theorem pendingPass_none_of_not_passing (g : Game) (s : Seat)
    (hphase : g.phase ≠ .passing) : g.pendingPass s = none := by
  unfold Game.pendingPass
  have hne : (g.phase != .passing) = true := by
    cases hb : (g.phase != .passing) with
    | false =>
        have heq : g.phase = .passing := by
          simpa [bne_eq_false_iff_eq] using hb
        exact absurd heq hphase
    | true => rfl
  simp [hne]

theorem pendingPass_none_of_not_submitted (g : Game) (s : Seat)
    (h : g.passSubmitted s = false) : g.pendingPass s = none := by
  unfold Game.pendingPass
  simp [h]

theorem maskedView_pendingPass_some_iff (g : Game) (viewer : Seat) (cards : List Card) :
    (g.maskedView viewer).viewerPendingPass = some cards ↔
      g.phase = .passing ∧ g.passSubmitted viewer = true ∧
        g.pendingPasses viewer = cards := by
  rw [maskedView_viewerPendingPass]
  unfold Game.pendingPass
  by_cases hphase : g.phase = .passing
  · by_cases hsub : g.passSubmitted viewer = true
    · simp [hphase, hsub]
    · simp [hphase, hsub]
  · have hne : (g.phase != .passing) = true := by
      cases hb : (g.phase != .passing) with
      | false =>
          have heq : g.phase = .passing := by
            simpa [bne_eq_false_iff_eq] using hb
          exact absurd heq hphase
      | true => rfl
    simp [hne, hphase]

theorem maskedView_pendingPass_none_of_not_passing (g : Game) (viewer : Seat)
    (hphase : g.phase ≠ .passing) :
    (g.maskedView viewer).viewerPendingPass = none := by
  rw [maskedView_viewerPendingPass]
  exact pendingPass_none_of_not_passing g viewer hphase

theorem maskedView_pendingPass_none_of_not_submitted (g : Game) (viewer : Seat)
    (hsub : g.passSubmitted viewer = false) :
    (g.maskedView viewer).viewerPendingPass = none := by
  rw [maskedView_viewerPendingPass]
  exact pendingPass_none_of_not_submitted g viewer hsub

theorem maskedView_pendingPass_ignores_other (g : Game) (viewer other : Seat)
    (hne : other ≠ viewer) (newPending : List Card) :
    let g2 := { g with pendingPasses := setSeat g.pendingPasses other newPending }
    (g.maskedView viewer).viewerPendingPass =
      (g2.maskedView viewer).viewerPendingPass := by
  intro g2
  rw [maskedView_viewerPendingPass, maskedView_viewerPendingPass]
  unfold Game.pendingPass
  have hne' : viewer ≠ other := Ne.symm hne
  have hset : g2.pendingPasses viewer = g.pendingPasses viewer := by
    unfold g2
    exact setSeat_other g.pendingPasses other viewer newPending hne'
  simp only [Game.pendingPass, hset]
  rfl

theorem maskedView_otherHand_only_count (g : Game) (viewer other : Seat) :
    (g.maskedView viewer).handCount other = (g.hand other).len := rfl

end LdltHearts
