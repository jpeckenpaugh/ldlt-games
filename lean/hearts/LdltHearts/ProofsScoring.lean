import LdltHearts.Basic
import LdltHearts.State
import LdltHearts.Hash
import LdltHearts.View
import LdltHearts.ProofsBasic
import LdltHearts.ProofsRules
import LdltHearts.ProofsGame

/-!
# Scoring, shooting-the-moon, and match-end proofs for `ldlt-hearts`
-/

namespace LdltHearts

open Game

def sumSeat (f : Seat → Nat) : Nat :=
  f .zero + f .one + f .two + f .three

theorem sumSeat_congr {f g : Seat → Nat} (h : ∀ s, f s = g s) :
    sumSeat f = sumSeat g := by
  simp [sumSeat, h]

theorem scoreHand_shooter_none_total (g : Game)
    (hshooter : findShooter g.pointsTaken = none) :
    sumSeat (Game.scoreHand g).2.scoreDeltas = sumSeat g.pointsTaken := by
  apply sumSeat_congr
  exact (scoreHand_shooter_none_deltas g hshooter).2

theorem scoreHand_shooter_none_26 (g : Game)
    (hshooter : findShooter g.pointsTaken = none)
    (hsum : sumSeat g.pointsTaken = 26) :
    sumSeat (Game.scoreHand g).2.scoreDeltas = 26 := by
  rw [scoreHand_shooter_none_total g hshooter, hsum]

theorem scoreHand_moon_addToOpponents_shooter_delta (g : Game) (sh : Seat)
    (hshooter : findShooter g.pointsTaken = some sh)
    (hrule : g.config.moonRule = .addToOpponents) :
    (Game.scoreHand g).2.scoreDeltas sh = 0 ∧
      (∀ s, s ≠ sh → (Game.scoreHand g).2.scoreDeltas s = 26) := by
  have h := scoreHand_shooter_some_deltas g sh hshooter
  exact h.2.1 hrule

theorem scoreHand_moon_addToOpponents_sum (g : Game) (sh : Seat)
    (hshooter : findShooter g.pointsTaken = some sh)
    (hrule : g.config.moonRule = .addToOpponents) :
    sumSeat (Game.scoreHand g).2.scoreDeltas = 78 := by
  have h := (scoreHand_shooter_some_deltas g sh hshooter).2.1 hrule
  have h0 : (Game.scoreHand g).2.scoreDeltas sh = 0 := h.1
  have hne : ∀ s, s ≠ sh → (Game.scoreHand g).2.scoreDeltas s = 26 := h.2
  cases sh with
  | zero =>
      simp [sumSeat, hne .one (by decide), hne .two (by decide),
        hne .three (by decide), h0]
  | one =>
      simp [sumSeat, hne .zero (by decide), hne .two (by decide),
        hne .three (by decide), h0]
  | two =>
      simp [sumSeat, hne .zero (by decide), hne .one (by decide),
        hne .three (by decide), h0]
  | three =>
      simp [sumSeat, hne .zero (by decide), hne .one (by decide),
        hne .two (by decide), h0]

theorem scoreHand_moon_addToShooter_shooter_delta (g : Game) (sh : Seat)
    (hshooter : findShooter g.pointsTaken = some sh)
    (hrule : g.config.moonRule = .addToShooter) :
    (Game.scoreHand g).2.scoreDeltas sh = 26 ∧
      (∀ s, s ≠ sh → (Game.scoreHand g).2.scoreDeltas s = 0) := by
  have h := scoreHand_shooter_some_deltas g sh hshooter
  exact h.2.2 hrule

theorem scoreHand_moon_addToShooter_sum (g : Game) (sh : Seat)
    (hshooter : findShooter g.pointsTaken = some sh)
    (hrule : g.config.moonRule = .addToShooter) :
    sumSeat (Game.scoreHand g).2.scoreDeltas = 26 := by
  have h := (scoreHand_shooter_some_deltas g sh hshooter).2.2 hrule
  have h0 : (Game.scoreHand g).2.scoreDeltas sh = 26 := h.1
  have hne : ∀ s, s ≠ sh → (Game.scoreHand g).2.scoreDeltas s = 0 := h.2
  cases sh with
  | zero =>
      simp [sumSeat, hne .one (by decide), hne .two (by decide),
        hne .three (by decide), h0]
  | one =>
      simp [sumSeat, hne .zero (by decide), hne .two (by decide),
        hne .three (by decide), h0]
  | two =>
      simp [sumSeat, hne .zero (by decide), hne .one (by decide),
        hne .three (by decide), h0]
  | three =>
      simp [sumSeat, hne .zero (by decide), hne .one (by decide),
        hne .two (by decide), h0]

theorem scoreHand_shooter_points (g : Game) (sh : Seat)
    (hshooter : findShooter g.pointsTaken = some sh) :
    g.pointsTaken sh = 26 :=
  findShooter_some_points g.pointsTaken sh hshooter

theorem winner_none_of_not_over (g : Game) (h : g.isMatchOver = false) :
    g.winner = none := by
  unfold Game.winner
  simp [h]

theorem winner_some_of_over (g : Game) (h : g.isMatchOver = true) :
    g.winner = some (lowestScoreSeat g.scores) := by
  unfold Game.winner
  simp [h]

theorem winner_is_lowest (g : Game) (w : Seat) (h : g.winner = some w) :
    ∀ t, g.scores w ≤ g.scores t := by
  have hs := (winner_spec g w h).2.2
  simpa using hs

theorem winner_tie_break (g : Game) (w : Seat) (h : g.winner = some w)
    (t : Seat) (hne : t ≠ w) :
    g.scores w < g.scores t ∨
    (g.scores w = g.scores t ∧ w.index < t.index) := by
  have hw := (winner_spec g w h).2.1
  have hspec := (lowestScoreSeat_spec g.scores).2 t (by rw [← hw]; exact hne)
  simpa [hw] using hspec

theorem scoreHand_result_matchOver (g : Game) :
    (Game.scoreHand g).2.matchOver = (Game.scoreHand g).1.isMatchOver := by
  unfold Game.scoreHand
  rfl

theorem scoreHand_result_winner (g : Game) :
    (Game.scoreHand g).2.winner = (Game.scoreHand g).1.winner := by
  unfold Game.scoreHand
  rfl

theorem scoreHand_result_scores (g : Game) :
    (Game.scoreHand g).2.scores = (Game.scoreHand g).1.scores := by
  unfold Game.scoreHand
  rfl

end LdltHearts
