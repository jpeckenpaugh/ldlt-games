import LdltCribbage.Proofs

/-!
# State-machine invariants

This module proves transition-level invariants of the deterministic Cribbage
model: rejection immutability, initial deal hand sizes, pegging count bounds,
count-end/reset facts, and discard hand/crib sizes. Global reachability
packaging of all invariants is intentionally kept transition-level; see
`README.md` for the exact scope.
-/

namespace LdltCribbage

open Game

/-! ## Rejection immutability -/

theorem applyWithState_error_unchanged (g : Game) (action : Action)
    (g' : Game) (e : IllegalMove)
    (h : g.applyWithState action = (g', .error e)) : g' = g := by
  unfold Game.applyWithState at h
  split at h
  · rename_i gok ev
    cases h
  · cases h
    rfl

theorem apply_match_over_rejected (g : Game) (action : Action)
    (h : g.winner.isSome) :
    g.apply action = .error .matchOver := by
  simp [Game.apply, h]

theorem apply_hand_complete_rejected (g : Game) (action : Action)
    (hw : g.winner.isSome = false) (h : g.phase = .handComplete) :
    g.apply action = .error .handComplete := by
  simp [Game.apply, hw, h]

theorem applyAs_hand_complete_rejected (g : Game) (seat : Seat) (action : Action)
    (hw : g.winner.isSome = false) (h : g.phase = .handComplete) :
    g.applyAs seat action = .error .handComplete := by
  simp [Game.applyAs, hw, h]

/-! ## Initial deal sizes -/

set_option maxRecDepth 200000 in
theorem dealFromPermutation_sizes (g : Game) (perm : List Card)
    (hnodup : perm.Nodup) (hlen : perm.length = 52) :
    ((dealFromPermutation g perm).hand .zero).length = 6 ∧
    ((dealFromPermutation g perm).hand .one).length = 6 ∧
    (dealFromPermutation g perm).crib.length = 0 ∧
    (dealFromPermutation g perm).keptHand .zero = [] ∧
    (dealFromPermutation g perm).keptHand .one = [] ∧
    (dealFromPermutation g perm).phase = .discard ∧
    (dealFromPermutation g perm).currentPlayer =
      some (dealFromPermutation g perm).dealer.other := by
  let first12 := perm.take 12
  have htakeNodup : first12.Nodup := (List.take_sublist 12 perm).nodup hnodup
  have htakeLen : first12.length = 12 := by
    simp [first12, List.length_take, hlen]
  have hpairs := splitPairs_spec first12
  have hpairNodup : ((splitPairs first12).1 ++ (splitPairs first12).2).Nodup :=
    List.Nodup.perm htakeNodup (List.Perm.symm hpairs.2.2)
  have hndAppend := List.nodup_append.mp hpairNodup
  have hnd1 : (splitPairs first12).1.Nodup := hndAppend.1
  have hnd2 : (splitPairs first12).2.Nodup := hndAppend.2.1
  have hlen1 : (sortCards (splitPairs first12).1).length = 6 := by
    rw [sortCards_length _ hnd1, hpairs.1, htakeLen]
  have hlen2 : (sortCards (splitPairs first12).2).length = 6 := by
    rw [sortCards_length _ hnd2, hpairs.2.1, htakeLen]
  unfold dealFromPermutation Game.hand
  dsimp only
  cases g.dealer <;> simp [pairGet, first12, hlen1, hlen2, Game.keptHand]

/-! ## Pegging go legality -/

theorem go_mustPlay_rejected (g : Game) (actor : Seat) (card : Card)
    (hmem : card ∈ g.hand actor)
    (hfit : g.runningCount + cardValue card ≤ 31) :
    g.go actor = .error (.mustPlay actor) := by
  unfold Game.go
  have hany : (g.hand actor).any
      (fun c => decide (g.runningCount + cardValue c ≤ 31)) = true := by
    rw [List.any_eq_true]
    exact ⟨card, hmem, by simp [hfit]⟩
  simp [hany]

/-! ## Pegging play-card count bounds and reset -/

theorem playCard_running_eq_or_zero (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome)
    (hmem : card ∈ g.hand actor)
    (hfit : g.runningCount + cardValue card ≤ 31)
    (h : g.playCard actor card = .ok (g', out)) :
    g'.runningCount = g.runningCount + cardValue card ∨
      g'.runningCount = 0 := by
  have hc : (g.hand actor).contains card = true := List.contains_iff.mpr hmem
  have hnot : ¬ g.runningCount + cardValue card > 31 := by omega
  unfold Game.playCard at h
  simp only [hc, Bool.not_true, if_false, hnot] at h
  repeat' split at h
  all_goals try cases h
  all_goals simp_all [Game.finishHandNow, Game.beginShow, Game.resetCount]

theorem playCard_running_le (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome)
    (hcount : g.runningCount ≤ 31)
    (hmem : card ∈ g.hand actor)
    (hfit : g.runningCount + cardValue card ≤ 31)
    (h : g.playCard actor card = .ok (g', out)) :
    g'.runningCount ≤ 31 := by
  have hrun := playCard_running_eq_or_zero g actor card g' out hmem hfit h
  omega


theorem beginShow_runningCount (g : Game) :
    (g.beginShow).runningCount = 0 := rfl

theorem beginShow_goSaid (g : Game) :
    (g.beginShow).goSaid = (false, false) := rfl

theorem beginShow_roundLastPlayer (g : Game) :
    (g.beginShow).roundLastPlayer = none := rfl

theorem resetCount_runningCount (g : Game) (leader : Seat) :
    (g.resetCount leader).runningCount = 0 := rfl

theorem resetCount_goSaid (g : Game) (leader : Seat) :
    (g.resetCount leader).goSaid = (false, false) := rfl

theorem resetCount_roundLastPlayer (g : Game) (leader : Seat) :
    (g.resetCount leader).roundLastPlayer = none := rfl

theorem discard_success_sizes (g : Game) (actor : Seat) (first second : Card)
    (g' : Game) (out : Outcome)
    (hnodup : (g.hand actor).Nodup)
    (hfirst : first ∈ g.hand actor)
    (hsecond : second ∈ g.hand actor)
    (hne : first ≠ second)
    (hcrib1 : first ∉ g.crib)
    (hcrib2 : second ∉ g.crib)
    (h : g.discard actor first second = .ok (g', out)) :
    (g'.hand actor).length = (g.hand actor).length - 2 ∧
      g'.keptHand actor = g'.hand actor ∧
      g'.crib.length = g.crib.length + 2 := by
  have hc1 : (g.hand actor).contains first = true := List.contains_iff.mpr hfirst
  have hc2 : (g.hand actor).contains second = true := List.contains_iff.mpr hsecond
  have hrm1 : (listRemove first (g.hand actor)).length =
      (g.hand actor).length - 1 := listRemove_length_mem first _ hfirst
  have hsecondIn : second ∈ listRemove first (g.hand actor) :=
    (listRemove_of_ne first second (g.hand actor) hne.symm).mpr hsecond
  have hrm2 : (listRemove second (listRemove first (g.hand actor))).length =
      (listRemove first (g.hand actor)).length - 1 :=
    listRemove_length_mem second _ hsecondIn
  have hlenpos : 1 ≤ (g.hand actor).length := List.length_pos_of_mem hfirst
  have hcrib1len : (insertSorted first g.crib).length = g.crib.length + 1 :=
    insertSorted_length_not_mem first g.crib hcrib1
  have hsecondNotIns : second ∉ insertSorted first g.crib := by
    intro hm
    have := (insertSorted_mem first second g.crib).mp hm
    rcases this with hx | hx
    · exact hne hx.symm
    · exact hcrib2 hx
  have hcrib2len : (insertSorted second (insertSorted first g.crib)).length =
      g.crib.length + 2 := by
    rw [insertSorted_length_not_mem second _ hsecondNotIns, hcrib1len]
  unfold Game.discard at h
  simp only [hc1, hc2, Bool.not_true, if_false, hne] at h
  repeat' split at h
  all_goals try cases h
  all_goals
    cases actor <;>
    simp_all [Game.hand, Game.keptHand, Game.finishHandNow, Game.buildHandResult, pairGet, pairSet, hrm1, hrm2, hcrib2len]
  all_goals try omega

end LdltCribbage
