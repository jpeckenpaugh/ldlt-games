import LdltHearts.Basic
import LdltHearts.Rng
import LdltHearts.State
import LdltHearts.Hash
import LdltHearts.ProofsBasic
import LdltHearts.ProofsRules

/-!
# Rejection immutability, error precedence, and golden vectors

`native_decide` is used only for the concrete seed-42 full state-hash golden
witness (kernel reduction of the UInt64 hash exceeds default recursion depth);
all structural and golden shuffle/SplitMix facts are kernel-checked.
-/

namespace LdltHearts

open Game

theorem finishTransition_error_unchanged (g : Game) (action : Action) (e : IllegalMove)
    (h : (finishTransition g action).2 = .error e) :
    (finishTransition g action).1 = g := by
  unfold finishTransition at h ⊢
  split at h
  · rfl
  · simp at h

theorem finishTransitionAs_error_unchanged (g : Game) (seat : Seat) (action : Action)
    (e : IllegalMove) (h : (finishTransitionAs g seat action).2 = .error e) :
    (finishTransitionAs g seat action).1 = g := by
  unfold finishTransitionAs at h ⊢
  split at h
  · rfl
  · simp at h

theorem apply_matchOver (g : Game) (action : Action) (h : g.isMatchOver = true) :
    LdltHearts.apply g action = .error .matchOver := by
  unfold LdltHearts.apply finishTransition applyRaw
  simp [h]

theorem applyAs_matchOver (g : Game) (seat : Seat) (action : Action)
    (h : g.isMatchOver = true) :
    LdltHearts.applyAs g seat action = .error .matchOver := by
  unfold LdltHearts.applyAs finishTransitionAs applyAsRaw
  simp [h]

theorem apply_handComplete (g : Game) (action : Action)
    (hmo : g.isMatchOver = false) (hph : g.phase = .handComplete) :
    LdltHearts.apply g action = .error .handComplete := by
  unfold LdltHearts.apply finishTransition applyRaw
  simp [hmo, hph]

theorem applyAs_handComplete (g : Game) (seat : Seat) (action : Action)
    (hmo : g.isMatchOver = false) (hph : g.phase = .handComplete) :
    LdltHearts.applyAs g seat action = .error .handComplete := by
  unfold LdltHearts.applyAs finishTransitionAs applyAsRaw
  simp [hmo, hph]

theorem applyAs_notYourTurn (g : Game) (seat cur : Seat) (action : Action)
    (hmo : g.isMatchOver = false) (hph : g.phase ≠ .handComplete)
    (hcur : g.currentPlayer = some cur) (hne : seat ≠ cur) :
    LdltHearts.applyAs g seat action = .error (.notYourTurn cur seat) := by
  unfold LdltHearts.applyAs finishTransitionAs applyAsRaw
  have hnot : (seat != cur) = true := bne_iff_ne.mpr hne
  simp [hmo, hph, hcur, hnot]

theorem apply_passing_playCard_notAllowed (g : Game) (actor : Seat) (card : Card)
    (hmo : g.isMatchOver = false) (hph : g.phase = .passing)
    (hcur : g.currentPlayer = some actor) :
    LdltHearts.apply g (.playCard card) =
      .error (.actionNotAllowed .passing (.playCard card)) := by
  unfold LdltHearts.apply finishTransition applyRaw applyForCurrentRaw
  simp [hmo, hph, hcur]

theorem apply_playing_pass_notAllowed (g : Game) (actor : Seat) (a b c : Card)
    (hmo : g.isMatchOver = false) (hph : g.phase = .playing)
    (hcur : g.currentPlayer = some actor) :
    LdltHearts.apply g (.pass a b c) =
      .error (.actionNotAllowed .playing (.pass a b c)) := by
  unfold LdltHearts.apply finishTransition applyRaw applyForCurrentRaw
  simp [hmo, hph, hcur]

theorem passCards_duplicate_first (g : Game) (actor : Seat) (a b c : Card)
    (heq : a = b ∨ a = c) :
    Game.passCards g actor a b c = .error (.duplicatePassCard actor a) := by
  unfold Game.passCards
  simp [heq]

theorem passCards_cardNotInHand_first (g : Game) (actor : Seat) (a b c : Card)
    (hdup : ¬(a = b ∨ a = c ∨ b = c))
    (hnot : a ∉ (g.hand actor).cards) :
    Game.passCards g actor a b c = .error (.cardNotInHand actor a) := by
  have hab : a ≠ b := fun h => hdup (Or.inl h)
  have hac : a ≠ c := fun h => hdup (Or.inr (Or.inl h))
  have hbc : b ≠ c := fun h => hdup (Or.inr (Or.inr h))
  have hcontains : (g.hand actor).contains a = false := by
    cases hb : (g.hand actor).contains a with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hb) hnot
  unfold Game.passCards
  simp [hab, hac, hbc, hcontains]

theorem startNextHand_matchOver (g : Game) (seed : Nat) (h : g.isMatchOver = true) :
    Game.startNextHand g seed = .error .matchOver := by
  unfold Game.startNextHand
  simp [h]

theorem startNextHand_handInProgress (g : Game) (seed : Nat)
    (hmo : g.isMatchOver = false) (hph : g.phase ≠ .handComplete) :
    Game.startNextHand g seed = .error .handInProgress := by
  unfold Game.startNextHand
  simp [hmo, hph]

theorem dealWithPermutation_matchOver (g : Game) (cards : List Card)
    (h : g.isMatchOver = true) :
    Game.dealWithPermutation g cards = .error .matchOver := by
  unfold Game.dealWithPermutation
  simp [h]

theorem validatePermutationList_wrongCount (cards : List Card)
    (h : cards.length ≠ 52) :
    Game.validatePermutationList cards = .error (.wrongCardCount cards.length) := by
  unfold Game.validatePermutationList
  have hbeq : (cards.length != 52) = true := bne_iff_ne.mpr h
  simp [hbeq]

theorem validatePermutationList_duplicate (cards : List Card) (c : Card)
    (hlen : cards.length = 52) (hdup : Game.findDuplicate cards = some c) :
    Game.validatePermutationList cards = .error (.duplicateCard c) := by
  unfold Game.validatePermutationList
  have hbeq : (cards.length != 52) = false := by
    have : (cards.length == 52) = true := beq_iff_eq.mpr hlen
    simpa using this
  simp [hbeq, hdup]

theorem dealWithPermutation_duplicate (g : Game) (cards : List Card) (c : Card)
    (hmo : g.isMatchOver = false) (hlen : cards.length = 52)
    (hdup : Game.findDuplicate cards = some c) :
    Game.dealWithPermutation g cards = .error (.duplicateCard c) := by
  unfold Game.dealWithPermutation
  simp [hmo, validatePermutationList_duplicate cards c hlen hdup]

set_option maxRecDepth 10000 in
theorem shuffle_seed0_prefix :
    ((shuffledPermutation 0).map Fin.val).take 8 =
      [46, 36, 8, 40, 14, 24, 44, 9] := by
  decide

set_option maxRecDepth 10000 in
theorem shuffle_seed0_suffix :
    (((shuffledPermutation 0).map Fin.val).drop 44) =
      [51, 3, 32, 43, 18, 29, 12, 35] := by
  decide

set_option maxRecDepth 10000 in
theorem shuffle_seed42_prefix :
    ((shuffledPermutation 42).map Fin.val).take 8 =
      [6, 28, 12, 39, 40, 0, 26, 25] := by
  decide

set_option maxRecDepth 10000 in
theorem shuffle_seed42_suffix :
    (((shuffledPermutation 42).map Fin.val).drop 44) =
      [23, 11, 2, 34, 37, 8, 10, 9] := by
  decide

theorem splitmix_seed0_first :
    (SplitMix64.new 0).nextU64.1 = 0xE220A8397B1DCDAF := by
  decide

theorem splitmix_seed42_first :
    (SplitMix64.new 42).nextU64.1 = 0xBDD732262FEB6E95 := by
  decide

theorem initial_state_hash_seed42 :
    (Game.new (Config.new 42)).stateHash = 0xa91c1c5933b23031 := by
  native_decide

end LdltHearts
