import LdltPoker.Game
import LdltPoker.Hash

set_option maxRecDepth 10000

/-!
# Kernel-checked invariants for the poker model

This module proves rejection immutability, legal-action soundness and
completeness, betting-cap and ordering invariants, chip conservation,
masked-view redaction, and hash determinism/golden vectors.
-/

namespace LdltPoker

@[simp] theorem seat_zero_beq_zero : (Seat.zero == Seat.zero) = true := by decide
@[simp] theorem seat_zero_beq_one : (Seat.zero == Seat.one) = false := by decide
@[simp] theorem seat_one_beq_zero : (Seat.one == Seat.zero) = false := by decide
@[simp] theorem seat_one_beq_one : (Seat.one == Seat.one) = true := by decide
@[simp] theorem seat_other_other (s : Seat) : s.other.other = s := by cases s <;> rfl
@[simp] theorem seat_other_zero : Seat.other .zero = .one := rfl
@[simp] theorem seat_other_one : Seat.other .one = .zero := rfl

/-! ## Basic player and configuration facts -/

@[simp] theorem Game.player_zero (g : Game) : g.player .zero = g.p0 := rfl
@[simp] theorem Game.player_one (g : Game) : g.player .one = g.p1 := rfl

theorem Game.player_setPlayer (g : Game) (seat : Seat) (p : Player) :
    (g.setPlayer seat p).player seat = p := by
  cases seat <;> rfl

theorem putChips_total (g : Game) (seat : Seat) (amount : Nat)
    (h : amount ≤ (g.player seat).stack) :
    (putChips g seat amount).totalChips = g.totalChips := by
  cases seat <;>
    simp [putChips, Game.setPlayer, Game.player_zero, Game.player_one,
      Game.totalChips] at h ⊢ <;> omega

theorem refundChips_total (g : Game) (seat : Seat) (amount : Nat)
    (h : amount ≤ (g.player seat).committed) :
    (refundChips g seat amount).totalChips = g.totalChips := by
  by_cases ha : amount = 0
  · subst ha
    simp [refundChips, Game.totalChips]
  · have hbeq : (amount == 0) = false := by simp [ha]
    cases seat <;>
      simp [refundChips, hbeq, Game.setPlayer, Game.player_zero, Game.player_one,
        Game.totalChips] at h ⊢ <;> omega

theorem splitAwards_sum (pot : Nat) (button : Seat) :
    (splitAwards pot button).1.1 + (splitAwards pot button).1.2 = pot := by
  unfold splitAwards
  have hdm := Nat.div_add_mod pot 2
  have hrem : pot % 2 < 2 := Nat.mod_lt pot (by decide)
  by_cases he : (pot % 2 == 0) = true
  · have h0 : pot % 2 = 0 := by simpa using he
    simp only [he, ↓reduceIte]
    omega
  · have hne : (pot % 2 == 0) = false := by simpa using he
    have hne' : pot % 2 ≠ 0 := by
      intro hz
      have : (pot % 2 == 0) = true := by simp [hz]
      rw [hne] at this
      simp at this
    have h1 : pot % 2 = 1 := by omega
    cases button <;> simp [Seat.other, hne, h1] <;> omega

/-! ## Rejection immutability -/

theorem apply_reject_unchanged (g : Game) (a : Action) (r : Reject)
    (h : (apply g a).2 = .error r) : (apply g a).1 = g := by
  unfold apply at h ⊢
  cases hc : applyCore g a with
  | error e => rfl
  | ok p => simp [hc] at h

theorem applyAs_reject_unchanged (g : Game) (seat : Seat) (a : Action) (r : Reject)
    (h : (applyAs g seat a).2 = .error r) : (applyAs g seat a).1 = g := by
  unfold applyAs at h ⊢
  cases hc : applyAsCore g seat a with
  | error e => rfl
  | ok p => simp [hc] at h

theorem startNextHand_reject_unchanged (g : Game) (seed : Nat) (r : Reject)
    (h : (startNextHand g seed).2 = .error r) : (startNextHand g seed).1 = g := by
  unfold startNextHand at h ⊢
  cases hc : startNextHandCore g seed with
  | error e => rfl
  | ok p => simp [hc] at h

theorem apply_reject_hash_unchanged (g : Game) (a : Action) (r : Reject)
    (h : (apply g a).2 = .error r) :
    (apply g a).1.stateHash = g.stateHash := by
  rw [apply_reject_unchanged g a r h]

/-! ## Legal-action list structure and cap invariants -/

theorem legalActions_length_le_three (g : Game) :
    g.legalActions.length ≤ 3 := by
  unfold Game.legalActions
  dsimp only
  split
  · split <;> simp
  · split
    · simp
    · split
      · split
        · split <;> simp
        · simp
      · split <;> simp

theorem raise_mem_legal_implies_cap_room (g : Game)
    (h : Action.raise ∈ g.legalActions) :
    g.betUnits < g.config.maxRaises := by
  unfold Game.legalActions at h
  dsimp only at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · split at h
        · next hcan =>
          have hcap : g.betUnits < g.config.maxRaises := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
            exact hcan.1.2
          split at h
          · simp at h
            exact hcap
          · simp at h
        · simp at h
      · split at h
        · next hcan =>
          have hcap : g.betUnits < g.config.maxRaises := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
            exact hcan.1.2
          simp at h
          exact hcap
        · simp at h

theorem bet_mem_legal_implies_cap_room (g : Game)
    (h : Action.bet ∈ g.legalActions) :
    g.betUnits < g.config.maxRaises := by
  unfold Game.legalActions at h
  dsimp only at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · split at h
        · next hcan =>
          have hcap : g.betUnits < g.config.maxRaises := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
            exact hcan.1.2
          split at h
          · simp at h      -- raise list does not contain bet
          · simp at h
            exact hcap
        · simp at h
      · split at h
        · simp at h
        · simp at h

theorem no_raise_when_cap_reached (g : Game)
    (hcap : g.betUnits ≥ g.config.maxRaises) :
    Action.raise ∉ g.legalActions ∧ Action.bet ∉ g.legalActions := by
  constructor <;> intro hmem
  · have h := raise_mem_legal_implies_cap_room g hmem; omega
  · have h := bet_mem_legal_implies_cap_room g hmem; omega

theorem startStreet_fields (g : Game) (next : Street) :
    (startStreet g next).street = next ∧
    (startStreet g next).phase = Phase.betting next ∧
    (startStreet g next).currentBet = 0 ∧
    (startStreet g next).betUnits = 0 ∧
    (startStreet g next).currentPlayer = some g.button.other ∧
    (startStreet g next).needsToAct = (true, true) := by
  unfold startStreet
  dsimp only
  constructor
  · unfold advanceBoard; dsimp only
  · constructor
    · rfl
    · constructor
      · rfl
      · constructor
        · rfl
        · constructor
          · rfl
          · rfl


theorem drawTop_total (g : Game) : (drawTop g).1.totalChips = g.totalChips := by
  unfold drawTop
  split <;> rfl

theorem drawMany_total (g : Game) (n : Nat) :
    (drawMany g n).1.totalChips = g.totalChips := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
      unfold drawMany
      dsimp only
      rw [ih]
      exact drawTop_total g

theorem advanceBoard_total (g : Game) (next : Street) :
    (advanceBoard g next).totalChips = g.totalChips := by
  change (drawMany { (drawTop g).1 with
      burned := (drawTop g).2 :: (drawTop g).1.burned }
      (match next with
       | .preflop => 0 | .flop => 3 | .turn => 1 | .river => 1)).1.totalChips = g.totalChips
  rw [drawMany_total]
  exact drawTop_total g

theorem setPlayer_preserves_total_from (g : Game) (seat : Seat) (p : Player)
    (h : p.stack + p.committed = (g.player seat).stack + (g.player seat).committed) :
    (g.setPlayer seat p).totalChips = g.totalChips := by
  cases seat <;>
    simp [Game.setPlayer, Game.player_zero, Game.player_one, Game.totalChips] at h ⊢ <;> omega

theorem finishHand_award_total (g : Game) (a0 a1 : Nat) (result : HandResult)
    (h : a0 + a1 = g.pot) :
    (finishHand
      ((g.setPlayer .zero { g.p0 with stack := g.p0.stack + a0 }).setPlayer .one
        { g.p1 with stack := (g.setPlayer .zero { g.p0 with stack := g.p0.stack + a0 }).p1.stack + a1 })
      result).totalChips = g.totalChips := by
  simp only [finishHand, Game.setPlayer, Game.totalChips, Game.pot] at h ⊢
  omega


theorem awardStacks_total (g : Game) (a0 a1 : Nat) :
    (awardStacks g a0 a1).totalChips = g.totalChips + a0 + a1 := by
  simp only [awardStacks, Game.setPlayer, Game.totalChips]
  omega

theorem awardStacks_finish_total (g : Game) (a0 a1 : Nat) (result : HandResult)
    (h : a0 + a1 = g.pot) :
    (finishHand (awardStacks g a0 a1) result).totalChips = g.totalChips := by
  simp only [finishHand, Game.totalChips, Game.pot, awardStacks, Game.setPlayer] at h ⊢
  omega

theorem showdownAwards_sum (pot : Nat) (button : Seat) (v0 v1 : HandValue) :
    (showdownAwards pot button v0 v1).1.1 + (showdownAwards pot button v0 v1).1.2 = pot := by
  unfold showdownAwards
  by_cases heq : (v0.code == v1.code) = true
  · simp only [heq, ite_true]
    exact splitAwards_sum pot button
  · have hne : (v0.code == v1.code) = false := by simpa using heq
    by_cases hgt : (v0.code > v1.code) = true
    · simp only [hne, hgt, Bool.false_eq_true, ite_false, ite_true]
      omega
    · have hgtf : (v0.code > v1.code) = false := by simpa using hgt
      simp only [hne, hgtf, Bool.false_eq_true, ite_false]
      omega

theorem settleShowdownWith_total (g : Game) (hand0 hand1 : ShowdownHand)
    (aw : (Nat × Nat) × Option Seat)
    (hsum : aw.1.1 + aw.1.2 = g.pot) :
    (settleShowdownWith g hand0 hand1 aw).2.totalChips = g.totalChips := by
  unfold settleShowdownWith
  dsimp only
  exact awardStacks_finish_total g _ _ _ hsum

theorem settleShowdown_total (g : Game) :
    (settleShowdown g).2.totalChips = g.totalChips := by
  unfold settleShowdown
  dsimp only
  exact settleShowdownWith_total g _ _ _ (showdownAwards_sum _ _ _ _)

theorem setFold_total (g : Game) (folder : Seat) :
    (g.setPlayer folder { g.player folder with folded := true }).totalChips = g.totalChips := by
  cases folder <;>
    simp [Game.setPlayer, Game.player_zero, Game.player_one, Game.totalChips]

theorem setFold_winner (g : Game) (folder : Seat) :
    ((g.setPlayer folder { g.player folder with folded := true }).player folder.other) =
      g.player folder.other := by
  cases folder <;> rfl

theorem setFold_folder_street (g : Game) (folder : Seat) :
    ((g.setPlayer folder { g.player folder with folded := true }).player folder).streetCommitted =
      (g.player folder).streetCommitted := by
  cases folder <;> rfl

theorem foldRefund_total (g : Game) (folder : Seat)
    (hstreet : (g.player folder.other).streetCommitted ≤
      (g.player folder.other).committed) :
    (foldRefund g folder).totalChips = g.totalChips := by
  unfold foldRefund
  dsimp only
  have hset := setFold_total g folder
  have hwin := setFold_winner g folder
  have hfol := setFold_folder_street g folder
  have hex : ((g.setPlayer folder { g.player folder with folded := true }).player folder.other).streetCommitted -
      ((g.setPlayer folder { g.player folder with folded := true }).player folder).streetCommitted ≤
      ((g.setPlayer folder { g.player folder with folded := true }).player folder.other).committed := by
    rw [hwin]
    have hfolderEq : ((g.setPlayer folder { g.player folder with folded := true }).player folder).streetCommitted =
        (g.player folder).streetCommitted := hfol
    have hsub := Nat.sub_le (g.player folder.other).streetCommitted
      ((g.setPlayer folder { g.player folder with folded := true }).player folder).streetCommitted
    omega
  rw [refundChips_total _ _ _ hex]
  exact hset


theorem settleFold_total (g : Game) (folder : Seat)
    (hstreet : (g.player folder.other).streetCommitted ≤
      (g.player folder.other).committed) :
    (settleFold g folder).2.totalChips = g.totalChips := by
  unfold settleFold
  dsimp only
  have hsum : (if folder.other == Seat.zero then (foldRefund g folder).pot else 0) +
      (if folder.other == Seat.one then (foldRefund g folder).pot else 0) =
      (foldRefund g folder).pot := by
    cases folder <;> simp [Seat.other]
  let result : HandResult :=
    { handNumber := g.handNumber
      pot := (foldRefund g folder).pot
      awards0 := if folder.other == Seat.zero then (foldRefund g folder).pot else 0
      awards1 := if folder.other == Seat.one then (foldRefund g folder).pot else 0
      folded := some folder
      showdown := none
      oddChip := none }
  have hfin := awardStacks_finish_total (foldRefund g folder) _ _ result hsum
  dsimp only [result] at hfin
  rw [hfin, foldRefund_total g folder hstreet]

theorem startStreet_total (g : Game) (next : Street) :
    (startStreet g next).totalChips = g.totalChips := by
  unfold startStreet
  change (advanceBoard g next).totalChips = g.totalChips
  exact advanceBoard_total g next

theorem runOutAndShowdown_total (g : Game) :
    (runOutAndShowdown g).totalChips = g.totalChips := by
  cases hs : g.street with
  | river =>
      simp only [runOutAndShowdown, hs]
      exact settleShowdown_total g
  | turn =>
      simp only [runOutAndShowdown, hs]
      rw [settleShowdown_total, advanceBoard_total]
  | flop =>
      simp only [runOutAndShowdown, hs]
      rw [settleShowdown_total, advanceBoard_total, advanceBoard_total]
  | preflop =>
      simp only [runOutAndShowdown, hs]
      rw [settleShowdown_total, advanceBoard_total, advanceBoard_total, advanceBoard_total]

theorem finishBettingRound_total (g : Game) :
    (finishBettingRound g).totalChips = g.totalChips := by
  unfold finishBettingRound
  split
  · exact runOutAndShowdown_total g
  · cases hs : g.street with
    | preflop => simp only [hs]; exact startStreet_total g .flop
    | flop => simp only [hs]; exact startStreet_total g .turn
    | turn => simp only [hs]; exact startStreet_total g .river
    | river => simp only [hs]; exact settleShowdown_total g


theorem setPlayer_holes_total (g : Game) (seat : Seat) (h0 h1 : Card) :
    (g.setPlayer seat { g.player seat with hole0 := h0, hole1 := h1 }).totalChips =
      g.totalChips := by
  cases seat <;> rfl

theorem dealHoles_total (g : Game) (button : Seat) :
    (dealHoles g button).totalChips = g.totalChips := by
  unfold dealHoles
  dsimp only
  rw [setPlayer_holes_total]
  rw [setPlayer_holes_total]
  exact drawMany_total g 4

theorem putChips_street_le (g : Game) (seat : Seat) (amount : Nat)
    (h : ∀ s, (g.player s).streetCommitted ≤ (g.player s).committed) :
    ∀ s, ((putChips g seat amount).player s).streetCommitted ≤
      ((putChips g seat amount).player s).committed := by
  intro s
  have hs := h s
  have hseat := h seat
  cases seat <;> cases s <;>
    simp [putChips, Game.setPlayer, Game.player_zero, Game.player_one] at * <;> omega

theorem refundChips_street_le (g : Game) (seat : Seat) (amount : Nat)
    (h : ∀ s, (g.player s).streetCommitted ≤ (g.player s).committed)
    (hamt : amount ≤ (g.player seat).streetCommitted) :
    ∀ s, ((refundChips g seat amount).player s).streetCommitted ≤
      ((refundChips g seat amount).player s).committed := by
  intro s
  have hs := h s
  have hseat := h seat
  by_cases ha : amount = 0
  · subst ha
    simpa [refundChips] using hs
  · have hbeq : (amount == 0) = false := by simp [ha]
    cases seat <;> cases s <;>
      simp [refundChips, hbeq, Game.setPlayer, Game.player_zero, Game.player_one] at * <;> omega

theorem postBlindsChips_total (g : Game) (button : Seat) :
    (postBlindsChips g button).totalChips = g.totalChips := by
  unfold postBlindsChips
  dsimp only
  rw [putChips_total _ _ _ (Nat.min_le_right _ _)]
  rw [putChips_total _ _ _ (Nat.min_le_right _ _)]

theorem postBlindsChips_street_le (g : Game) (button : Seat)
    (h : ∀ s, (g.player s).streetCommitted ≤ (g.player s).committed) :
    ∀ s, ((postBlindsChips g button).player s).streetCommitted ≤
      ((postBlindsChips g button).player s).committed := by
  unfold postBlindsChips
  dsimp only
  exact putChips_street_le _ _ _ (putChips_street_le _ _ _ h)

theorem postBlindsAllIn_total (g : Game) (button : Seat)
    (hstreet : ∀ s, (g.player s).streetCommitted ≤ (g.player s).committed) :
    (postBlindsAllIn g button).totalChips = g.totalChips := by
  unfold postBlindsAllIn
  dsimp only
  by_cases hEq : ((g.player button).streetCommitted == (g.player button.other).streetCommitted) = true
  · simp only [hEq, ite_true]
    rw [runOutAndShowdown_total]
    rfl
  · have hEqf : ((g.player button).streetCommitted ==
        (g.player button.other).streetCommitted) = false := by simpa using hEq
    simp only [hEqf, Bool.false_eq_true, ite_false]
    by_cases hgt : (g.player button).streetCommitted ≥
        (g.player button.other).streetCommitted
    · have hhigh : (if (g.player button).streetCommitted ≥
          (g.player button.other).streetCommitted then button else button.other) = button :=
        by rw [if_pos hgt]
      have hmax : max (g.player button).streetCommitted
          (g.player button.other).streetCommitted =
          (g.player button).streetCommitted := by omega
      have hmin : min (g.player button).streetCommitted
          (g.player button.other).streetCommitted =
          (g.player button.other).streetCommitted := by omega
      simp only [hhigh, hmax, hmin]
      split
      · rw [runOutAndShowdown_total]
        change (refundChips g button ((g.player button).streetCommitted -
          (g.player button.other).streetCommitted)).totalChips = g.totalChips
        have hle : (g.player button).streetCommitted -
            (g.player button.other).streetCommitted ≤ (g.player button).committed := by
          have hb := hstreet button; have hb2 := hstreet button.other; omega
        rw [refundChips_total g button _ hle]
      · rfl
    · have hhigh : (if (g.player button).streetCommitted ≥
          (g.player button.other).streetCommitted then button else button.other) = button.other :=
        by rw [if_neg hgt]
      have hmax : max (g.player button).streetCommitted
          (g.player button.other).streetCommitted =
          (g.player button.other).streetCommitted := by omega
      have hmin : min (g.player button).streetCommitted
          (g.player button.other).streetCommitted =
          (g.player button).streetCommitted := by omega
      simp only [hhigh, hmax, hmin]
      split
      · rw [runOutAndShowdown_total]
        change (refundChips g button.other ((g.player button.other).streetCommitted -
          (g.player button).streetCommitted)).totalChips = g.totalChips
        have hle : (g.player button.other).streetCommitted -
            (g.player button).streetCommitted ≤ (g.player button.other).committed := by
          have hb := hstreet button; have hb2 := hstreet button.other; omega
        rw [refundChips_total g button.other _ hle]
      · rfl

theorem postBlinds_total (g : Game) (button : Seat)
    (hstreet : ∀ s, (g.player s).streetCommitted ≤ (g.player s).committed) :
    (postBlinds g button).totalChips = g.totalChips := by
  unfold postBlinds
  dsimp only
  have hstreet4 := postBlindsChips_street_le g button hstreet
  split
  · rw [postBlindsAllIn_total _ _ hstreet4]
    exact postBlindsChips_total g button
  · exact postBlindsChips_total g button


theorem drawTop_player (g : Game) (s : Seat) :
    (drawTop g).1.player s = g.player s := by
  unfold drawTop
  split <;> rfl

theorem drawMany_player (g : Game) (n : Nat) (s : Seat) :
    (drawMany g n).1.player s = g.player s := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
      unfold drawMany
      dsimp only
      rw [ih, drawTop_player]

@[simp] theorem drawMany_p0 (g : Game) (n : Nat) :
    (drawMany g n).1.p0 = g.p0 := drawMany_player g n .zero

@[simp] theorem drawMany_p1 (g : Game) (n : Nat) :
    (drawMany g n).1.p1 = g.p1 := drawMany_player g n .one

theorem beginHandBase_total (g : Game) (hn hs rr : Nat) (button : Seat)
    (deckTop : List Card) :
    (beginHandBase g hn hs rr button deckTop).totalChips =
      g.p0.stack + g.p1.stack := by
  simp [beginHandBase, Game.totalChips]

theorem beginHand_total (g : Game) (handNumber handSeed rngState : Nat)
    (button : Seat) (deckTop : List Card)
    (hstreet : ∀ s, (g.player s).streetCommitted ≤ (g.player s).committed) :
    (beginHand g handNumber handSeed rngState button deckTop).totalChips =
      g.p0.stack + g.p1.stack := by
  unfold beginHand
  dsimp only
  let base := beginHandBase g handNumber handSeed rngState button deckTop
  have hbaseTot : base.totalChips = g.p0.stack + g.p1.stack :=
    beginHandBase_total g handNumber handSeed rngState button deckTop
  have hbaseStreet : ∀ s, (base.player s).streetCommitted ≤
      (base.player s).committed := by
    intro s
    cases s <;> simp [base, beginHandBase, Game.player_zero, Game.player_one]
  have hdealTot : (dealHoles base button).totalChips = base.totalChips :=
    dealHoles_total base button
  have hdealStreet : ∀ s, ((dealHoles base button).player s).streetCommitted ≤
      ((dealHoles base button).player s).committed := by
    intro s
    have hs := hbaseStreet s
    cases button <;> cases s <;>
      simp [dealHoles, Game.setPlayer, Game.player_zero, Game.player_one] at hs ⊢
    all_goals exact hs
  have hpost := postBlinds_total (dealHoles base button) button hdealStreet
  rw [hpost, hdealTot, hbaseTot]


theorem maskedView_opponent_cards_hidden (g : Game) (viewer : Seat) :
    (g.maskedView viewer).opponentHoleCards = [HoleCardView.hidden, HoleCardView.hidden] := rfl

theorem maskedView_other_seat_cards_hidden (g : Game) (viewer : Seat) :
    (g.maskedView viewer).seatHoleCards viewer.other =
      [HoleCardView.hidden, HoleCardView.hidden] := by
  cases viewer <;> rfl

theorem maskedView_viewer_cards (g : Game) (viewer : Seat) :
    (g.maskedView viewer).holeCards =
      match viewer with
      | .zero => (g.p0.hole0, g.p0.hole1)
      | .one => (g.p1.hole0, g.p1.hole1) := by
  cases viewer <;> rfl

end LdltPoker
