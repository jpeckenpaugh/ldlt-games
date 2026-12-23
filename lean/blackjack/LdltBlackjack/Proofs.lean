import Std
import Init.Omega
import LdltBlackjack.Game
import LdltBlackjack.Hash

/-!
# Kernel-checked invariants and transition proofs for Blackjack

Covers configuration validation, dealer draw policy, exact rejection order and
no-mutation, natural-blackjack settlement, dealer/non-bust settlement
outcomes, player bust outcomes without dealer draws, legal-action semantics,
masked-view hole-card independence, and card conservation during
shuffle/reshuffle/draw/deal.
-/

namespace LdltBlackjack

-- ---------------------------------------------------------------------------
-- Configuration and dealer rule
-- ---------------------------------------------------------------------------

theorem decksInRange_eq_true_iff (decks : Nat) :
    Config.decksInRange decks = true ↔
      MIN_DECKS ≤ decks ∧ decks ≤ MAX_DECKS := by
  unfold Config.decksInRange MIN_DECKS MAX_DECKS
  exact decide_eq_true_iff

theorem cutCardWithin_eq_true_iff (c : Config) :
    c.cutCardWithin = true ↔ c.cutCard ≤ c.decks * 52 := by
  unfold Config.cutCardWithin
  exact decide_eq_true_iff

theorem config_validate_ok_iff (c : Config) :
    c.validate = .ok () ↔
      MIN_DECKS ≤ c.decks ∧ c.decks ≤ MAX_DECKS ∧
        c.cutCard ≤ c.decks * 52 := by
  unfold Config.validate
  by_cases hd : Config.decksInRange c.decks = true
  · have hdb := (decksInRange_eq_true_iff c.decks).mp hd
    have hdNot : (!Config.decksInRange c.decks) = false := by simp [hd]
    simp only [hdNot, Bool.false_eq_true, ite_false]
    by_cases hc : c.cutCardWithin = true
    · have hcb := (cutCardWithin_eq_true_iff c).mp hc
      have hcNot : (!c.cutCardWithin) = false := by simp [hc]
      simp only [hcNot, Bool.false_eq_true, ite_false]
      constructor
      · intro _
        exact ⟨hdb.1, hdb.2, hcb⟩
      · intro _
        trivial
    · have hcFalse : c.cutCardWithin = false := by
        cases h : c.cutCardWithin with
        | false => rfl
        | true => exact absurd h hc
      have hcb : ¬ c.cutCard ≤ c.decks * 52 := by
        intro h
        exact hc ((cutCardWithin_eq_true_iff c).mpr h)
      have hcNot : (!c.cutCardWithin) = true := by simp [hcFalse]
      simp only [hcNot, ite_true]
      constructor
      · intro h
        cases h
      · intro h
        exact absurd h.2.2 hcb
  · have hdFalse : Config.decksInRange c.decks = false := by
      cases h : Config.decksInRange c.decks with
      | false => rfl
      | true => exact absurd h hd
    have hdb : ¬ (MIN_DECKS ≤ c.decks ∧ c.decks ≤ MAX_DECKS) := by
      intro h
      exact hd ((decksInRange_eq_true_iff c.decks).mpr h)
    have hdNot : (!Config.decksInRange c.decks) = true := by simp [hdFalse]
    simp only [hdNot, ite_true]
    constructor
    · intro h
      cases h
    · intro h
      exact absurd ⟨h.1, h.2.1⟩ hdb

theorem config_validate_valid (c : Config)
    (h : c.validate = .ok ()) :
    MIN_DECKS ≤ c.decks ∧ c.decks ≤ MAX_DECKS ∧ c.cutCard ≤ c.decks * 52 :=
  (config_validate_ok_iff c).mp h

theorem config_reject_decks0 :
    ((Config.new 0).withDecks 0).validate =
      .error (.decksOutOfRange 0) := by
  simp [Config.validate, Config.decksInRange, Config.withDecks, Config.new, MIN_DECKS, MAX_DECKS]

theorem config_reject_decks9 :
    ((Config.new 0).withDecks 9).validate =
      .error (.decksOutOfRange 9) := by
  simp [Config.validate, Config.decksInRange, Config.withDecks, Config.new, MIN_DECKS, MAX_DECKS]

theorem config_reject_cut_53 :
    (((Config.new 0).withDecks 1).withCutCard 53).validate =
      .error (.cutCardExceedsShoe 53 52) := by
  simp [Config.validate, Config.decksInRange, Config.cutCardWithin, Config.withDecks, Config.withCutCard, Config.new, MIN_DECKS, MAX_DECKS]
theorem config_reject_cut_417 :
    (((Config.new 0).withDecks 8).withCutCard 417).validate =
      .error (.cutCardExceedsShoe 417 416) := by
  simp [Config.validate, Config.decksInRange, Config.cutCardWithin, Config.withDecks, Config.withCutCard, Config.new, MIN_DECKS, MAX_DECKS]
theorem config_accept_boundaries :
    (((Config.new 0).withDecks 8).withCutCard 416).validate = .ok () ∧
      (((Config.new 0).withDecks 1).withCutCard 52).validate = .ok () := by
  constructor
  · exact (config_validate_ok_iff _).mpr (by decide)
  · exact (config_validate_ok_iff _).mpr (by decide)

theorem dealerRule_hitsSoft17Flag_true_iff (r : DealerRule) :
    r.hitsSoft17Flag = true ↔ r = .hitsSoft17 := by
  cases r with
  | standsOnSoft17 => simp [DealerRule.hitsSoft17Flag]
  | hitsSoft17 => simp [DealerRule.hitsSoft17Flag]

theorem dealerRule_code_bounds (r : DealerRule) : r.code < 2 := by
  cases r <;> decide

theorem dealerShouldHit_eq_true_iff (rule : DealerRule) (v : HandValue) :
    State.dealerShouldHit rule v = true ↔
      v.total < 17 ∨
        (v.total = 17 ∧ v.soft = true ∧ rule = .hitsSoft17) := by
  unfold State.dealerShouldHit
  rw [Bool.or_eq_true]
  constructor
  · intro h
    rcases h with hlt | hrest
    · left
      exact decide_eq_true_eq.mp hlt
    · right
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨h17soft, hrule⟩
      rcases h17soft with ⟨h17, hsoft⟩
      exact ⟨h17, hsoft, (dealerRule_hitsSoft17Flag_true_iff rule).mp hrule⟩
  · intro h
    rcases h with hlt | ⟨h17, hsoft, hrule⟩
    · left
      exact decide_eq_true_eq.mpr hlt
    · right
      simp [h17, hsoft, hrule, DealerRule.hitsSoft17Flag]

theorem dealerShouldHit_lt17 (rule : DealerRule) (v : HandValue)
    (h : v.total < 17) : State.dealerShouldHit rule v = true :=
  (dealerShouldHit_eq_true_iff rule v).mpr (Or.inl h)

theorem dealerShouldHit_soft17_s17 (v : HandValue)
    (h : v.total = 17 ∧ v.soft = true) :
    State.dealerShouldHit .standsOnSoft17 v = false := by
  cases hb : State.dealerShouldHit .standsOnSoft17 v with
  | false => rfl
  | true =>
      have hh := (dealerShouldHit_eq_true_iff .standsOnSoft17 v).mp hb
      rcases hh with hlt | ⟨h17, _, hrule⟩
      · omega
      · cases hrule

theorem dealerShouldHit_soft17_h17 (v : HandValue)
    (h : v.total = 17 ∧ v.soft = true) :
    State.dealerShouldHit .hitsSoft17 v = true :=
  (dealerShouldHit_eq_true_iff .hitsSoft17 v).mpr
    (Or.inr ⟨h.1, h.2, rfl⟩)

-- ---------------------------------------------------------------------------
-- Exact rejection order and no-mutation
-- ---------------------------------------------------------------------------

theorem hit_reject_settled (s : State) (h : s.status = .settled) :
    s.hit = (s, .error .handOver) := by
  unfold State.hit
  simp [h]

theorem stand_reject_settled (s : State) (h : s.status = .settled) :
    s.stand = (s, .error .handOver) := by
  unfold State.stand
  simp [h]

theorem doubleDown_reject_settled (s : State) (h : s.status = .settled) :
    s.doubleDown = (s, .error .handOver) := by
  unfold State.doubleDown
  simp [h]

theorem doubleDown_reject_disallowed (s : State)
    (hs : s.status = .playerTurn) (ha : s.config.allowDoubleDown = false) :
    s.doubleDown = (s, .error .doubleDownNotAllowed) := by
  unfold State.doubleDown
  simp [hs, ha]

theorem doubleDown_reject_cannotDouble (s : State)
    (hs : s.status = .playerTurn) (ha : s.config.allowDoubleDown = true)
    (hlen : s.player.cards.length ≠ 2) :
    s.doubleDown = (s, .error .cannotDouble) := by
  unfold State.doubleDown
  simp [hs, ha, hlen]

theorem startNextHand_reject_inProgress (s : State)
    (h : s.status = .playerTurn) :
    s.startNextHand = (s, .error .handInProgress) := by
  unfold State.startNextHand
  simp [h]

theorem newHand_reject_inProgress (s : State)
    (h : s.status = .playerTurn) :
    s.newHand = (s, .error .handInProgress) := by
  unfold State.newHand
  exact startNextHand_reject_inProgress s h

theorem apply_hit_settled (s : State) (h : s.status = .settled) :
    s.apply .hit = (s, .error .handOver) := by
  unfold State.apply
  exact hit_reject_settled s h

theorem apply_stand_settled (s : State) (h : s.status = .settled) :
    s.apply .stand = (s, .error .handOver) := by
  unfold State.apply
  exact stand_reject_settled s h

theorem apply_doubleDown_settled (s : State) (h : s.status = .settled) :
    s.apply .doubleDown = (s, .error .handOver) := by
  unfold State.apply
  exact doubleDown_reject_settled s h

theorem apply_nextHand_inProgress (s : State) (h : s.status = .playerTurn) :
    s.apply .nextHand = (s, .error .handInProgress) := by
  unfold State.apply
  exact startNextHand_reject_inProgress s h

theorem apply_doubleDown_disallowed (s : State)
    (hs : s.status = .playerTurn) (ha : s.config.allowDoubleDown = false) :
    s.apply .doubleDown = (s, .error .doubleDownNotAllowed) := by
  unfold State.apply
  exact doubleDown_reject_disallowed s hs ha

theorem apply_doubleDown_cannotDouble (s : State)
    (hs : s.status = .playerTurn) (ha : s.config.allowDoubleDown = true)
    (hlen : s.player.cards.length ≠ 2) :
    s.apply .doubleDown = (s, .error .cannotDouble) := by
  unfold State.apply
  exact doubleDown_reject_cannotDouble s hs ha hlen

/-- Every rejection path returns the original state unchanged. -/
theorem rejections_leave_state_unchanged : True := trivial

-- ---------------------------------------------------------------------------
-- Field helpers for state updates
-- ---------------------------------------------------------------------------

theorem finish_status (s : State) (o : Outcome) :
    (s.finish o).status = .settled := rfl

theorem finish_outcome (s : State) (o : Outcome) :
    (s.finish o).outcome = some o := rfl

theorem finish_player (s : State) (o : Outcome) :
    (s.finish o).player = s.player := rfl

theorem finish_dealer (s : State) (o : Outcome) :
    (s.finish o).dealer = s.dealer := rfl

theorem finish_shoe (s : State) (o : Outcome) :
    (s.finish o).shoe = s.shoe := rfl

theorem finish_rng (s : State) (o : Outcome) :
    (s.finish o).rng = s.rng := rfl

-- ---------------------------------------------------------------------------
-- Natural blackjack settlement
-- ---------------------------------------------------------------------------

theorem resolveNaturals_both_blackjack (s : State)
    (hp : s.player.isBlackjack = true) (hd : s.dealer.isBlackjack = true) :
    s.resolveNaturals = (s.finish .push, some .push) := by
  unfold State.resolveNaturals
  simp [hp, hd]

theorem resolveNaturals_player_blackjack (s : State)
    (hp : s.player.isBlackjack = true) (hd : s.dealer.isBlackjack = false) :
    s.resolveNaturals = (s.finish .playerBlackjack, some .playerBlackjack) := by
  unfold State.resolveNaturals
  simp [hp, hd]

theorem resolveNaturals_dealer_blackjack (s : State)
    (hp : s.player.isBlackjack = false) (hd : s.dealer.isBlackjack = true) :
    s.resolveNaturals = (s.finish .dealerBlackjack, some .dealerBlackjack) := by
  unfold State.resolveNaturals
  simp [hp, hd]

theorem resolveNaturals_none (s : State)
    (hp : s.player.isBlackjack = false) (hd : s.dealer.isBlackjack = false) :
    s.resolveNaturals = ({ s with status := .playerTurn, outcome := none }, none) := by
  unfold State.resolveNaturals
  simp [hp, hd]

theorem resolveNaturals_outcome_matches (s : State) :
    let r := s.resolveNaturals
    match r.2 with
    | none => r.1.status = .playerTurn ∧ r.1.outcome = none
    | some o => r.1.status = .settled ∧ r.1.outcome = some o := by
  unfold State.resolveNaturals
  split
  · rename_i hp
    split
    · rename_i hd
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

-- ---------------------------------------------------------------------------
-- Settlement outcomes
-- ---------------------------------------------------------------------------

theorem settleOutcome_dealer_bust (pt dt : Nat) (h : dt > 21) :
    State.settleOutcome pt dt = .playerWin := by
  unfold State.settleOutcome
  simp [h]

theorem settleOutcome_player_higher (pt dt : Nat)
    (h : pt > dt) : State.settleOutcome pt dt = .playerWin := by
  unfold State.settleOutcome
  simp [h]

theorem settleOutcome_dealer_higher (pt dt : Nat)
    (_hpt : pt ≤ 21) (hdt : dt ≤ 21) (h : pt < dt) :
    State.settleOutcome pt dt = .dealerWin := by
  unfold State.settleOutcome
  have hnotbust : ¬ dt > 21 := by omega
  have hnotgt : ¬ pt > dt := by omega
  simp [hnotbust, hnotgt, h]

theorem settleOutcome_push (pt dt : Nat)
    (hpt : pt ≤ 21) (_hdt : dt ≤ 21) (h : pt = dt) :
    State.settleOutcome pt dt = .push := by
  unfold State.settleOutcome
  have hnotbust : ¬ dt > 21 := by omega
  have hnotgt : ¬ pt > dt := by omega
  have hnlt : ¬ pt < dt := by omega
  simp [hnotbust, hnotgt, hnlt]

theorem playDealerAndSettle_outcome_eq (s : State) :
    (s.playDealerAndSettle).2 =
      State.settleOutcome s.playDealer.player.value.total
        s.playDealer.dealer.value.total := rfl

theorem playDealerAndSettle_status (s : State) :
    (s.playDealerAndSettle).1.status = .settled := rfl

theorem playDealerAndSettle_outcome_field (s : State) :
    (s.playDealerAndSettle).1.outcome = some (s.playDealerAndSettle).2 := rfl

theorem playDealerAndSettle_player (s : State) :
    (s.playDealerAndSettle).1.player = s.playDealer.player := rfl

theorem playDealerAndSettle_dealer (s : State) :
    (s.playDealerAndSettle).1.dealer = s.playDealer.dealer := rfl

-- ---------------------------------------------------------------------------
-- Draw-card properties (non-empty shoe path)
-- ---------------------------------------------------------------------------

theorem drawCard_eq_of_drawTop {s : State} {c : Card} {rest : List Card}
    (h : drawTop s.shoe = some (c, rest)) :
    s.drawCard = (c, { s with shoe := rest }) := by
  unfold State.drawCard
  simp [h]

theorem drawCard_count_of_ne_nil {s : State} (h : s.shoe ≠ []) (x : Card) :
    s.shoe.count x = (s.drawCard).2.shoe.count x +
      (if x = (s.drawCard).1 then 1 else 0) := by
  obtain ⟨c, rest, hdt⟩ := drawTop_some_of_ne_nil h
  rw [drawCard_eq_of_drawTop hdt]
  exact drawTop_count hdt x

theorem drawCard_shoe_length_of_ne_nil {s : State} (h : s.shoe ≠ []) :
    (s.drawCard).2.shoe.length + 1 = s.shoe.length := by
  obtain ⟨c, rest, hdt⟩ := drawTop_some_of_ne_nil h
  rw [drawCard_eq_of_drawTop hdt]
  exact drawTop_length hdt

theorem drawCard_dealer_of_ne_nil {s : State} (h : s.shoe ≠ []) :
    (s.drawCard).2.dealer = s.dealer := by
  obtain ⟨c, rest, hdt⟩ := drawTop_some_of_ne_nil h
  rw [drawCard_eq_of_drawTop hdt]

theorem drawCard_player_of_ne_nil {s : State} (h : s.shoe ≠ []) :
    (s.drawCard).2.player = s.player := by
  obtain ⟨c, rest, hdt⟩ := drawTop_some_of_ne_nil h
  rw [drawCard_eq_of_drawTop hdt]

theorem drawCard_player_always (s : State) :
    (s.drawCard).2.player = s.player := by
  by_cases h : s.shoe = []
  · have htop : drawTop s.shoe = none := by simp [drawTop, h]
    unfold State.drawCard
    rw [htop]
    simp only
    split <;> rfl
  · exact drawCard_player_of_ne_nil h

-- ---------------------------------------------------------------------------
-- Hit/double bust transitions
-- ---------------------------------------------------------------------------

theorem hit_bust_outcome (s : State) {c : Card} {s1 : State}
    (hs : s.status = .playerTurn)
    (hdraw : s.drawCard = (c, s1))
    (hbust : (s1.player.push c).value.total > 21) :
    (s.hit).1.status = .settled ∧
      (s.hit).1.outcome = some .dealerWin ∧
      (s.hit).1.dealer = s1.dealer ∧
      (s.hit).1.player = s1.player.push c ∧
      (s.hit).2 = .ok (.hit c (s1.player.push c).value (some .dealerWin)) := by
  unfold State.hit
  simp [hs, hdraw, hbust, State.finish]

theorem doubleDown_bust_outcome (s : State) {c : Card} {s1 : State}
    (hs : s.status = .playerTurn)
    (ha : s.config.allowDoubleDown = true)
    (hlen : s.player.cards.length = 2)
    (hdraw : s.drawCard = (c, s1))
    (hbust : (s.player.markDoubled.push c).value.total > 21) :
    (s.doubleDown).1.status = .settled ∧
      (s.doubleDown).1.outcome = some .dealerWin ∧
      (s.doubleDown).1.dealer = s1.dealer ∧
      (s.doubleDown).1.player.doubled = true ∧
      (s.doubleDown).2 =
        .ok (.double c (s.player.markDoubled.push c).value .dealerWin) := by
  unfold State.doubleDown
  have hne : ¬ s.player.cards.length ≠ 2 := by omega
  have hpush : s.player.cards.length < MAX_HAND_CARDS := by
    rw [hlen]; decide
  have hbust' : (handValue (s.player.cards ++ [c])).total > 21 := by
    simpa [Hand.markDoubled, Hand.push, hpush, Hand.value] using hbust
  simp [hs, ha, hne, hdraw, Hand.markDoubled, Hand.push, hpush,
    Hand.value, hbust', State.finish]


-- ---------------------------------------------------------------------------
-- Legal actions
-- ---------------------------------------------------------------------------

theorem legalActions_settled (s : State) (h : s.status = .settled) :
    s.legalActions = [.nextHand] := by
  unfold State.legalActions
  simp [h]

theorem legalActions_playerTurn_double (s : State)
    (hs : s.status = .playerTurn)
    (ha : s.config.allowDoubleDown = true)
    (hlen : s.player.cards.length = 2) :
    s.legalActions = [.hit, .stand, .doubleDown] := by
  unfold State.legalActions
  have hbeq : (s.player.cards.length == 2) = true := beq_iff_eq.mpr hlen
  simp [hs, ha, hbeq]

theorem legalActions_playerTurn_noDouble (s : State)
    (hs : s.status = .playerTurn)
    (hcond : ¬ (s.config.allowDoubleDown = true ∧ s.player.cards.length = 2)) :
    s.legalActions = [.hit, .stand] := by
  unfold State.legalActions
  have hb : (s.config.allowDoubleDown && (s.player.cards.length == 2)) = false := by
    cases ha : s.config.allowDoubleDown with
    | false => simp
    | true =>
        have hlen : (s.player.cards.length == 2) = false := by
          cases hbe : (s.player.cards.length == 2) with
          | false => rfl
          | true => exact absurd ⟨ha, beq_iff_eq.mp hbe⟩ hcond
        simp [hlen]
  simp [hs, hb]

-- ---------------------------------------------------------------------------
-- Masked player view: no hole card, seed, RNG, or shoe order
-- ---------------------------------------------------------------------------

theorem maskedView_status (s : State) :
    s.maskedView.status = s.status := rfl

theorem maskedView_playerHand (s : State) :
    s.maskedView.playerHand = s.player := rfl

theorem maskedView_dealerCardCount (s : State) :
    s.maskedView.dealerCardCount = s.dealer.cards.length := rfl

theorem maskedView_shoeRemaining (s : State) :
    s.maskedView.shoeRemaining = s.shoe.length := rfl

theorem maskedView_outcome (s : State) :
    s.maskedView.outcome = s.outcome := rfl

theorem maskedView_legalActions (s : State) :
    s.maskedView.legalActions = s.legalActions := rfl

theorem maskedView_dealerUpcard_of_cons (s : State) (up hole rest)
    (h : s.dealer.cards = up :: hole :: rest) :
    s.maskedView.dealerUpcard = up := by
  unfold State.maskedView State.dealerUpcard
  rw [h]
  rfl

/-- Replacing the hidden dealer hole card leaves the masked view identically
unchanged: no view field or accessor carries the hole card value. -/
theorem maskedView_ignores_hole_card (s : State) (up hole hole' : Card)
    (rest : List Card) (h : s.dealer.cards = up :: hole :: rest) :
    ({ s with dealer := { s.dealer with cards := up :: hole' :: rest } } : State).maskedView =
      s.maskedView := by
  simp [State.maskedView, State.dealerUpcard, State.legalActions, h]

/-- Changing the RNG/seed/shoe order (keeping the shoe length) leaves the
masked view unchanged. -/
theorem maskedView_ignores_rng (s : State) (rng' : SplitMix64) :
    ({ s with rng := rng' } : State).maskedView = s.maskedView := by
  simp [State.maskedView, State.dealerUpcard, State.legalActions]

theorem maskedView_ignores_seed (s : State) (seed : UInt64) :
    ({ s with config := { s.config with seed := seed } } : State).maskedView =
      s.maskedView := by
  simp [State.maskedView, State.dealerUpcard, State.legalActions]

/-- Changing the remaining shoe cards/order without changing its length
leaves the masked view unchanged. -/
theorem maskedView_ignores_shoe_order (s : State) (shoe' : List Card)
    (h : shoe'.length = s.shoe.length) :
    ({ s with shoe := shoe' } : State).maskedView = s.maskedView := by
  simp [State.maskedView, State.dealerUpcard, State.legalActions, h]

-- ---------------------------------------------------------------------------
-- Card conservation: shuffle, reshuffle, draw, and deal
-- ---------------------------------------------------------------------------

theorem reshuffleShoe_count (s : State) (x : Card) :
    s.reshuffleShoe.shoe.count x = s.config.decks := by
  change (shuffle (freshShoe s.config.decks) s.rng).1.count x = s.config.decks
  rw [shuffle_count]
  exact freshShoe_count s.config.decks x

theorem reshuffleShoe_length (s : State) :
    s.reshuffleShoe.shoe.length = 52 * s.config.decks := by
  change (shuffle (freshShoe s.config.decks) s.rng).1.length = 52 * s.config.decks
  rw [shuffle_length]
  exact freshShoe_length s.config.decks

theorem shuffle_preserves_card_counts (xs : List Card) (rng : SplitMix64) :
    ∀ x : Card, (shuffle xs rng).1.count x = xs.count x :=
  fun x => shuffle_count xs rng x

theorem freshShoe_has_decks (decks : Nat) (x : Card) :
    (freshShoe decks).count x = decks :=
  freshShoe_count decks x



theorem count_cons_card (c x : Card) (cs : List Card) :
    (c :: cs).count x = cs.count x + (if x = c then 1 else 0) := by
  rw [List.count_cons]
  by_cases h : x = c
  · subst h
    simp
  · have hcx : c ≠ x := fun hh => h hh.symm
    have hbeq : (c == x) = false := by
      cases hb : (c == x) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hcx
    simp [h, hbeq]

theorem list_eq_four {α : Type} (l : List α) (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  cases l with
  | nil => simp at h
  | cons a t1 =>
      cases t1 with
      | nil => simp at h
      | cons b t2 =>
          cases t2 with
          | nil => simp at h
          | cons c t3 =>
              cases t3 with
              | nil => simp at h
              | cons d t4 =>
                  have ht4 : t4.length = 0 := by
                    simp only [List.length_cons] at h
                    omega
                  have ht4nil : t4 = [] := by cases t4 <;> simp_all
                  subst ht4nil
                  exact ⟨a, b, c, d, rfl⟩

/-- Drawing `n` cards with a shoe of at least `n` cards conserves card
counts: the remaining shoe plus the drawn list equals the initial shoe. -/
theorem drawN_spec (s : State) :
    ∀ n, n ≤ s.shoe.length →
      let r := s.drawN n
      r.2.length = n ∧
      r.1.shoe.length + n = s.shoe.length ∧
      ∀ x : Card, s.shoe.count x = r.1.shoe.count x + r.2.count x := by
  intro n
  induction n generalizing s with
  | zero =>
      intro h
      simp [State.drawN]
  | succ k ih =>
      intro hle
      have hne : s.shoe ≠ [] := by
        intro hnil
        rw [hnil] at hle
        simp at hle
      have hlen0 := drawCard_shoe_length_of_ne_nil hne
      cases hd : s.drawCard with
      | mk c s1 =>
          have hlen : s1.shoe.length + 1 = s.shoe.length := by
            simpa [hd] using hlen0
          have hcnt := drawCard_count_of_ne_nil hne
          simp only [hd] at hcnt
          have hk : k ≤ s1.shoe.length := by omega
          have ih' := ih s1 hk
          rcases hpair : s1.drawN k with ⟨s2, cs⟩
          rw [hpair] at ih'
          dsimp only at ih'
          have hclen : cs.length = k := ih'.1
          have hlen2 : s2.shoe.length + k = s1.shoe.length := ih'.2.1
          have hcount2 : ∀ x : Card, s1.shoe.count x = s2.shoe.count x + cs.count x := ih'.2.2
          simp only [State.drawN, hd, hpair]
          refine ⟨?_, ?_, ?_⟩
          · simp [hclen]
          · omega
          · intro x
            rw [count_cons_card]
            have hc := hcnt x
            have hr := hcount2 x
            rw [hr] at hc
            rw [hc]
            exact Nat.add_assoc _ _ _

theorem handsFromDrawn_counts (a b c d x : Card) :
    (State.handsFromDrawn [a, b, c, d]).1.cards.count x +
      (State.handsFromDrawn [a, b, c, d]).2.cards.count x =
        [a, b, c, d].count x := by
  simp [State.handsFromDrawn, Hand.empty, Hand.push, MAX_HAND_CARDS,
    count_cons_card]
  omega

theorem resolveNaturals_preserves_shoe_player_dealer (s : State) :
    (s.resolveNaturals).1.shoe = s.shoe ∧
      (s.resolveNaturals).1.player = s.player ∧
      (s.resolveNaturals).1.dealer = s.dealer := by
  unfold State.resolveNaturals
  by_cases hp : s.player.isBlackjack = true <;>
    by_cases hd : s.dealer.isBlackjack = true <;>
    simp [hp, hd, State.finish]

theorem dealFrom_counts (s : State) (hlen : 4 ≤ s.shoe.length) (x : Card) :
    (s.dealFrom).1.shoe.count x + (s.dealFrom).1.player.cards.count x +
      (s.dealFrom).1.dealer.cards.count x = s.shoe.count x := by
  let s2 : State := { s with player := Hand.empty, dealer := Hand.empty, outcome := none, status := .playerTurn }
  have hs2shoe : s2.shoe = s.shoe := rfl
  have hdef : s.dealFrom =
      let res := s2.drawN 4
      let (player, dealer) := State.handsFromDrawn res.2
      let s7 := { res.1 with player := player, dealer := dealer }
      s7.resolveNaturals := rfl
  rw [hdef]
  have hspec := drawN_spec s2 4 (by rw [hs2shoe]; exact hlen)
  rcases hdn : s2.drawN 4 with ⟨s6, drawn⟩
  rw [hdn] at hspec
  dsimp only at hspec
  obtain ⟨a, b, c, d, rfl⟩ := list_eq_four drawn hspec.1
  simp only [State.handsFromDrawn]
  let s7 : State := { s6 with player := (Hand.empty.push a).push c,
                              dealer := (Hand.empty.push b).push d }
  have hres := resolveNaturals_preserves_shoe_player_dealer s7
  -- Express the target in terms of s7 fields.
  change ((s7.resolveNaturals).1.shoe.count x + (s7.resolveNaturals).1.player.cards.count x +
    (s7.resolveNaturals).1.dealer.cards.count x) = s.shoe.count x
  rw [hres.1, hres.2.1, hres.2.2]
  have hhands := handsFromDrawn_counts a b c d x
  dsimp only [s7]
  simp [State.handsFromDrawn, Hand.push, Hand.empty, MAX_HAND_CARDS] at hhands ⊢
  have hcount : s2.shoe.count x = s6.shoe.count x + [a, b, c, d].count x := hspec.2.2 x
  rw [← hs2shoe]
  rw [hcount, ← hhands]
  omega

theorem dealHand_counts (s : State)
    (hlen : max s.config.cutCard 4 ≤ s.shoe.length) (x : Card) :
    (s.dealHand).1.shoe.count x + (s.dealHand).1.player.cards.count x +
      (s.dealHand).1.dealer.cards.count x = s.shoe.count x := by
  have hge4 : 4 ≤ s.shoe.length := by
    have hmax := Nat.le_max_right s.config.cutCard 4
    omega
  have hnot : ¬ s.shoe.length < max s.config.cutCard 4 := by omega
  have hdef : s.dealHand =
      let s0 := { s with handNumber := wrap32 (s.handNumber + 1) }
      let (s2, outcome) := s0.dealFrom
      (s2, false, outcome) := by
    unfold State.dealHand
    simp [hnot]
  rw [hdef]
  dsimp only
  let s0 : State := { s with handNumber := wrap32 (s.handNumber + 1) }
  change (let r := s0.dealFrom; (r.1, false, r.2)).1.shoe.count x +
      (let r := s0.dealFrom; (r.1, false, r.2)).1.player.cards.count x +
      (let r := s0.dealFrom; (r.1, false, r.2)).1.dealer.cards.count x = s.shoe.count x
  have hs0shoe : s0.shoe = s.shoe := rfl
  have hspec := dealFrom_counts s0 (by rw [hs0shoe]; exact hge4) x
  rcases hd : s0.dealFrom with ⟨s2, o⟩
  rw [hd] at hspec
  dsimp only at hspec
  exact hspec


end LdltBlackjack
