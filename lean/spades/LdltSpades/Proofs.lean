import LdltSpades.Hash

/-!
# Kernel-checked invariants for `ldlt-spades`

This module proves trick rules, contract tie behavior, legal-move
soundness/completeness, card conservation, scoring formulas and bag bounds,
nil isolation from regular contract tricks, rejection immutability, masked-view
redaction, and golden vectors/hashes. All proofs use Lean core; concrete large
hash checks use the documented `native_decide` boundary.
-/

namespace LdltSpades

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Card comparison and trick-winner rules -/

theorem cardBeats_spade_of_not_spade (card incumbent : Card) (led : Suit)
    (hc : card.suit = .spades) (hi : incumbent.suit ≠ .spades) :
    cardBeats card incumbent led = true := by
  simp [cardBeats, hc, hi]

theorem cardBeats_not_spade_of_spade (card incumbent : Card) (led : Suit)
    (hc : card.suit ≠ .spades) (hi : incumbent.suit = .spades) :
    cardBeats card incumbent led = false := by
  simp [cardBeats, hc, hi]

theorem cardBeats_spades_iff (card incumbent : Card) (led : Suit)
    (hc : card.suit = .spades) (hi : incumbent.suit = .spades) :
    cardBeats card incumbent led = decide (card.rank > incumbent.rank) := by
  simp [cardBeats, hc, hi]

theorem cardBeats_off_suit_never (card incumbent : Card) (led : Suit)
    (hc : card.suit ≠ .spades) (hled : card.suit ≠ led) :
    cardBeats card incumbent led = false := by
  simp [cardBeats, hc, hled]

theorem cardBeats_led_suit (card incumbent : Card) (led : Suit)
    (hc : card.suit = led) (hi : incumbent.suit = led) :
    cardBeats card incumbent led = decide (card.rank > incumbent.rank) := by
  by_cases hs : led = .spades
  · subst hs
    simp [cardBeats, hc, hi]
  · have hc' : card.suit ≠ .spades := by rw [hc]; exact hs
    have hi' : incumbent.suit ≠ .spades := by rw [hi]; exact hs
    simp [cardBeats, hc, hi, hc', hi']

theorem cardBeats_irrefl (card : Card) (led : Suit) :
    cardBeats card card led = false := by
  unfold cardBeats
  by_cases hs : card.suit = .spades <;> simp [hs]

theorem cardBeats_led_beats_off_suit (card incumbent : Card) (led : Suit)
    (hled : led ≠ .spades) (hc : card.suit = led) (hi : incumbent.suit ≠ led)
    (hinc : incumbent.suit ≠ .spades) :
    cardBeats card incumbent led = true := by
  unfold cardBeats
  have hc' : card.suit ≠ .spades := by rw [hc]; exact hled
  have hceq : (card.suit == led) = true := by rw [hc]; simp
  have hine : (incumbent.suit == led) = false := by simp [hi]
  have hinc' : (incumbent.suit == .spades) = false := by simp [hinc]
  simp [hc', hinc', hceq, hine]

theorem foldl_pick_mem {α : Type} (f : α → α → α) (l : List α) (init : α)
    (h : ∀ a b, f a b = a ∨ f a b = b) :
    l.foldl f init = init ∨ l.foldl f init ∈ l := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a rest ih =>
      simp only [List.foldl_cons]
      have hstep := h init a
      rcases hstep with heq | heq
      · rw [heq]
        rcases ih init with hout | hout
        · left; exact hout
        · right; exact List.Mem.tail a hout
      · rw [heq]
        rcases ih a with hout | hout
        · right; rw [hout]; exact List.Mem.head rest
        · right; exact List.Mem.tail a hout

theorem trickWinner_mem {plays : List TrickPlay} {seat : Seat}
    (h : trickWinner plays = some seat) :
    ∃ play ∈ plays, play.player = seat := by
  cases plays with
  | nil => simp [trickWinner] at h
  | cons first rest =>
      simp only [trickWinner, Option.some.injEq] at h
      let pick := fun (best play : TrickPlay) =>
        if cardBeats play.card best.card first.card.suit then play else best
      have hpick : ∀ a b, pick a b = a ∨ pick a b = b := by
        intro a b
        unfold pick
        split <;> simp
      have hpickfold : rest.foldl pick first =
          rest.foldl (fun best play =>
            if cardBeats play.card best.card first.card.suit = true then play else best) first := rfl
      have hout := foldl_pick_mem pick rest first hpick
      rcases hout with heq | hmem
      · refine ⟨first, by simp, ?_⟩
        rw [hpickfold, heq] at h
        exact h
      · refine ⟨rest.foldl pick first, ?_, ?_⟩
        · exact List.Mem.tail first hmem
        · rw [hpickfold] at h
          exact h

theorem trickWinner_empty : trickWinner [] = none := rfl

theorem trickWinner_single (p : TrickPlay) :
    trickWinner [p] = some p.player := by
  simp [trickWinner]

/-- Highest spade wins a trick containing a spade. -/
theorem trickWinner_trump_high_spade :
    trickWinner
      [ { player := .zero, card := (38 : Card) }   -- AH
      , { player := .one, card := (39 : Card) }    -- 2S
      , { player := .two, card := (50 : Card) }    -- KS
      , { player := .three, card := (51 : Card) }  -- AS
      ] = some .three := by
  decide

/-- Off-suit non-spades cannot win when the led suit is present. -/
theorem trickWinner_led_suit_beats_off_suit :
    trickWinner
      [ { player := .zero, card := (0 : Card) }    -- 2C
      , { player := .one, card := (1 : Card) }     -- 3C
      , { player := .two, card := (12 : Card) }    -- AC
      , { player := .three, card := (13 : Card) }  -- 2D
      ] = some .two := by
  decide

/-- A spade lead can be won only by a higher spade. -/
theorem trickWinner_spade_lead :
    trickWinner
      [ { player := .zero, card := (51 : Card) }   -- AS
      , { player := .one, card := (50 : Card) }    -- KS
      , { player := .two, card := (27 : Card) }    -- 2H
      , { player := .three, card := (11 : Card) }  -- KC
      ] = some .zero := by
  decide

/-! ## Bidding contract selection -/

theorem contractFromBids_higher_zero (dealer : Seat) (bids : Quad (Option Nat))
    (h : (teamBidsOf bids).get .zero > (teamBidsOf bids).get .one) :
    contractFromBids dealer bids = (Team.zero, (teamBidsOf bids).get .zero) := by
  unfold contractFromBids
  simp [h]

theorem contractFromBids_higher_one (dealer : Seat) (bids : Quad (Option Nat))
    (h : (teamBidsOf bids).get .one > (teamBidsOf bids).get .zero) :
    contractFromBids dealer bids = (Team.one, (teamBidsOf bids).get .one) := by
  unfold contractFromBids
  have hnot : ¬ (teamBidsOf bids).get .zero > (teamBidsOf bids).get .one := by omega
  simp [h, hnot]

theorem contractFromBids_all_zero (dealer : Seat) :
    contractFromBids dealer (Quad.same (some 0)) = (dealer.next.team, 0) := by
  cases dealer <;> decide

theorem contractFromBids_all_none (dealer : Seat) :
    contractFromBids dealer (Quad.same none) = (dealer.next.team, 0) := by
  cases dealer <;> decide

/-- A zero-total tie goes to the team whose last positive bid appears first. -/
theorem contractFromBids_tie_example :
    contractFromBids .zero
      { q0 := some 0, q1 := some 4, q2 := some 7, q3 := some 3 } =
      (Team.zero, 7) := by
  decide

theorem contractFromBids_all_zero_example :
    contractFromBids .zero (Quad.same (some 0)) = (Team.one, 0) := by
  decide

/-! ## Legal move membership, soundness, and completeness -/

theorem mem_legalMovesFor_iff (g : Game) (seat : Seat) (a : Action) :
    a ∈ g.legalMovesFor seat ↔
      g.isMatchOver = false ∧ g.currentPlayer = some seat ∧
        match g.phase with
        | .bidding =>
            ∃ n, a = .bid n ∧
              (if g.config.nilBidsEnabled then n ≤ 13 else 1 ≤ n ∧ n ≤ 13)
        | .playing =>
            ∃ c, a = .playCard c ∧ c ∈ g.hand seat ∧
              g.playAllowed seat c = true
        | .handComplete => False := by
  unfold Game.legalMovesFor
  by_cases hover : g.isMatchOver = true
  · have hcond : (g.isMatchOver || g.currentPlayer != some seat) = true := by
      simp [hover]
    simp [hcond, hover]
  · have hoverF : g.isMatchOver = false := by cases h : g.isMatchOver <;> simp_all
    by_cases hcur : g.currentPlayer = some seat
    · have hcond : (g.isMatchOver || g.currentPlayer != some seat) = false := by
        simp [hoverF, hcur]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      simp only [hoverF, hcur, true_and]
      cases g.phase with
      | bidding =>
          by_cases hnil : g.config.nilBidsEnabled = true
          · simp only [hnil, ↓reduceIte]
            constructor
            · intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨k, hk, hka⟩
              rw [List.mem_range] at hk
              rw [Nat.zero_add] at hka
              exact ⟨k, hka.symm, by omega⟩
            · rintro ⟨n, rfl, hn⟩
              rw [List.mem_map]
              refine ⟨n, ?_, ?_⟩
              · rw [List.mem_range]; omega
              · simp
          · have hnilF : g.config.nilBidsEnabled = false := by
              cases h : g.config.nilBidsEnabled <;> simp_all
            simp only [hnilF, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨k, hk, hka⟩
              rw [List.mem_range] at hk
              refine ⟨1 + k, hka.symm, ?_⟩
              omega
            · rintro ⟨n, rfl, h1, h13⟩
              rw [List.mem_map]
              refine ⟨n - 1, ?_, ?_⟩
              · rw [List.mem_range]; omega
              · show Action.bid (1 + (n - 1)) = Action.bid n
                have : 1 + (n - 1) = n := by omega
                rw [this]
      | playing =>
          rw [List.mem_map]
          constructor
          · rintro ⟨c, hc, rfl⟩
            rw [List.mem_filter] at hc
            exact ⟨c, rfl, hc.1, hc.2⟩
          · rintro ⟨c, rfl, hc, hallowed⟩
            refine ⟨c, ?_, rfl⟩
            rw [List.mem_filter]
            exact ⟨hc, hallowed⟩
      | handComplete => simp
    · have hcurF : g.currentPlayer ≠ some seat := hcur
      have hcond : (g.isMatchOver || g.currentPlayer != some seat) = true := by
        simp [hoverF, hcurF]
      simp [hcond, hoverF, hcurF]

theorem legalMovesFor_bidding_sound {g : Game} {seat : Seat} {a : Action}
    (h : a ∈ g.legalMovesFor seat) (hphase : g.phase = .bidding) :
    g.isMatchOver = false ∧ g.currentPlayer = some seat ∧
      ∃ n, a = .bid n ∧
        (if g.config.nilBidsEnabled then n ≤ 13 else 1 ≤ n ∧ n ≤ 13) := by
  have hiff := (mem_legalMovesFor_iff g seat a).1 h
  rcases hiff with ⟨hover, hcur, hrest⟩
  refine ⟨hover, hcur, ?_⟩
  simpa [hphase] using hrest

theorem legalMovesFor_bidding_complete {g : Game} {seat : Seat} {n : Nat}
    (hover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .bidding)
    (hrange : if g.config.nilBidsEnabled then n ≤ 13 else 1 ≤ n ∧ n ≤ 13) :
    Action.bid n ∈ g.legalMovesFor seat := by
  rw [mem_legalMovesFor_iff]
  refine ⟨hover, hcur, ?_⟩
  rw [hphase]
  exact ⟨n, rfl, hrange⟩

theorem legalMovesFor_playing_sound {g : Game} {seat : Seat} {a : Action}
    (h : a ∈ g.legalMovesFor seat) (hphase : g.phase = .playing) :
    g.isMatchOver = false ∧ g.currentPlayer = some seat ∧
      ∃ c, a = .playCard c ∧ c ∈ g.hand seat ∧
        g.playAllowed seat c = true := by
  have hiff := (mem_legalMovesFor_iff g seat a).1 h
  rcases hiff with ⟨hover, hcur, hrest⟩
  refine ⟨hover, hcur, ?_⟩
  simpa [hphase] using hrest

theorem legalMovesFor_playing_complete {g : Game} {seat : Seat} {c : Card}
    (hover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .playing) (hmem : c ∈ g.hand seat)
    (hallowed : g.playAllowed seat c = true) :
    Action.playCard c ∈ g.legalMovesFor seat := by
  rw [mem_legalMovesFor_iff]
  refine ⟨hover, hcur, ?_⟩
  rw [hphase]
  exact ⟨c, rfl, hmem, hallowed⟩

theorem legalMovesFor_handComplete_empty (g : Game) (seat : Seat)
    (hover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .handComplete) :
    g.legalMovesFor seat = [] := by
  unfold Game.legalMovesFor
  simp [hover, hcur, hphase]

theorem legalMoves_bidding_order (g : Game) (seat : Seat)
    (hover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .bidding) :
    g.legalMovesFor seat =
      (let firstBid := if g.config.nilBidsEnabled then 0 else 1
       (List.range (14 - firstBid)).map (fun k => Action.bid (firstBid + k))) := by
  unfold Game.legalMovesFor
  simp [hover, hcur, hphase]

theorem legalMoves_bidding_nil_disabled (g : Game) (seat : Seat)
    (hover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .bidding)
    (hnil : g.config.nilBidsEnabled = false) :
    g.legalMovesFor seat = (List.range 13).map (fun k => Action.bid (1 + k)) := by
  rw [legalMoves_bidding_order g seat hover hcur hphase]
  simp [hnil]

theorem legalMoves_bidding_nil_enabled (g : Game) (seat : Seat)
    (hover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .bidding)
    (hnil : g.config.nilBidsEnabled = true) :
    g.legalMovesFor seat = (List.range 14).map Action.bid := by
  rw [legalMoves_bidding_order g seat hover hcur hphase]
  simp [hnil]

theorem legalMoves_playing_filter (g : Game) (seat : Seat)
    (hover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .playing) :
    g.legalMovesFor seat =
      ((g.hand seat).filter (fun c => g.playAllowed seat c = true)).map Action.playCard := by
  unfold Game.legalMovesFor
  simp [hover, hcur, hphase]

/-! ## Spade lead and follow-suit rules in `playAllowed` -/

theorem List.all_eq_false_of_mem {α : Type} {p : α → Bool} {l : List α} {a : α}
    (ha : a ∈ l) (hp : p a = false) : l.all p = false := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [List.all_cons]
      rcases List.mem_cons.mp ha with rfl | htail
      · simp [hp]
      · by_cases hx : p x = true
        · simp [hx, ih htail]
        · cases h : p x <;> simp_all

theorem playAllowed_lead_spade_blocked (g : Game) (seat : Seat) (c : Card)
    (htrick : g.currentTrick = [])
    (hbroken : g.spadesBroken = false)
    (hc : c.suit = .spades)
    (d : Card) (hd : d ∈ g.hand seat) (hnd : d.suit ≠ .spades) :
    g.playAllowed seat c = false := by
  unfold Game.playAllowed
  rw [htrick]
  have hall : (g.hand seat).all (fun x => x.suit == .spades) = false := by
    apply List.all_eq_false_of_mem (a := d) hd
    simp [hnd]
  simp [hbroken, hc, hall]

theorem playAllowed_lead_only_spades (g : Game) (seat : Seat) (c : Card)
    (htrick : g.currentTrick = [])
    (hbroken : g.spadesBroken = false)
    (hc : c.suit = .spades)
    (hall : (g.hand seat).all (fun x => x.suit == .spades) = true) :
    g.playAllowed seat c = true := by
  unfold Game.playAllowed
  rw [htrick]
  simp [hbroken, hc, hall]

theorem playAllowed_lead_broken_spade (g : Game) (seat : Seat) (c : Card)
    (htrick : g.currentTrick = [])
    (hbroken : g.spadesBroken = true)
    (hc : c.suit = .spades) :
    g.playAllowed seat c = true := by
  unfold Game.playAllowed
  rw [htrick]
  simp [hbroken]

theorem playAllowed_follow_suit_required (g : Game) (seat : Seat) (c : Card)
    (first : TrickPlay) (rest : List TrickPlay)
    (htrick : g.currentTrick = first :: rest)
    (hhas : (g.hand seat).any (fun x => x.suit == first.card.suit) = true)
    (hc : c.suit ≠ first.card.suit) :
    g.playAllowed seat c = false := by
  unfold Game.playAllowed
  rw [htrick]
  simp [hhas, hc]

theorem playAllowed_follow_suit_allowed (g : Game) (seat : Seat) (c : Card)
    (first : TrickPlay) (rest : List TrickPlay)
    (htrick : g.currentTrick = first :: rest)
    (hc : c.suit = first.card.suit) :
    g.playAllowed seat c = true := by
  unfold Game.playAllowed
  rw [htrick]
  simp [hc]

theorem playAllowed_void_any_card (g : Game) (seat : Seat) (c : Card)
    (first : TrickPlay) (rest : List TrickPlay)
    (htrick : g.currentTrick = first :: rest)
    (hvoid : (g.hand seat).any (fun x => x.suit == first.card.suit) = false) :
    g.playAllowed seat c = true := by
  unfold Game.playAllowed
  rw [htrick]
  simp [hvoid]

/-! ## Card conservation -/

def handCardCount (g : Game) : Nat :=
  (g.hand .zero).length + (g.hand .one).length +
    (g.hand .two).length + (g.hand .three).length

/-- Total number of live cards: cards in all four hands, cards in the
current trick, and four cards per completed trick. -/
def stateCardCount (g : Game) : Nat :=
  handCardCount g + g.currentTrick.length + 4 * g.trickHistory.length

theorem sortCards_length (xs : List Card) : (sortCards xs).length = xs.length := by
  unfold sortCards
  have hfold : ∀ (acc : List Card) (ys : List Card),
      (ys.foldl (fun acc c => insertSortedTotal c acc) acc).length =
        acc.length + ys.length := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y rest ih =>
        simp only [List.foldl_cons, List.length_cons]
        have hins : ∀ (c : Card) (l : List Card),
            (insertSortedTotal c l).length = l.length + 1 := by
          intro c l
          induction l with
          | nil => simp [insertSortedTotal]
          | cons x xs ihx =>
              unfold insertSortedTotal
              split <;> simp [ihx]
        rw [ih (insertSortedTotal y acc), hins y acc]
        omega
  simpa using hfold [] xs

theorem dealCardsFor_length (perm : List Card) (seat : Seat) :
    (dealCardsFor perm seat).length = 13 := by
  unfold dealCardsFor
  rw [sortCards_length]
  simp

theorem dealHands_hand_length (perm : List Card) (seat : Seat) :
    (dealHands perm).get seat = (dealCardsFor perm seat) := by
  cases seat <;> rfl

theorem setupHand_handCardCount (g : Game) (perm : List Card) :
    handCardCount (Game.setupHand g perm) = 52 := by
  have h0 : (dealCardsFor perm .zero).length = 13 := dealCardsFor_length perm .zero
  have h1 : (dealCardsFor perm .one).length = 13 := dealCardsFor_length perm .one
  have h2 : (dealCardsFor perm .two).length = 13 := dealCardsFor_length perm .two
  have h3 : (dealCardsFor perm .three).length = 13 := dealCardsFor_length perm .three
  simp [handCardCount, Game.setupHand, Game.hand, dealHands, Quad.get, h0, h1, h2, h3]

theorem setupHand_stateCardCount (g : Game) (perm : List Card) :
    stateCardCount (Game.setupHand g perm) = 52 := by
  unfold stateCardCount
  rw [setupHand_handCardCount]
  simp [Game.setupHand]

theorem newGame_stateCardCount (config : Config) :
    stateCardCount (Game.newGame config) = 52 := by
  unfold Game.newGame
  exact setupHand_stateCardCount _ _

theorem fromPermutationGame_stateCardCount (config : Config) (perm : List Card)
    {g : Game} (h : Game.fromPermutationGame config perm = .ok g) :
    stateCardCount g = 52 := by
  unfold Game.fromPermutationGame at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact setupHand_stateCardCount _ _

theorem removeFirst_length_of_mem {c : Card} {l : List Card} (h : c ∈ l) :
    (removeFirst c l).1.length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      unfold removeFirst
      by_cases hx : x = c
      · simp [hx]
      · simp only [hx, if_false]
        have hmem : c ∈ xs := by
          rcases List.mem_cons.mp h with heq | htail
          · exact absurd heq.symm hx
          · exact htail
        have hrec := ih hmem
        cases hf : (removeFirst c xs).2 <;> simp [hf] at hrec ⊢ <;> omega

theorem pushBounded_length_lt {α : Type} (xs : List α) (capacity : Nat) (x : α)
    (h : xs.length < capacity) :
    (Game.pushBounded xs capacity x).length = xs.length + 1 := by
  simp [Game.pushBounded, h]

theorem pushBounded_length_not_lt {α : Type} (xs : List α) (capacity : Nat) (x : α)
    (h : ¬ xs.length < capacity) :
    (Game.pushBounded xs capacity x).length = xs.length := by
  simp [Game.pushBounded, h]

theorem handCardCount_set (g : Game) (seat : Seat) (h : List Card) :
    handCardCount { g with hands := g.hands.set seat h } =
      handCardCount g - (g.hand seat).length + h.length := by
  cases seat <;>
    simp only [handCardCount, Game.hand, Quad.set, Quad.get] <;>
    omega

theorem scoreHand_card_fields (g : Game) :
    (Game.scoreHand g).1.hands = g.hands ∧
    (Game.scoreHand g).1.currentTrick = g.currentTrick ∧
    (Game.scoreHand g).1.trickHistory = g.trickHistory := by
  simp [Game.scoreHand]

theorem stateCardCount_scoreHand (g : Game) :
    stateCardCount (Game.scoreHand g).1 = stateCardCount g := by
  simp only [stateCardCount, handCardCount, Game.hand]
  unfold Game.scoreHand
  dsimp only

theorem handCardCount_set_remove (g : Game) (seat : Seat) (card : Card)
    (hmem : card ∈ g.hand seat) :
    handCardCount { g with hands := g.hands.set seat (removeCard (g.hand seat) card).1 } + 1 =
      handCardCount g := by
  have hlen : (removeCard (g.hand seat) card).1.length + 1 = (g.hand seat).length := by
    unfold removeCard
    exact removeFirst_length_of_mem hmem
  have hge : (g.hand seat).length ≤ handCardCount g := by
    cases seat <;>
      simp only [handCardCount, Game.hand, Quad.get] <;>
      omega
  rw [handCardCount_set]
  omega

theorem applyBid_cardCount {g : Game} {actor : Seat} {bid : Nat} {g' : Game} {ev : Event}
    (h : g.applyBid actor bid = .ok (g', ev)) :
    stateCardCount g' = stateCardCount g := by
  unfold Game.applyBid at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [stateCardCount, handCardCount, Game.hand]
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [stateCardCount, handCardCount, Game.hand]

theorem playIncompleteState_cardCount (g : Game) (actor : Seat) (card : Card)
    (hmem : card ∈ g.hand actor) (htrick : g.currentTrick.length < 4) :
    stateCardCount (Game.playIncompleteState g actor card) = stateCardCount g := by
  have hHand := handCardCount_set_remove g actor card hmem
  have htrick' : (Game.playTrick g actor card).length = g.currentTrick.length + 1 := by
    unfold Game.playTrick
    exact pushBounded_length_lt g.currentTrick 4 _ htrick
  have hSC : stateCardCount (Game.playIncompleteState g actor card) =
      handCardCount { g with hands := g.hands.set actor (removeCard (g.hand actor) card).1 }
        + (Game.playTrick g actor card).length + 4 * g.trickHistory.length := by
    unfold Game.playIncompleteState
    rfl
  rw [hSC, htrick']
  unfold stateCardCount
  rw [← hHand]
  omega

theorem playG1_cardCount (g : Game) (actor : Seat) (card : Card)
    (hmem : card ∈ g.hand actor) (htrick : g.currentTrick.length < 4)
    (hhist : g.trickHistory.length < 13)
    (hfull : (Game.playTrick g actor card).length ≥ 4) :
    stateCardCount (Game.playG1 g actor card) = stateCardCount g := by
  have hHand := handCardCount_set_remove g actor card hmem
  have htrick' : (Game.playTrick g actor card).length = g.currentTrick.length + 1 := by
    unfold Game.playTrick
    exact pushBounded_length_lt g.currentTrick 4 _ htrick
  have hhist' : (Game.playHistory g actor card).length = g.trickHistory.length + 1 := by
    unfold Game.playHistory
    exact pushBounded_length_lt g.trickHistory 13 _ hhist
  have hSC : stateCardCount (Game.playG1 g actor card) =
      handCardCount { g with hands := g.hands.set actor (removeCard (g.hand actor) card).1 }
        + 4 * (Game.playHistory g actor card).length := by
    unfold Game.playG1
    rfl
  rw [hSC, hhist']
  unfold stateCardCount
  rw [← hHand]
  omega

theorem playCompleteState_cardCount (g : Game) (actor : Seat) (card : Card) :
    stateCardCount (Game.playCompleteState g actor card) =
      stateCardCount (Game.playG1 g actor card) := by
  have hmeta : stateCardCount
      { (Game.scoreHand (Game.playG1 g actor card)).1 with
          phase := .handComplete
          currentPlayer := none
          handResult := some (Game.scoreHand (Game.playG1 g actor card)).2 } =
      stateCardCount (Game.scoreHand (Game.playG1 g actor card)).1 := rfl
  unfold Game.playCompleteState
  dsimp only
  rw [hmeta, stateCardCount_scoreHand]

theorem playNormalState_cardCount (g : Game) (actor : Seat) (card : Card) :
    stateCardCount (Game.playNormalState g actor card) =
      stateCardCount (Game.playG1 g actor card) := by
  unfold Game.playNormalState
  rfl

theorem applyPlaySuccess_cardCount (g : Game) (actor : Seat) (card : Card)
    (hmem : card ∈ g.hand actor) (htrick : g.currentTrick.length < 4)
    (hhist : g.trickHistory.length < 13) :
    stateCardCount (Game.applyPlaySuccess g actor card).1 = stateCardCount g := by
  unfold Game.applyPlaySuccess
  dsimp only
  split
  · rename_i hlt
    exact playIncompleteState_cardCount g actor card hmem htrick
  · rename_i hnot
    have hfull : (Game.playTrick g actor card).length ≥ 4 := by omega
    split
    · exact (playCompleteState_cardCount g actor card).trans
        (playG1_cardCount g actor card hmem htrick hhist hfull)
    · exact (playNormalState_cardCount g actor card).trans
        (playG1_cardCount g actor card hmem htrick hhist hfull)

theorem applyPlayCard_ok_iff (g : Game) (actor : Seat) (card : Card)
    (result : Game × Event) :
    g.applyPlayCard actor card = .ok result ↔
      (g.hand actor).contains card = true ∧
      Game.playLeadError? g actor card = none ∧
      result = Game.applyPlaySuccess g actor card := by
  unfold Game.applyPlayCard
  by_cases hc : (g.hand actor).contains card = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : Game.playLeadError? g actor card <;> simp [h]
    exact ⟨fun he => he.symm, fun he => he.symm⟩
  · simp only [hc, Bool.not_false, Bool.true_eq_false, ↓reduceIte, false_and, iff_false]
    simp

theorem applyPlayCard_cardCount {g : Game} {actor : Seat} {card : Card}
    {g' : Game} {ev : Event}
    (htrick : g.currentTrick.length < 4)
    (hhist : g.trickHistory.length < 13)
    (h : g.applyPlayCard actor card = .ok (g', ev)) :
    stateCardCount g' = stateCardCount g := by
  have hok := (applyPlayCard_ok_iff g actor card (g', ev)).1 h
  rcases hok with ⟨hc, _, hres⟩
  have hmem : card ∈ g.hand actor := (List.contains_iff_mem).1 hc
  have hg' : g' = (Game.applyPlaySuccess g actor card).1 := congrArg Prod.fst hres
  rw [hg']
  exact applyPlaySuccess_cardCount g actor card hmem htrick hhist


/-- Card-conservation side condition: bidding/hand-complete states carry no
play bounds, while a playing state has room in the current trick and trick
history. -/
def PlayBounds (g : Game) : Prop :=
  g.phase ≠ .playing ∨ (g.currentTrick.length < 4 ∧ g.trickHistory.length < 13)

theorem setupHand_playBounds (g : Game) (perm : List Card) :
    PlayBounds (Game.setupHand g perm) := by
  left
  unfold Game.setupHand
  simp

theorem apply_cardCount {g : Game} {action : Action} {g' : Game} {ev : Event}
    (hb : PlayBounds g)
    (h : g.apply action = .ok (g', ev)) :
    stateCardCount g' = stateCardCount g := by
  unfold Game.apply at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i seat hcur
        unfold Game.applyForCurrent at h
        cases hphase : g.phase with
        | bidding =>
            simp only [hphase, ↓reduceIte] at h
            cases action with
            | bid bid => exact applyBid_cardCount h
            | playCard card => simp [Game.applyForCurrent, hphase] at h
        | playing =>
            simp only [hphase, ↓reduceIte] at h
            have hbp : g.currentTrick.length < 4 ∧ g.trickHistory.length < 13 := by
              rcases hb with hne | hp
              · exact absurd hphase hne
              · exact hp
            cases action with
            | playCard card =>
                exact applyPlayCard_cardCount hbp.1 hbp.2 h
            | bid bid => simp [Game.applyForCurrent, hphase] at h
        | handComplete => simp [Game.applyForCurrent, hphase] at h


/-! ## Scoring formulas, bag bounds, and nil separation -/

theorem satAddU8_zero_left_le (x : Nat) (h : x ≤ 255) : satAddU8 0 x = x := by
  unfold satAddU8 satAddNat
  omega

theorem satAddU8_zero_assoc (x y : Nat) :
    satAddU8 (satAddU8 0 x) y = satAddU8 x y := by
  unfold satAddU8 satAddNat
  by_cases hx : x ≤ 255
  · by_cases hxy : x + y ≤ 255 <;> by_cases hy : y ≤ 255 <;> simp_all <;> omega
  · have : 255 ≤ x := by omega
    by_cases hy : y ≤ 255 <;> simp_all <;> omega

theorem int_neg_mul_nonpos (n : Nat) (c : Int) (hc : 0 ≤ c) :
    -(Int.ofNat n * c) ≤ 0 := by
  change -((n : Int) * c) ≤ 0
  have h := Int.mul_nonneg (Int.natCast_nonneg n) hc
  omega

theorem scoreTwoSeats_bagsAfter_lt_ten (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    (Game.scoreTwoSeats bags team bA tA bB tB).bagsAfter < 10 := by
  unfold Game.scoreTwoSeats
  exact Nat.mod_lt _ (by decide)

theorem scoreTwoSeats_bagPenalty_nonpos (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    (Game.scoreTwoSeats bags team bA tA bB tB).bagPenalty ≤ 0 := by
  unfold Game.scoreTwoSeats
  dsimp only
  exact int_neg_mul_nonpos _ BAG_PENALTY (by decide)

theorem scoreTwoSeats_scoreDelta_eq (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    (Game.scoreTwoSeats bags team bA tA bB tB).scoreDelta =
      (Game.scoreTwoSeats bags team bA tA bB tB).contractPoints +
      (Game.scoreTwoSeats bags team bA tA bB tB).nilPoints +
      (Game.scoreTwoSeats bags team bA tA bB tB).bagPenalty := rfl

theorem scoreTwoSeats_bagsAfter_formula (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    let s := Game.scoreTwoSeats bags team bA tA bB tB
    s.bagsAfter = satAddU16 s.bagsBefore s.overtricks % BAGS_PER_PENALTY := by
  unfold Game.scoreTwoSeats
  dsimp only

theorem scoreTwoSeats_bagPenalty_formula (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    let s := Game.scoreTwoSeats bags team bA tA bB tB
    s.bagPenalty =
      -(Int.ofNat ((satAddU16 s.bagsBefore s.overtricks) / BAGS_PER_PENALTY) * BAG_PENALTY) := by
  unfold Game.scoreTwoSeats
  dsimp only

theorem scoreTwoSeats_made_iff (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    let s := Game.scoreTwoSeats bags team bA tA bB tB
    (s.made = true ↔ s.tricks ≥ s.bid) ∧
      (s.made = false ↔ ¬ s.tricks ≥ s.bid) := by
  unfold Game.scoreTwoSeats
  dsimp only
  simp

theorem scoreTwoSeats_contractPoints_eq (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    let s := Game.scoreTwoSeats bags team bA tA bB tB
    s.contractPoints =
      if s.tricks ≥ s.bid then Int.ofNat s.bid * 10 else -(Int.ofNat s.bid * 10) := by
  unfold Game.scoreTwoSeats
  dsimp only

theorem scoreTwoSeats_overtricks_eq (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    let s := Game.scoreTwoSeats bags team bA tA bB tB
    s.overtricks = if s.tricks ≥ s.bid then s.tricks - s.bid else 0 := by
  unfold Game.scoreTwoSeats
  dsimp only

theorem scoreTwoSeats_made_cases (bags : Nat) (team : Team)
    (bA tA bB tB : Nat) :
    let s := Game.scoreTwoSeats bags team bA tA bB tB
    (s.made = true → s.contractPoints = Int.ofNat s.bid * 10) ∧
    (s.made = false → s.contractPoints = -(Int.ofNat s.bid * 10)) := by
  unfold Game.scoreTwoSeats
  dsimp only
  constructor
  · intro h
    have hge := of_decide_eq_true h
    simp [hge]
  · intro h
    have hlt := of_decide_eq_false h
    simp [hlt]

theorem scoreTwoSeats_bag_accounting (bags : Nat) (team : Team)
    (bA tA bB tB : Nat)
    (h : bags + (Game.scoreTwoSeats bags team bA tA bB tB).overtricks < 65536) :
    let s := Game.scoreTwoSeats bags team bA tA bB tB
    s.bagsBefore = bags ∧
    s.bagsAfter = (bags + s.overtricks) % 10 ∧
    s.bagPenalty = -((Int.ofNat ((bags + s.overtricks) / 10)) * 100) := by
  have hform := scoreTwoSeats_bagsAfter_formula bags team bA tA bB tB
  have hpen := scoreTwoSeats_bagPenalty_formula bags team bA tA bB tB
  have hbagsBefore : (Game.scoreTwoSeats bags team bA tA bB tB).bagsBefore = bags := rfl
  have hle : bags + (Game.scoreTwoSeats bags team bA tA bB tB).overtricks ≤ 65535 := by omega
  have hraw : satAddU16 bags (Game.scoreTwoSeats bags team bA tA bB tB).overtricks =
      bags + (Game.scoreTwoSeats bags team bA tA bB tB).overtricks := by
    unfold satAddU16 satAddNat
    exact Nat.min_eq_right hle
  dsimp only
  refine ⟨hbagsBefore, ?_, ?_⟩
  · rw [hform, hbagsBefore, hraw]
    unfold BAGS_PER_PENALTY
    rfl
  · rw [hpen, hbagsBefore, hraw]
    unfold BAG_PENALTY BAGS_PER_PENALTY
    rfl

theorem scoreTwoSeats_nil_first (bags : Nat) (team : Team) (b t1 t2 : Nat)
    (hb : b > 0) (hb255 : b ≤ 255) (ht2 : t2 ≤ 255) :
    let s := Game.scoreTwoSeats bags team 0 t1 b t2
    s.bid = b ∧
    s.tricks = t2 ∧
    s.totalTricks = satAddU8 t1 t2 ∧
    s.nilPoints = (if t1 = 0 then NIL_BONUS else -NIL_BONUS) ∧
    (s.made = true → s.contractPoints = Int.ofNat b * 10 ∧ s.overtricks = t2 - b) ∧
    (s.made = false → s.contractPoints = -(Int.ofNat b * 10) ∧ s.overtricks = 0) := by
  have hbne : b ≠ 0 := by omega
  have hbid : satAddU8 0 b = b := satAddU8_zero_left_le b hb255
  have htrick : satAddU8 0 t2 = t2 := satAddU8_zero_left_le t2 ht2
  have htotal : satAddU8 (satAddU8 0 t1) t2 = satAddU8 t1 t2 := satAddU8_zero_assoc t1 t2
  unfold Game.scoreTwoSeats
  dsimp only
  simp only [hbne, if_false, if_true, hbid, htrick, htotal]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
  · intro h
    have hge := of_decide_eq_true h
    simp [hge]
  · intro h
    have hlt := of_decide_eq_false h
    simp [hlt]

theorem scoreTwoSeats_nil_second (bags : Nat) (team : Team) (b t1 t2 : Nat)
    (hb : b > 0) (hb255 : b ≤ 255) (ht1 : t1 ≤ 255) :
    let s := Game.scoreTwoSeats bags team b t1 0 t2
    s.bid = b ∧
    s.tricks = t1 ∧
    s.totalTricks = satAddU8 t1 t2 ∧
    s.nilPoints = (if t2 = 0 then NIL_BONUS else -NIL_BONUS) ∧
    (s.made = true → s.contractPoints = Int.ofNat b * 10 ∧ s.overtricks = t1 - b) ∧
    (s.made = false → s.contractPoints = -(Int.ofNat b * 10) ∧ s.overtricks = 0) := by
  have hbne : b ≠ 0 := by omega
  have hbid : satAddU8 0 b = b := satAddU8_zero_left_le b hb255
  have htrick : satAddU8 0 t1 = t1 := satAddU8_zero_left_le t1 ht1
  have htotal : satAddU8 (satAddU8 0 t1) t2 = satAddU8 t1 t2 := satAddU8_zero_assoc t1 t2
  unfold Game.scoreTwoSeats
  dsimp only
  simp only [hbne, if_false, if_true, hbid, htrick, htotal, Int.zero_add]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
  · intro h
    have hge := of_decide_eq_true h
    simp [hge]
  · intro h
    have hlt := of_decide_eq_false h
    simp [hlt]

theorem nilResultFor_success_iff (b t : Nat) :
    Game.nilResultFor b t = some .success ↔ b = 0 ∧ t = 0 := by
  unfold Game.nilResultFor
  by_cases hb : b = 0 <;> by_cases ht : t = 0 <;> simp [hb, ht]

theorem nilResultFor_failed_iff (b t : Nat) :
    Game.nilResultFor b t = some .failed ↔ b = 0 ∧ t ≠ 0 := by
  unfold Game.nilResultFor
  by_cases hb : b = 0 <;> by_cases ht : t = 0 <;> simp [hb, ht]

theorem nilResultsOf_success_iff (bids tricks : Quad Nat) (seat : Seat) :
    (Game.nilResultsOf bids tricks).get seat = some .success ↔
      bids.get seat = 0 ∧ tricks.get seat = 0 := by
  cases seat <;> simpa [Game.nilResultsOf, Quad.get] using nilResultFor_success_iff _ _

theorem nilResultsOf_failed_iff (bids tricks : Quad Nat) (seat : Seat) :
    (Game.nilResultsOf bids tricks).get seat = some .failed ↔
      bids.get seat = 0 ∧ tricks.get seat ≠ 0 := by
  cases seat <;> simpa [Game.nilResultsOf, Quad.get] using nilResultFor_failed_iff _ _

/-! ## Match-end result rules -/

theorem matchResult_win_zero_of_scores (g : Game)
    (h0 : g.scores.get .zero ≥ g.config.winningScore)
    (h1 : g.scores.get .one < g.config.winningScore) :
    g.matchResult = .win .zero := by
  unfold Game.matchResult
  have hnot1 : ¬ (g.scores.get .one ≥ g.config.winningScore) := by omega
  simp [h0, hnot1]

theorem matchResult_win_one_of_scores (g : Game)
    (h0 : g.scores.get .zero < g.config.winningScore)
    (h1 : g.scores.get .one ≥ g.config.winningScore) :
    g.matchResult = .win .one := by
  unfold Game.matchResult
  have hnot0 : ¬ (g.scores.get .zero ≥ g.config.winningScore) := by omega
  simp [h1, hnot0]

theorem matchResult_tie_of_scores (g : Game)
    (h0 : g.scores.get .zero ≥ g.config.winningScore)
    (h1 : g.scores.get .one ≥ g.config.winningScore)
    (heq : g.scores.get .zero = g.scores.get .one) :
    g.matchResult = .tie := by
  unfold Game.matchResult
  simp [h0, h1, heq]

theorem matchResult_win_zero_both_of_higher (g : Game)
    (h0 : g.scores.get .zero ≥ g.config.winningScore)
    (h1 : g.scores.get .one ≥ g.config.winningScore)
    (hgt : g.scores.get .zero > g.scores.get .one) :
    g.matchResult = .win .zero := by
  unfold Game.matchResult
  have hnot : ¬ (g.scores.get .one > g.scores.get .zero) := by omega
  simp [h0, h1, hgt, hnot]

theorem isMatchOver_of_win (g : Game) (team : Team)
    (h : g.matchResult = .win team) : g.isMatchOver = true := by
  unfold Game.isMatchOver
  rw [h]
  rfl

theorem isMatchOver_of_tie (g : Game) (h : g.matchResult = .tie) :
    g.isMatchOver = true := by
  unfold Game.isMatchOver
  rw [h]
  rfl


/-! ## Rejection immutability -/

theorem applyState_error_unchanged {g : Game} {action : Action} {err : IllegalMove}
    (h : Game.apply g action = .error err) :
    Game.applyState g action = g := by
  unfold Game.applyState
  rw [h]

theorem applyAsState_error_unchanged {g : Game} {seat : Seat} {action : Action}
    {err : IllegalMove} (h : Game.applyAs g seat action = .error err) :
    Game.applyAsState g seat action = g := by
  unfold Game.applyAsState
  rw [h]

theorem apply_matchOver_rejects {g : Game} {action : Action}
    (h : g.isMatchOver = true) :
    Game.apply g action = .error .matchOver ∧ Game.applyState g action = g := by
  have happly : Game.apply g action = .error .matchOver := by
    unfold Game.apply
    simp [h]
  exact ⟨happly, applyState_error_unchanged happly⟩

theorem apply_handComplete_rejects {g : Game} {action : Action}
    (hover : g.isMatchOver = false) (hphase : g.phase = .handComplete) :
    Game.apply g action = .error .handComplete ∧ Game.applyState g action = g := by
  have happly : Game.apply g action = .error .handComplete := by
    unfold Game.apply
    simp [hover, hphase]
  exact ⟨happly, applyState_error_unchanged happly⟩

theorem applyAs_notYourTurn_rejects {g : Game} {seat current : Seat} {action : Action}
    (hover : g.isMatchOver = false) (hcomplete : g.phase ≠ .handComplete)
    (hcur : g.currentPlayer = some current) (hne : seat ≠ current) :
    Game.applyAs g seat action = .error (.notYourTurn current seat) ∧
      Game.applyAsState g seat action = g := by
  have happly : Game.applyAs g seat action = .error (.notYourTurn current seat) := by
    unfold Game.applyAs
    simp [hover, hcomplete, hcur, hne]
  exact ⟨happly, applyAsState_error_unchanged happly⟩

theorem apply_invalid_bid_rejects {g : Game} {actor : Seat} {bid : Nat}
    (hover : g.isMatchOver = false) (hphase : g.phase = .bidding)
    (hcur : g.currentPlayer = some actor) (hbid : bid > 13) :
    Game.apply g (.bid bid) = .error (.invalidBid bid) ∧
      Game.applyState g (.bid bid) = g := by
  have happly : Game.apply g (.bid bid) = .error (.invalidBid bid) := by
    unfold Game.apply
    simp [hover, hphase, hcur, Game.applyForCurrent, Game.applyBid, hbid]
  exact ⟨happly, applyState_error_unchanged happly⟩

theorem apply_nil_disabled_rejects {g : Game} {actor : Seat}
    (hover : g.isMatchOver = false) (hphase : g.phase = .bidding)
    (hcur : g.currentPlayer = some actor)
    (hnil : g.config.nilBidsEnabled = false) :
    Game.apply g (.bid 0) = .error .nilBidsDisabled ∧
      Game.applyState g (.bid 0) = g := by
  have happly : Game.apply g (.bid 0) = .error .nilBidsDisabled := by
    unfold Game.apply
    simp [hover, hphase, hcur, Game.applyForCurrent, Game.applyBid, hnil]
  exact ⟨happly, applyState_error_unchanged happly⟩

theorem startNextHand_matchOver_rejects {g : Game} {seed : UInt64}
    (h : g.isMatchOver = true) :
    Game.startNextHand g seed = .error .matchOver := by
  unfold Game.startNextHand
  simp [h]

theorem startNextHandWithPermutation_matchOver_rejects {g : Game} {perm : List Card}
    (h : g.isMatchOver = true) :
    Game.startNextHandWithPermutation g perm = .error .matchOver := by
  unfold Game.startNextHandWithPermutation
  simp [h]

theorem dealWithPermutation_matchOver_rejects {g : Game} {perm : List Card}
    (h : g.isMatchOver = true) :
    Game.dealWithPermutation g perm = .error .matchOver := by
  unfold Game.dealWithPermutation
  simp [h]

theorem startNextHand_handNotComplete_rejects {g : Game} {seed : UInt64}
    (hover : g.isMatchOver = false) (hphase : g.phase ≠ .handComplete) :
    Game.startNextHand g seed = .error (.handNotComplete g.phase) := by
  unfold Game.startNextHand
  simp [hover, hphase]

theorem startNextHandWithPermutation_handNotComplete_rejects {g : Game}
    {perm : List Card} (hover : g.isMatchOver = false)
    (hphase : g.phase ≠ .handComplete) :
    Game.startNextHandWithPermutation g perm = .error (.handNotComplete g.phase) := by
  unfold Game.startNextHandWithPermutation
  simp [hover, hphase]

theorem dealWithPermutation_error_unchanged {g : Game} {perm : List Card}
    {err : DealError} (hover : g.isMatchOver = false)
    (hv : validatePermutationList perm = .error err) :
    Game.dealWithPermutation g perm = .error err := by
  unfold Game.dealWithPermutation
  simp [hover, hv]

/-! ## Masked view redaction and public projections -/

theorem maskedView_viewerHand_eq (g : Game) (viewer : Seat) :
    (g.maskedView viewer).viewerHand = g.hand viewer := rfl

theorem maskedView_legalMoves_eq (g : Game) (viewer : Seat) :
    (g.maskedView viewer).legalMoves = g.legalMovesFor viewer := rfl

theorem maskedView_handCount_eq (g : Game) (viewer seat : Seat) :
    (g.maskedView viewer).handCount seat = (g.hand seat).length := by
  cases seat <;> rfl

theorem maskedView_handIsVisible_iff (g : Game) (viewer seat : Seat) :
    (g.maskedView viewer).handIsVisible seat = true ↔ viewer = seat := by
  unfold MaskedView.handIsVisible Game.maskedView MaskedView.build
  by_cases h : viewer = seat <;> simp [h]

theorem legalMovesFor_update_hands (g : Game) (seat : Seat)
    (hands' : Quad (List Card)) (h : hands'.get seat = g.hand seat) :
    ({ g with hands := hands' } : Game).legalMovesFor seat = g.legalMovesFor seat := by
  have hhand : ({ g with hands := hands' } : Game).hand seat = g.hand seat := h
  have hplay : ({ g with hands := hands' } : Game).playAllowed seat =
      g.playAllowed seat := by
    funext c
    unfold Game.playAllowed
    rw [hhand]
  have hisMatch : ({ g with hands := hands' } : Game).isMatchOver = g.isMatchOver := rfl
  have hcurrent : ({ g with hands := hands' } : Game).currentPlayer = g.currentPlayer := rfl
  unfold Game.legalMovesFor
  rw [hisMatch, hcurrent, hhand, hplay]

theorem maskedView_eq_of_hidden_hands (g : Game) (viewer : Seat)
    (hands' : Quad (List Card))
    (hviewer : hands'.get viewer = g.hand viewer)
    (hcounts : ∀ seat : Seat, (hands'.get seat).length = (g.hand seat).length) :
    ({ g with hands := hands' } : Game).maskedView viewer = g.maskedView viewer := by
  have hlegal := legalMovesFor_update_hands g viewer hands' hviewer
  have hc0 := hcounts .zero
  have hc1 := hcounts .one
  have hc2 := hcounts .two
  have hc3 := hcounts .three
  unfold Game.maskedView MaskedView.build
  simp only [hlegal, hviewer, hc0, hc1, hc2, hc3, Game.hand]
  -- all remaining fields are projections unchanged by the hands update
  rfl

theorem maskedView_ignores_seed (g : Game) (seed : UInt64) (viewer : Seat) :
    ({ g with seed := seed, config := { g.config with seed := seed } } : Game).maskedView viewer =
      g.maskedView viewer := by
  unfold Game.maskedView MaskedView.build
  simp only [Game.legalMovesFor, Game.playAllowed, Game.isMatchOver, Game.matchResult,
    Game.teamBids, Game.teamTricks, Game.hand]
  rfl

/-! ## Golden vectors and hashes -/

theorem splitmix64_seed0_first :
    (SplitMix64.nextU64 (SplitMix64.new 0)).1 = (0xE220A8397B1DCDAF : UInt64) := by
  decide

theorem splitmix64_seed42_first :
    (SplitMix64.nextU64 (SplitMix64.new 42)).1 = (0xBDD732262FEB6E95 : UInt64) := by
  decide

theorem fnv64_step_a :
    Fnv1a64.step fnvOffsetBasis64 97 = (0xaf63dc4c8601ec8c : UInt64) := by
  decide

theorem shuffled_seed42_prefix :
    ((shuffledPermutation 42).take 8).map Card.index =
      [6, 28, 12, 39, 40, 0, 26, 25] := by
  decide

theorem shuffled_seed42_suffix :
    ((shuffledPermutation 42).drop 44).map Card.index =
      [23, 11, 2, 34, 37, 8, 10, 9] := by
  decide

def gameSeed42AfterBid3 : Game :=
  match Game.apply (Game.newGame (Config.new 42)) (.bid 3) with
  | .ok (g, _) => g
  | .error _ => Game.newGame (Config.new 42)

/-- Trusted finite golden check (documented `native_decide` boundary). -/
theorem state_hash_seed42_initial :
    gameStateHash (Game.newGame (Config.new 42)) = (0xd4172493e84d0c69 : UInt64) := by
  native_decide

/-- Trusted finite golden check (documented `native_decide` boundary). -/
theorem state_hash_seed42_after_bid3 :
    gameStateHash gameSeed42AfterBid3 = (0x0231a3a5b8ec9669 : UInt64) := by
  native_decide

theorem seed42_initial_phase :
    (Game.newGame (Config.new 42)).phase = .bidding ∧
      (Game.newGame (Config.new 42)).currentPlayer = some .one := by
  decide

end LdltSpades
