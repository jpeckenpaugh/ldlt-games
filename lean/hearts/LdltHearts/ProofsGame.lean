import LdltHearts.Basic
import LdltHearts.State
import LdltHearts.Hash
import LdltHearts.View
import LdltHearts.ProofsBasic
import LdltHearts.ProofsRules

/-!
# Play-transition, trick, and zone-conservation proofs for `ldlt-hearts`
-/

namespace LdltHearts

open Game

@[simp] theorem finishTrickBase_hands (g1 : Game) :
    (Game.finishTrickBase g1).hands = g1.hands := rfl

@[simp] theorem finishTrickBase_heartsBroken (g1 : Game) :
    (Game.finishTrickBase g1).heartsBroken = g1.heartsBroken := rfl

@[simp] theorem finishTrickBase_currentTrick (g1 : Game) :
    (Game.finishTrickBase g1).currentTrick = Trick.empty := rfl

@[simp] theorem finishTrickBase_leader (g1 : Game) :
    (Game.finishTrickBase g1).leader =
      some (Game.trickWinner g1.currentTrick.plays) := rfl

theorem finishTrickBase_history (g1 : Game) :
    (Game.finishTrickBase g1).trickHistory =
      if g1.trickHistory.length < 13 then
        g1.trickHistory ++ [Game.trickRecordFor g1]
      else g1.trickHistory := rfl

theorem scoreHand_hands (g : Game) : (Game.scoreHand g).1.hands = g.hands := by
  unfold Game.scoreHand
  rfl

theorem scoreHand_heartsBroken (g : Game) :
    (Game.scoreHand g).1.heartsBroken = g.heartsBroken := by
  unfold Game.scoreHand
  rfl

theorem scoreHand_currentTrick (g : Game) :
    (Game.scoreHand g).1.currentTrick = g.currentTrick := by
  unfold Game.scoreHand
  rfl

theorem scoreHand_trickHistory (g : Game) :
    (Game.scoreHand g).1.trickHistory = g.trickHistory := by
  unfold Game.scoreHand
  rfl

theorem scoreHand_pointsTaken (g : Game) :
    (Game.scoreHand g).1.pointsTaken = g.pointsTaken := by
  unfold Game.scoreHand
  rfl

theorem finishTrick_heartsBroken (g1 : Game) :
    (Game.finishTrick g1).1.heartsBroken = g1.heartsBroken := by
  unfold Game.finishTrick
  dsimp only
  repeat (first | rfl | split)

theorem finishTrick_hands (g1 : Game) :
    (Game.finishTrick g1).1.hands = g1.hands := by
  unfold Game.finishTrick
  dsimp only
  repeat (first | rfl | split)

theorem finishTrick_currentTrick (g1 : Game) :
    (Game.finishTrick g1).1.currentTrick = Trick.empty := by
  unfold Game.finishTrick
  dsimp only
  repeat (first | rfl | split)

theorem finishTrick_leader (g1 : Game) :
    (Game.finishTrick g1).1.leader = some (Game.trickWinner g1.currentTrick.plays) := by
  unfold Game.finishTrick
  dsimp only
  repeat (first | rfl | split)

theorem finishTrick_history_append (g1 : Game)
    (hlen : g1.trickHistory.length < 13) :
    (Game.finishTrick g1).1.trickHistory =
      g1.trickHistory ++ [Game.trickRecordFor g1] := by
  unfold Game.finishTrick
  dsimp only
  rw [finishTrickBase_history, if_pos hlen]
  split
  · unfold Game.scoreHand
    rfl
  · rfl

theorem scoreHand_shooter_none_deltas (g : Game)
    (hshooter : Game.findShooter g.pointsTaken = none) :
    (Game.scoreHand g).2.shooter = none ∧
    ∀ s, (Game.scoreHand g).2.scoreDeltas s = g.pointsTaken s := by
  unfold Game.scoreHand
  dsimp only
  rw [hshooter]
  simp

theorem scoreHand_shooter_some_deltas (g : Game) (sh : Seat)
    (hshooter : Game.findShooter g.pointsTaken = some sh) :
    (Game.scoreHand g).2.shooter = some sh ∧
    (g.config.moonRule = .addToOpponents →
      ((Game.scoreHand g).2.scoreDeltas sh = 0 ∧
       ∀ s, s ≠ sh → (Game.scoreHand g).2.scoreDeltas s = 26)) ∧
    (g.config.moonRule = .addToShooter →
      ((Game.scoreHand g).2.scoreDeltas sh = 26 ∧
       ∀ s, s ≠ sh → (Game.scoreHand g).2.scoreDeltas s = 0)) := by
  unfold Game.scoreHand
  dsimp only
  rw [hshooter]
  constructor
  · rfl
  · constructor
    · intro hm
      rw [hm]
      simp
    · intro hm
      rw [hm]
      simp

theorem findShooter_some_points (points : Scores) (s : Seat)
    (h : Game.findShooter points = some s) : points s = 26 := by
  unfold Game.findShooter at h
  split at h
  · rename_i h0
    cases h
    exact Nat.eq_of_beq_eq_true h0
  · split at h
    · rename_i h1
      cases h
      exact Nat.eq_of_beq_eq_true h1
    · split at h
      · rename_i h2
        cases h
        exact Nat.eq_of_beq_eq_true h2
      · split at h
        · rename_i h3
          cases h
          exact Nat.eq_of_beq_eq_true h3
        · simp at h

theorem lowestScoreSeat_spec (scores : Scores) :
    (∀ t, scores (lowestScoreSeat scores) ≤ scores t) ∧
    (∀ t, t ≠ lowestScoreSeat scores →
      scores (lowestScoreSeat scores) < scores t ∨
      (scores (lowestScoreSeat scores) = scores t ∧
        (lowestScoreSeat scores).index < t.index)) := by
  unfold lowestScoreSeat lowestScoreSeatStep
  dsimp only
  split
  all_goals try dsimp only
  all_goals split
  all_goals try dsimp only
  all_goals split
  all_goals try dsimp only
  all_goals
    (constructor
     · intro t
       cases t <;> omega
     · intro t ht
       cases t <;> first | (simp_all [Seat.index]; done) | (simp [Seat.index] at *; omega))

theorem winner_spec (g : Game) (w : Seat) (h : g.winner = some w) :
    g.isMatchOver = true ∧ w = lowestScoreSeat g.scores ∧
    (∀ t, g.scores w ≤ g.scores t) := by
  unfold Game.winner at h
  split at h
  · rename_i hmo
    cases h
    refine ⟨hmo, rfl, (lowestScoreSeat_spec g.scores).1⟩
  · simp at h

theorem findShooter_none (points : Scores) (h : Game.findShooter points = none) :
    ∀ s, points s ≠ 26 := by
  intro s hs
  unfold Game.findShooter at h
  cases s with
  | zero => simp [hs] at h
  | one =>
      have h0 : points .zero ≠ 26 := by intro h0; simp [h0] at h
      simp [hs, h0] at h
  | two =>
      have h0 : points .zero ≠ 26 := by intro h0; simp [h0] at h
      have h1 : points .one ≠ 26 := by
        intro h1
        have : (points .zero == 26) = false := by
          cases hb : (points .zero == 26) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hb) h0
        simp [this, h1] at h
      simp [hs, h0, h1] at h
  | three =>
      have h0 : points .zero ≠ 26 := by intro h0; simp [h0] at h
      have h1 : points .one ≠ 26 := by
        intro h1
        have : (points .zero == 26) = false := by
          cases hb : (points .zero == 26) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hb) h0
        simp [this, h1] at h
      have h2 : points .two ≠ 26 := by
        intro h2
        have hz : (points .zero == 26) = false := by
          cases hb : (points .zero == 26) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hb) h0
        have ho : (points .one == 26) = false := by
          cases hb : (points .one == 26) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hb) h1
        simp [hz, ho, h2] at h
      simp [hs, h0, h1, h2, beq_iff_eq] at h


@[simp] theorem playCardPre_hands (g : Game) (actor : Seat) (card : Card) :
    (Game.playCardPre g actor card).hands =
      setSeat g.hands actor ((g.hands actor).remove card) := rfl

@[simp] theorem playCardPre_currentTrick (g : Game) (actor : Seat) (card : Card) :
    (Game.playCardPre g actor card).currentTrick =
      g.currentTrick.push { player := actor, card := card } := rfl

@[simp] theorem playCardPre_heartsBroken (g : Game) (actor : Seat) (card : Card) :
    (Game.playCardPre g actor card).heartsBroken =
      (g.heartsBroken || (cardSuit card == .hearts)) := rfl

@[simp] theorem playCardPre_trickHistory (g : Game) (actor : Seat) (card : Card) :
    (Game.playCardPre g actor card).trickHistory = g.trickHistory := rfl

@[simp] theorem playCardPre_scores (g : Game) (actor : Seat) (card : Card) :
    (Game.playCardPre g actor card).scores = g.scores := rfl

@[simp] theorem playCardPre_pointsTaken (g : Game) (actor : Seat) (card : Card) :
    (Game.playCardPre g actor card).pointsTaken = g.pointsTaken := rfl

@[simp] theorem playCardPre_tricksWon (g : Game) (actor : Seat) (card : Card) :
    (Game.playCardPre g actor card).tricksWon = g.tricksWon := rfl

theorem playCard_ok_requires (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome) (h : Game.playCard g actor card = .ok (g', out)) :
    card ∈ (g.hand actor).cards ∧ g.validatePlay actor card = none := by
  unfold Game.playCard at h
  split at h
  · simp at h
  · rename_i hnotcontains
    have hcontains : (g.hand actor).contains card = true := by
      cases hb : (g.hand actor).contains card with
      | true => rfl
      | false => simp [hb] at hnotcontains
    have hmem : card ∈ (g.hand actor).cards := List.contains_iff_mem.mp hcontains
    split at h
    · simp at h
    · rename_i hval
      exact ⟨hmem, hval⟩

theorem playCard_ok_hands (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome) (h : Game.playCard g actor card = .ok (g', out)) :
    g'.hands = setSeat g.hands actor ((g.hand actor).remove card) := by
  unfold Game.playCard at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · have hp : ({ (Game.playCardPre g actor card) with
            currentPlayer := some actor.next } : Game) = g' :=
          congrArg Prod.fst (Except.ok.inj h)
        rw [← hp]
        rfl
      · have hp : Game.finishTrick (Game.playCardPre g actor card) = (g', out) :=
          Except.ok.inj h
        have hg' : (Game.finishTrick (Game.playCardPre g actor card)).1 = g' :=
          congrArg Prod.fst hp
        rw [← hg']
        rw [finishTrick_hands]
        rfl

theorem playCard_ok_heartsBroken (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome) (h : Game.playCard g actor card = .ok (g', out)) :
    g'.heartsBroken = (g.heartsBroken || (cardSuit card == .hearts)) := by
  unfold Game.playCard at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · have hp : ({ (Game.playCardPre g actor card) with
            currentPlayer := some actor.next } : Game) = g' :=
          congrArg Prod.fst (Except.ok.inj h)
        rw [← hp]
        rfl
      · have hp : Game.finishTrick (Game.playCardPre g actor card) = (g', out) :=
          Except.ok.inj h
        have hg' : (Game.finishTrick (Game.playCardPre g actor card)).1 = g' :=
          congrArg Prod.fst hp
        rw [← hg']
        rw [finishTrick_heartsBroken]
        rfl

theorem playCard_breaks_hearts (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome) (h : Game.playCard g actor card = .ok (g', out))
    (hheart : cardSuit card = .hearts) :
    g'.heartsBroken = true := by
  rw [playCard_ok_heartsBroken g actor card g' out h]
  simp [hheart]

theorem playCard_heartsBroken_monotone (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome) (h : Game.playCard g actor card = .ok (g', out))
    (hbroken : g.heartsBroken = true) :
    g'.heartsBroken = true := by
  rw [playCard_ok_heartsBroken g actor card g' out h]
  simp [hbroken]

theorem playCard_nonheart_preserves (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome) (h : Game.playCard g actor card = .ok (g', out))
    (hheart : cardSuit card ≠ .hearts) :
    g'.heartsBroken = g.heartsBroken := by
  rw [playCard_ok_heartsBroken g actor card g' out h]
  have hb : (cardSuit card == .hearts) = false := by
    cases hbeq : (cardSuit card == .hearts) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hbeq) hheart
  simp [hb]

def playZonesCards (g : Game) : List Card :=
  Seat.all.flatMap (fun s => (g.hands s).cards) ++
    g.currentTrick.plays.map (fun p => p.card) ++
    g.trickHistory.flatMap (fun r => r.plays.map (fun p => p.card))

theorem allHandCards_setSeat_count (hands : Hands) (s0 : Seat) (h : Hand) (a : Card) :
    List.count a (Seat.all.flatMap fun s => ((setSeat hands s0 h) s).cards) =
      List.count a (Seat.all.flatMap fun s => (hands s).cards) -
        List.count a (hands s0).cards + List.count a h.cards := by
  cases s0 <;> simp [Seat.all, setSeat, List.count_flatMap, Function.comp_apply] <;> omega

theorem Trick.push_plays (t : Trick) (p : TrickPlay) (hlen : t.plays.length < 4) :
    (t.push p).plays = t.plays ++ [p] := by
  unfold Trick.push
  simp [hlen]

theorem playCardPre_zones_count (g : Game) (actor : Seat) (card : Card) (a : Card)
    (hmem : card ∈ (g.hand actor).cards)
    (htrick : g.currentTrick.plays.length < 4) :
    List.count a (playZonesCards (Game.playCardPre g actor card)) =
      List.count a (playZonesCards g) := by
  simp only [Game.hand] at hmem ⊢
  have hmem' : card ∈ (g.hands actor).cards := hmem
  have hhand : List.count a
      (Seat.all.flatMap fun s =>
        ((setSeat g.hands actor ((g.hands actor).remove card)) s).cards) =
      List.count a (Seat.all.flatMap fun s => (g.hands s).cards) -
        (if card = a then 1 else 0) := by
    rw [allHandCards_setSeat_count]
    have hrem := Hand.count_remove (g.hands actor) card a
    have hle : List.count a (g.hands actor).cards ≤
        List.count a (Seat.all.flatMap fun s => (g.hands s).cards) := by
      cases actor <;> simp [Seat.all, List.count_flatMap, Function.comp_apply] <;> omega
    have hkge : (if card = a then 1 else 0) ≤ List.count a (g.hands actor).cards := by
      by_cases hca : card = a
      · subst hca
        have hpos : 0 < List.count card (g.hands actor).cards :=
          List.count_pos_iff.mpr hmem'
        rw [if_pos rfl]
        omega
      · rw [if_neg hca]
        omega
    omega
  have hpush := Trick.push_plays g.currentTrick { player := actor, card := card } htrick
  have htrickcount : List.count a
      ((g.currentTrick.push { player := actor, card := card }).plays.map (fun p => p.card)) =
      List.count a (g.currentTrick.plays.map (fun p => p.card)) +
        (if card = a then 1 else 0) := by
    unfold Trick.push
    simp only [htrick, ite_true]
    rw [List.map_append, List.count_append]
    simp [List.count_cons]
  unfold playZonesCards
  simp only [playCardPre_hands, playCardPre_currentTrick, playCardPre_trickHistory]
  simp only [List.count_append]
  rw [hhand, htrickcount]
  have hk : (if card = a then 1 else 0) ≤
      List.count a (Seat.all.flatMap fun s => (g.hands s).cards) := by
    by_cases hca : card = a
    · subst hca
      have hmemflat : card ∈ Seat.all.flatMap fun s => (g.hands s).cards := by
        apply List.mem_flatMap.mpr
        refine ⟨actor, ?_, hmem⟩
        cases actor <;> simp [Seat.all]
      have hpos : 0 < List.count card
          (Seat.all.flatMap fun s => (g.hands s).cards) :=
        List.count_pos_iff.mpr hmemflat
      rw [if_pos rfl]
      omega
    · have hbeq : (card == a) = false := by
        cases hb : (card == a) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hb) hca
      rw [if_neg hca]
      omega
  omega

theorem finishTrick_zones_count (g1 : Game) (a : Card)
    (hlen : g1.trickHistory.length < 13)
    (htrick : g1.currentTrick.plays.length = 4) :
    List.count a (playZonesCards (Game.finishTrick g1).1) =
      List.count a (playZonesCards g1) := by
  have hhist := finishTrick_history_append g1 hlen
  have hhands := finishTrick_hands g1
  have hcur := finishTrick_currentTrick g1
  unfold playZonesCards
  rw [hhands, hcur, hhist]
  simp only [List.count_append]
  simp only [Trick.empty, List.map_nil, List.count_nil, Nat.add_zero]
  have hrec : (Game.trickRecordFor g1).plays = g1.currentTrick.plays := rfl
  have hflat : List.flatMap (fun r : TrickRecord => r.plays.map (fun p => p.card))
      (g1.trickHistory ++ [Game.trickRecordFor g1]) =
      List.flatMap (fun r : TrickRecord => r.plays.map (fun p => p.card)) g1.trickHistory ++
        g1.currentTrick.plays.map (fun p => p.card) := by
    simp [List.flatMap_append, hrec, List.flatMap]
  rw [hflat, List.count_append]
  omega

theorem playCard_preserves_zoneCount (g : Game) (actor : Seat) (card : Card)
    (g' : Game) (out : Outcome) (h : Game.playCard g actor card = .ok (g', out))
    (hhist : g.trickHistory.length < 13)
    (htrick : g.currentTrick.plays.length < 4) (a : Card) :
    List.count a (playZonesCards g') = List.count a (playZonesCards g) := by
  have hreq := playCard_ok_requires g actor card g' out h
  have hmem := hreq.1
  have hpre := playCardPre_zones_count g actor card a hmem htrick
  unfold Game.playCard at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · have hp : ({ (Game.playCardPre g actor card) with
            currentPlayer := some actor.next } : Game) = g' :=
          congrArg Prod.fst (Except.ok.inj h)
        rw [← hp]
        exact hpre
      · rename_i hnotlt
        have hp : Game.finishTrick (Game.playCardPre g actor card) = (g', out) :=
          Except.ok.inj h
        have hg' : (Game.finishTrick (Game.playCardPre g actor card)).1 = g' :=
          congrArg Prod.fst hp
        rw [← hg']
        have hgtrick : (Game.playCardPre g actor card).currentTrick.plays.length = 4 := by
          have hp_len : (Game.playCardPre g actor card).currentTrick.plays.length =
              g.currentTrick.plays.length + 1 := by
            rw [playCardPre_currentTrick, Trick.push_plays _ _ htrick]
            simp
          omega
        have hghist : (Game.playCardPre g actor card).trickHistory.length < 13 := by
          rw [playCardPre_trickHistory]; exact hhist
        have hfin := finishTrick_zones_count (Game.playCardPre g actor card) a hghist hgtrick
        rw [hfin]
        exact hpre

end LdltHearts
