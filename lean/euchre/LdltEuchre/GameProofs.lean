import LdltEuchre.Game
import LdltEuchre.RuleProofs

/-!
# Game transition proofs for `ldlt-euchre`

Trick-winner maximality/membership, follow-suit soundness and completeness,
scoring formulas, exact rejection immutability, event field invariants, and
card-count conservation for the card-moving transitions.
-/

namespace LdltEuchre
open LdltEuchre.Game

-- ---------------------------------------------------------------------------
-- Trick winner determination
-- ---------------------------------------------------------------------------

def playKey (led trump : Suit) (play : TrickPlay) : TrickKey :=
  trickStrength play.card led trump

theorem bestFold_mem (led trump : Suit) (best : TrickPlay)
    (rest : List TrickPlay) :
    bestFold led trump best rest ∈ best :: rest := by
  induction rest generalizing best with
  | nil => simp [bestFold]
  | cons play rest ih =>
      unfold bestFold
      by_cases h : strengthBeats (trickStrength play.card led trump)
          (trickStrength best.card led trump) = true
      · simp only [h, ite_true]
        have hmem := ih play
        simp only [List.mem_cons] at hmem ⊢
        rcases hmem with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      · have hf : strengthBeats (trickStrength play.card led trump)
            (trickStrength best.card led trump) = false := by
          cases hb : strengthBeats (trickStrength play.card led trump)
              (trickStrength best.card led trump) <;> simp_all
        simp only [hf, ite_false]
        have hmem := ih best
        simp only [List.mem_cons] at hmem ⊢
        rcases hmem with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)

theorem beats_false_imp_ge {a b : TrickKey} (h : a.beats b = false) :
    a = b ∨ b.beats a = true := by
  rcases TrickKey.beats_total a b with h1 | h2 | h3
  · rw [h] at h1
    cases h1
  · exact Or.inl h2
  · exact Or.inr h3

theorem bestFold_dominates (led trump : Suit) (best : TrickPlay)
    (rest : List TrickPlay) :
    ∀ play ∈ best :: rest,
      (playKey led trump play).beats
        (playKey led trump (bestFold led trump best rest)) = false := by
  induction rest generalizing best with
  | nil =>
      intro play hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hnil
      · rw [heq]
        simp [bestFold]
        exact TrickKey.beats_irrefl _
      · cases hnil
  | cons x xs ih =>
      unfold bestFold
      by_cases hbx : strengthBeats (trickStrength x.card led trump)
          (trickStrength best.card led trump) = true
      · simp only [hbx, if_true]
        have hbx' : (playKey led trump x).beats (playKey led trump best) = true := by
          show strengthBeats (trickStrength x.card led trump)
            (trickStrength best.card led trump) = true
          exact hbx
        have hdom := ih x
        intro play hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with hbest | hx | hrest
        · rw [hbest]
          have hxNot : (playKey led trump x).beats
              (playKey led trump (bestFold led trump x xs)) = false :=
            hdom x (by simp)
          by_cases hbw : (playKey led trump best).beats
              (playKey led trump (bestFold led trump x xs)) = true
          · exfalso
            have htrans := TrickKey.beats_trans hbx' hbw
            rw [hxNot] at htrans
            cases htrans
          · cases hB : (playKey led trump best).beats
              (playKey led trump (bestFold led trump x xs))
            · rfl
            · simp [hB] at hbw
        · rw [hx]
          exact hdom x (by simp)
        · exact hdom play (by simp [hrest])
      · have hnotSB : strengthBeats (trickStrength x.card led trump)
            (trickStrength best.card led trump) = false := by
          cases hb : strengthBeats (trickStrength x.card led trump)
              (trickStrength best.card led trump) <;> simp_all
        simp only [hnotSB, Bool.false_eq_true, if_false]
        have hnot : (playKey led trump x).beats (playKey led trump best) = false := by
          show strengthBeats (trickStrength x.card led trump)
            (trickStrength best.card led trump) = false
          exact hnotSB
        have hdom := ih best
        intro play hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with hbest | hx | hrest
        · rw [hbest]
          exact hdom best (by simp)
        · rw [hx]
          rcases beats_false_imp_ge hnot with heqKeys | hbestx
          · rw [heqKeys]
            exact hdom best (by simp)
          · have hdomBest := hdom best (by simp)
            by_cases hxb : (playKey led trump x).beats
                (playKey led trump (bestFold led trump best xs)) = true
            · exfalso
              have htrans := TrickKey.beats_trans hbestx hxb
              rw [hdomBest] at htrans
              cases htrans
            · cases hB : (playKey led trump x).beats
                (playKey led trump (bestFold led trump best xs))
              · rfl
              · simp [hB] at hxb
        · exact hdom play (by simp [hrest])

theorem resolveTrickPlays_mem (trump : Suit) {plays : List TrickPlay}
    {winner : TrickPlay} (h : resolveTrickPlays trump plays = some winner) :
    winner ∈ plays := by
  cases plays with
  | nil => simp [resolveTrickPlays] at h
  | cons first rest =>
      simp only [resolveTrickPlays, Option.some.injEq] at h
      subst h
      exact bestFold_mem _ _ _ _

theorem resolveTrickPlays_dominates (trump : Suit) (first : TrickPlay)
    (rest : List TrickPlay) {winner : TrickPlay}
    (h : resolveTrickPlays trump (first :: rest) = some winner) :
    ∀ play ∈ first :: rest,
      (playKey (effectiveSuit first.card (some trump)) trump play).beats
        (playKey (effectiveSuit first.card (some trump)) trump winner) = false := by
  simp only [resolveTrickPlays, Option.some.injEq] at h
  subst h
  exact bestFold_dominates (effectiveSuit first.card (some trump)) trump first rest

-- ---------------------------------------------------------------------------
-- Follow-suit legality
-- ---------------------------------------------------------------------------

theorem list_any_eq_true_iff {α : Type} {p : α → Bool} {xs : List α} :
    xs.any p = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.any_cons, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨y, hy, hp⟩)
        · exact ⟨x, Or.inl rfl, h⟩
        · exact ⟨y, Or.inr hy, hp⟩
      · rintro ⟨y, hy, hp⟩
        rcases hy with rfl | hy
        · exact Or.inl hp
        · exact Or.inr ⟨y, hy, hp⟩

theorem mem_filter_bool {α : Type} {p : α → Bool} {xs : List α} {x : α} :
    x ∈ xs.filter p ↔ x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      by_cases h : p y = true
      · have hfilt : (y :: ys).filter p = y :: ys.filter p := by
          simp [List.filter, h]
        rw [hfilt]
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hys, hp⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr hys, hp⟩
        · rintro ⟨hy, hp⟩
          rcases hy with rfl | hy
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hp⟩
      · have hf : p y = false := by cases hp : p y <;> simp_all
        have hfilt : (y :: ys).filter p = ys.filter p := by
          simp [List.filter, hf]
        rw [hfilt]
        constructor
        · intro hx
          rw [ih] at hx
          exact ⟨List.mem_cons_of_mem y hx.1, hx.2⟩
        · rintro ⟨hxy, hp⟩
          have hmem := hxy
          rw [List.mem_cons] at hmem
          rcases hmem with heq | hys
          · cases heq
            rw [hf] at hp
            cases hp
          · exact ih.mpr ⟨hys, hp⟩

def HasFollower (hand : List Card) (trump : Option Suit) (led : Suit) : Prop :=
  ∃ c ∈ hand, effectiveSuit c trump = led

def FollowLegal (hand : List Card) (trump : Option Suit)
    (trick : List TrickPlay) (card : Card) : Prop :=
  card ∈ hand ∧
    match trick with
    | [] => True
    | first :: _ =>
        let led := effectiveSuit first.card trump
        ¬ HasFollower hand trump led ∨ effectiveSuit card trump = led

theorem mem_legalPlayCards_iff (trump : Option Suit) (hand : List Card)
    (trick : List TrickPlay) (card : Card) :
    card ∈ legalPlayCards trump hand trick ↔ FollowLegal hand trump trick card := by
  cases trick with
  | nil =>
      simp [legalPlayCards, FollowLegal]
  | cons first rest =>
      by_cases hf : hand.any (fun c => decide (effectiveSuit c trump = effectiveSuit first.card trump)) = true
      · have hfProp : HasFollower hand trump (effectiveSuit first.card trump) := by
          rcases (list_any_eq_true_iff).mp hf with ⟨c, hc, hdec⟩
          exact ⟨c, hc, of_decide_eq_true hdec⟩
        have hfilter : legalPlayCards trump hand (first :: rest) =
            hand.filter (fun c => decide (effectiveSuit c trump = effectiveSuit first.card trump)) := by
          unfold legalPlayCards
          simp only [hf, ite_true]
        rw [hfilter, mem_filter_bool]
        simp only [FollowLegal, hfProp, not_true_eq_false, false_or]
        constructor
        · rintro ⟨hmem, hdec⟩
          exact ⟨hmem, of_decide_eq_true hdec⟩
        · rintro ⟨hmem, heq⟩
          have hdec : decide (effectiveSuit card trump =
              effectiveSuit first.card trump) = true := by
            rw [decide_eq_true_eq]
            exact heq
          exact ⟨hmem, hdec⟩
      · have hfFalse : hand.any (fun c => decide (effectiveSuit c trump = effectiveSuit first.card trump)) = false := by
          cases h : hand.any (fun c => decide (effectiveSuit c trump = effectiveSuit first.card trump)) <;> simp_all
        have hno : ¬ HasFollower hand trump (effectiveSuit first.card trump) := by
          intro hfol
          rcases hfol with ⟨c, hc, heq⟩
          have hany := (list_any_eq_true_iff
            (p := fun c => decide (effectiveSuit c trump =
              effectiveSuit first.card trump))).mpr
            ⟨c, hc, decide_eq_true heq⟩
          rw [hfFalse] at hany
          cases hany
        have hsame : legalPlayCards trump hand (first :: rest) = hand := by
          unfold legalPlayCards
          simp [hfFalse]
        rw [hsame]
        simp [FollowLegal, hno]

theorem legalPlayCards_subset (trump : Option Suit) (hand : List Card)
    (trick : List TrickPlay) {card : Card}
    (h : card ∈ legalPlayCards trump hand trick) : card ∈ hand :=
  ((mem_legalPlayCards_iff trump hand trick card).mp h).1

theorem legalPlayCards_complete_follower (trump : Option Suit) (hand : List Card)
    (trick : List TrickPlay) {card : Card}
    (hmem : card ∈ hand)
    (hfollow : match trick with
      | [] => True
      | first :: _ => effectiveSuit card trump = effectiveSuit first.card trump) :
    card ∈ legalPlayCards trump hand trick := by
  rw [mem_legalPlayCards_iff]
  refine ⟨hmem, ?_⟩
  cases trick with
  | nil => trivial
  | cons first rest =>
      simp only at hfollow
      exact Or.inr hfollow

theorem legalPlayCards_complete_void (trump : Option Suit) (hand : List Card)
    (trick : List TrickPlay) {card : Card} (hmem : card ∈ hand)
    (hvoid : match trick with
      | [] => True
      | first :: _ => ¬ HasFollower hand trump (effectiveSuit first.card trump)) :
    card ∈ legalPlayCards trump hand trick := by
  rw [mem_legalPlayCards_iff]
  refine ⟨hmem, ?_⟩
  cases trick with
  | nil => trivial
  | cons first rest =>
      exact Or.inl hvoid

theorem legalPlayCards_follow_suit (trump : Option Suit) (hand : List Card)
    {first : TrickPlay} {rest : List TrickPlay} {card : Card}
    (hlegal : card ∈ legalPlayCards trump hand (first :: rest))
    (hhas : HasFollower hand trump (effectiveSuit first.card trump)) :
    effectiveSuit card trump = effectiveSuit first.card trump := by
  have hspec := (mem_legalPlayCards_iff trump hand (first :: rest) card).mp hlegal
  rcases hspec.2 with hno | heq
  · exact absurd hhas hno
  · exact heq

theorem legalPlayCards_sorted_preserves_membership (trump : Option Suit)
    (hand : List Card) (trick : List TrickPlay) {card : Card}
    (hmem : card ∈ legalPlayCards trump hand trick) :
    card ∈ hand ∧ card ∈ legalPlayCards trump hand trick :=
  ⟨legalPlayCards_subset trump hand trick hmem, hmem⟩

theorem checkFollowSuit_ok_iff (hand : List Card) (trick : List TrickPlay)
    (trump : Suit) (card : Card) :
    checkFollowSuit hand trick trump card = .ok () ↔
      (match trick with
        | [] => True
        | first :: _ =>
            let led := effectiveSuit first.card (some trump)
            ¬ HasFollower hand (some trump) led ∨
              effectiveSuit card (some trump) = led) := by
  cases trick with
  | nil => simp [checkFollowSuit]
  | cons first rest =>
      unfold checkFollowSuit
      dsimp only
      by_cases hf : hand.any (fun c => decide (effectiveSuit c (some trump) =
          effectiveSuit first.card (some trump))) = true
      · have hfProp : HasFollower hand (some trump)
            (effectiveSuit first.card (some trump)) := by
          rcases (list_any_eq_true_iff).mp hf with ⟨c, hc, hdec⟩
          exact ⟨c, hc, of_decide_eq_true hdec⟩
        by_cases heq : effectiveSuit card (some trump) = effectiveSuit first.card (some trump)
        · have hnotne : ¬ effectiveSuit card (some trump) ≠ effectiveSuit first.card (some trump) := by
            intro hne; exact hne heq
          simp [hf, heq, hfProp, hnotne]
        · have hne : effectiveSuit card (some trump) ≠ effectiveSuit first.card (some trump) := heq
          simp [hf, heq, hfProp, hne]
      · have hfFalse : hand.any (fun c => decide (effectiveSuit c (some trump) =
            effectiveSuit first.card (some trump))) = false := by
          cases h : hand.any (fun c => decide (effectiveSuit c (some trump) =
            effectiveSuit first.card (some trump))) <;> simp_all
        have hno : ¬ HasFollower hand (some trump)
            (effectiveSuit first.card (some trump)) := by
          intro hfol
          rcases hfol with ⟨c, hc, heq⟩
          have hdec : decide (effectiveSuit c (some trump) =
              effectiveSuit first.card (some trump)) = true := by
            rw [decide_eq_true_eq]
            exact heq
          have hany := (list_any_eq_true_iff
            (p := fun c => decide (effectiveSuit c (some trump) =
              effectiveSuit first.card (some trump)))).mpr ⟨c, hc, hdec⟩
          rw [hfFalse] at hany
          cases hany
        simp [hfFalse, hno]

theorem playCard_ok_iff_contains (g : Game) (actor : Seat) (card : Card)
    {trump : Suit} {maker : Seat}
    (htrump : g.trump = some trump) (hmaker : g.maker = some maker) :
    (∃ out g', playCard g actor card = .ok (out, g')) ↔
      containsCard (g.hand actor) card = true ∧
        ∃ u, checkFollowSuit (g.hand actor) g.currentTrick trump card = .ok u := by
  cases hmem : containsCard (g.hand actor) card with
  | false =>
      simp [playCard, htrump, hmaker, hmem]
  | true =>
      cases hcf : checkFollowSuit (g.hand actor) g.currentTrick trump card with
      | error e =>
          simp [playCard, htrump, hmaker, hmem, hcf]
      | ok u =>
          cases u
          simp only [playCard, htrump, hmaker, hmem, hcf, Bool.not_true,
            Bool.false_eq_true, ite_false]
          constructor
          · intro _
            simp
          · intro _
            split
            · exact ⟨_, _, rfl⟩
            · split
              · exact ⟨_, _, rfl⟩
              · exact ⟨_, _, rfl⟩


theorem playCard_accepts_iff (g : Game) (actor : Seat) (card : Card)
    {trump : Suit} {maker : Seat}
    (htrump : g.trump = some trump) (hmaker : g.maker = some maker) :
    (∃ out g', playCard g actor card = .ok (out, g')) ↔
      card ∈ g.hand actor ∧
        (match g.currentTrick with
          | [] => True
          | first :: _ =>
              let led := effectiveSuit first.card (some trump)
              ¬ HasFollower (g.hand actor) (some trump) led ∨
                effectiveSuit card (some trump) = led) := by
  rw [playCard_ok_iff_contains g actor card htrump hmaker]
  rw [containsCard_eq_true_iff]
  constructor
  · rintro ⟨hmem, u, hu⟩
    cases u
    exact ⟨hmem, (checkFollowSuit_ok_iff _ _ _ _).mp hu⟩
  · rintro ⟨hmem, hcond⟩
    refine ⟨hmem, (), ?_⟩
    exact (checkFollowSuit_ok_iff _ _ _ _).mpr hcond

-- ---------------------------------------------------------------------------
-- Scoring formulas
-- ---------------------------------------------------------------------------

theorem scoreHand_result_scored (g : Game) (maker : Seat) :
    ∃ s : ScoredHand, (scoreHand g maker).2 = .scored s := by
  unfold scoreHand
  by_cases h3 : 3 ≤ g.tricksWon (Game.teamFin maker.team) <;>
    simp [scoreFields, h3]

theorem scoreHand_maker_ge3 (g : Game) (maker : Seat)
    (h3 : 3 ≤ g.tricksWon (Game.teamFin maker.team)) :
    ∃ s : ScoredHand, (scoreHand g maker).2 = .scored s ∧
      s.winnerTeam = maker.team ∧
      s.makerTeam = maker.team ∧
      s.makerTricks = g.tricksWon (Game.teamFin maker.team) ∧
      s.defenderTricks = g.tricksWon (Game.teamFin maker.team.opponent) ∧
      s.points = (if g.tricksWon (Game.teamFin maker.team) = 5 then 2 else 1) ∧
      s.euchred = false ∧
      s.march = decide (g.tricksWon (Game.teamFin maker.team) = 5) ∧
      s.gameOver = ((setScore g maker.team
        (satAdd16 (g.score maker.team)
          (if g.tricksWon (Game.teamFin maker.team) = 5 then 2 else 1))).winningTeam.isSome) := by
  have hfields := scoreFields_ge3 maker.team
    (g.tricksWon (Game.teamFin maker.team))
    (g.tricksWon (Game.teamFin maker.team.opponent)) h3
  refine ⟨{
    winnerTeam := maker.team
    makerTeam := maker.team
    makerTricks := g.tricksWon (Game.teamFin maker.team)
    defenderTricks := g.tricksWon (Game.teamFin maker.team.opponent)
    points := (if g.tricksWon (Game.teamFin maker.team) = 5 then 2 else 1)
    euchred := false
    march := decide (g.tricksWon (Game.teamFin maker.team) = 5)
    gameOver := ((setScore g maker.team
      (satAdd16 (g.score maker.team)
        (if g.tricksWon (Game.teamFin maker.team) = 5 then 2 else 1))).winningTeam.isSome)
  }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold scoreHand
  simp [h3, scoreFields, hfields]

theorem scoreHand_maker_lt3 (g : Game) (maker : Seat)
    (hlt : ¬ 3 ≤ g.tricksWon (Game.teamFin maker.team)) :
    ∃ s : ScoredHand, (scoreHand g maker).2 = .scored s ∧
      s.winnerTeam = maker.team.opponent ∧
      s.makerTeam = maker.team ∧
      s.makerTricks = g.tricksWon (Game.teamFin maker.team) ∧
      s.defenderTricks = g.tricksWon (Game.teamFin maker.team.opponent) ∧
      s.points = 2 ∧
      s.euchred = true ∧
      s.march = false ∧
      s.gameOver = ((setScore g maker.team.opponent
        (satAdd16 (g.score maker.team.opponent) 2)).winningTeam.isSome) := by
  refine ⟨{
    winnerTeam := maker.team.opponent
    makerTeam := maker.team
    makerTricks := g.tricksWon (Game.teamFin maker.team)
    defenderTricks := g.tricksWon (Game.teamFin maker.team.opponent)
    points := 2
    euchred := true
    march := false
    gameOver := ((setScore g maker.team.opponent
      (satAdd16 (g.score maker.team.opponent) 2)).winningTeam.isSome)
  }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold scoreHand
  simp [hlt, scoreFields]

theorem scoreHand_updates_only_winner (g : Game) (maker : Seat)
    {s : ScoredHand} (hs : (scoreHand g maker).2 = .scored s) :
    let g' := (scoreHand g maker).1
    g'.config = g.config ∧
    g'.handNumber = g.handNumber ∧
    g'.hands = g.hands ∧
    g'.tricksWon = g.tricksWon ∧
    g'.handResult = g.handResult ∧
    g'.score s.winnerTeam = satAdd16 (g.score s.winnerTeam) s.points ∧
    g'.score s.winnerTeam.opponent = g.score s.winnerTeam.opponent := by
  unfold scoreHand at hs ⊢
  dsimp only
  cases hsf : scoreFields maker.team
      (g.tricksWon (Game.teamFin maker.team))
      (g.tricksWon (Game.teamFin maker.team.opponent)) with
  | mk winnerTeam rest =>
    rcases rest with ⟨points, euchred, isMarch⟩
    simp only [hsf] at hs ⊢
    cases hs
    cases winnerTeam <;> simp [setScore, Game.score, Game.teamFin, Team.opponent]

-- ---------------------------------------------------------------------------
-- Rejection immutability and event fields
-- ---------------------------------------------------------------------------

def applyOrKeep (g : Game) (a : Action) : Game :=
  match g.apply a with
  | .ok (_, g') => g'
  | .error _ => g

def applyAsOrKeep (g : Game) (seat : Seat) (a : Action) : Game :=
  match g.applyAs seat a with
  | .ok (_, g') => g'
  | .error _ => g

theorem applyOrKeep_of_error (g : Game) (a : Action) (e : IllegalMove)
    (h : g.apply a = .error e) : applyOrKeep g a = g := by
  simp [applyOrKeep, h]

theorem applyAsOrKeep_of_error (g : Game) (seat : Seat) (a : Action)
    (e : IllegalMove) (h : g.applyAs seat a = .error e) :
    applyAsOrKeep g seat a = g := by
  simp [applyAsOrKeep, h]

theorem apply_matchOver_error (g : Game) (a : Action)
    (h : g.isMatchOver = true) : g.apply a = .error .matchOver := by
  simp [Game.apply, h]

theorem apply_handComplete_error (g : Game) (a : Action)
    (hm : g.isMatchOver = false) (hp : g.phase = .handComplete) :
    g.apply a = .error .handComplete := by
  simp [Game.apply, hm, hp]

theorem applyAs_matchOver_error (g : Game) (seat : Seat) (a : Action)
    (h : g.isMatchOver = true) : g.applyAs seat a = .error .matchOver := by
  simp [Game.applyAs, h]

theorem applyAs_handComplete_error (g : Game) (seat : Seat) (a : Action)
    (hm : g.isMatchOver = false) (hp : g.phase = .handComplete) :
    g.applyAs seat a = .error .handComplete := by
  simp [Game.applyAs, hm, hp]

theorem applyAs_notYourTurn_error (g : Game) (seat : Seat) (a : Action)
    (hm : g.isMatchOver = false) (hp : g.phase ≠ .handComplete)
    {current : Seat} (hc : g.currentPlayer = some current) (hne : seat ≠ current) :
    g.applyAs seat a = .error (.notYourTurn current seat) := by
  simp [Game.applyAs, hm, hp, hc, hne]

theorem applyForCurrent_event_fields (g : Game) (actor : Seat) (action : Action)
    {ev : Event} {g' : Game}
    (h : applyForCurrent g actor action = .ok (ev, g')) :
    ev.actor = actor ∧ ev.action = action ∧
      ev.phaseBefore = g.phase ∧ ev.phaseAfter = g'.phase ∧
      ev.matchOver = g'.isMatchOver := by
  unfold applyForCurrent at h
  cases hg : g.phase <;> cases ha : action <;>
    simp only [hg, ha] at h
  all_goals
    first
    | (split at h <;> cases h <;> simp [makeEvent])
    | (cases h <;> simp [makeEvent])

theorem apply_ok_invariants (g : Game) (action : Action) {ev : Event} {g' : Game}
    (h : g.apply action = .ok (ev, g')) :
    g.isMatchOver = false ∧ g.phase ≠ .handComplete ∧
      g.currentPlayer = some ev.actor ∧
      ev.action = action ∧
      ev.phaseBefore = g.phase ∧ ev.phaseAfter = g'.phase ∧
      ev.matchOver = g'.isMatchOver := by
  unfold Game.apply at h
  by_cases hm : g.isMatchOver = true
  · simp [hm] at h
  · have hmf : g.isMatchOver = false := by cases hb : g.isMatchOver <;> simp_all
    by_cases hp : g.phase = .handComplete
    · simp [hmf, hp] at h
    · simp only [hmf, hp, ite_false, Bool.false_eq_true] at h
      cases hc : g.currentPlayer with
      | none => simp [hc] at h
      | some seat =>
          simp only [hc] at h
          have hfields := applyForCurrent_event_fields g seat action h
          refine ⟨hmf, hp, ?_, hfields.2.1, hfields.2.2.1,
            hfields.2.2.2.1, hfields.2.2.2.2⟩
          simpa [hfields.1] using hc

theorem apply_ok_actor (g : Game) (action : Action) {ev : Event} {g' : Game}
    (h : g.apply action = .ok (ev, g')) :
    g.currentPlayer = some ev.actor :=
  (apply_ok_invariants g action h).2.2.1

-- ---------------------------------------------------------------------------
-- Card-count conservation helpers
-- ---------------------------------------------------------------------------

theorem insertSortedList_mem (xs : List Card) (card : Card) :
    card ∈ insertSortedList xs card := by
  induction xs with
  | nil => simp [insertSortedList, insertSortedListAux]
  | cons y ys ih =>
      unfold insertSortedList insertSortedListAux
      split
      · simp
      · simp only [List.mem_cons]
        exact Or.inr ih

theorem insertSortedList_mem_iff (xs : List Card) (card x : Card) :
    x ∈ insertSortedList xs card ↔ x = card ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertSortedList, insertSortedListAux]
  | cons y ys ih =>
      unfold insertSortedList insertSortedListAux
      split
      · simp [List.mem_cons]
      · simp only [List.mem_cons]
        have hAux : insertSortedListAux card ys = insertSortedList ys card := rfl
        rw [hAux, ih]
        constructor
        · intro h
          rcases h with hxy | hcard | hys
          · exact Or.inr (Or.inl hxy)
          · exact Or.inl hcard
          · exact Or.inr (Or.inr hys)
        · intro h
          rcases h with hcard | hxy | hys
          · exact Or.inr (Or.inl hcard)
          · exact Or.inl hxy
          · exact Or.inr (Or.inr hys)

theorem insertSortedList_length (xs : List Card) (card : Card) :
    (insertSortedList xs card).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold insertSortedList insertSortedListAux
      split
      · simp
      · simp only [List.length_cons]
        have hrec : (insertSortedListAux card ys).length = ys.length + 1 := ih
        omega

theorem insertSortedList_nodup (xs : List Card) (card : Card)
    (hnd : xs.Nodup) (hnot : card ∉ xs) :
    (insertSortedList xs card).Nodup := by
  induction xs with
  | nil => simp [insertSortedList, insertSortedListAux]
  | cons y ys ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hy := hnd'.1
      have hys := hnd'.2
      have hcardNotY : card ≠ y := by
        intro h; apply hnot; simp [h]
      have hcardNotYs : card ∉ ys := fun h => hnot (by simp [h])
      unfold insertSortedList insertSortedListAux
      split
      · apply List.nodup_cons.mpr
        refine ⟨?_, List.nodup_cons.mpr ⟨hy, hys⟩⟩
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · exact hcardNotY h
        · exact hcardNotYs h
      · apply List.nodup_cons.mpr
        refine ⟨?_, ?_⟩
        · intro hmem
          have hiff := (insertSortedList_mem_iff ys card y).mp hmem
          rcases hiff with h | h
          · exact hcardNotY h.symm
          · exact hy h
        · exact ih hys hcardNotYs

theorem foldl_insert_length (ys : List Card) (acc : List Card) :
    (ys.foldl (fun a c => insertSortedList a c) acc).length =
      acc.length + ys.length := by
  induction ys generalizing acc with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rw [ih (insertSortedList acc y), insertSortedList_length]
      simp
      omega

theorem sortCards_length (xs : List Card) : (sortCards xs).length = xs.length := by
  unfold sortCards
  rw [foldl_insert_length xs []]
  simp

theorem dealtHand_length (p : Permutation) (seatIndex : Nat) :
    (dealtHand p seatIndex).length = 5 := by
  unfold dealtHand
  rw [sortCards_length]
  simp [handPositions]

theorem dealFromPermutation_hand_length (g : Game) (p : Permutation)
    (i : Fin 4) : ((dealFromPermutation g p).hands i).length = 5 := by
  simp [dealFromPermutation, dealtHand_length]

theorem dealFromPermutation_buried_length (g : Game) (p : Permutation) :
    (dealFromPermutation g p).buried.length = 3 := by
  simp [dealFromPermutation]

theorem dealFromPermutation_empty_history (g : Game) (p : Permutation) :
    (dealFromPermutation g p).currentTrick.length = 0 ∧
      (dealFromPermutation g p).trickHistory.length = 0 := by
  simp [dealFromPermutation]

theorem finRange4_map_five_sum :
    ((List.finRange 4).map (fun _ : Fin 4 => 5)).sum = 20 := by
  decide

theorem dealFromPermutation_total_cards (g : Game) (p : Permutation) :
    ((List.finRange 4).map
        (fun i : Fin 4 => ((dealFromPermutation g p).hands i).length)).sum +
      (dealFromPermutation g p).buried.length +
      (dealFromPermutation g p).currentTrick.length +
      (dealFromPermutation g p).trickHistory.length +
      (match (dealFromPermutation g p).orderedUpBy with
       | none => (match (dealFromPermutation g p).upcard with
                  | some _ => 1 | none => 0)
       | some _ => 0) = 24 := by
  simp [dealFromPermutation, dealtHand_length, finRange4_map_five_sum]

theorem removeFirstCard_length_of_mem (hand : List Card) (card : Card)
    (hmem : card ∈ hand) :
    (removeFirstCard hand card).length + 1 = hand.length := by
  induction hand with
  | nil => cases hmem
  | cons x xs ih =>
      unfold removeFirstCard
      by_cases hx : x = card
      · simp [hx]
      · have hmemxs : card ∈ xs := by
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact absurd h.symm hx
          · exact h
        have hr := ih hmemxs
        simp [hx, hr]

theorem addBuried_length_if (g : Game) (c : Card) (h : g.buried.length < 4) :
    (addBuried g c).buried.length = g.buried.length + 1 := by
  simp [addBuried, h]

theorem pushCurrentTrick_length_if (g : Game) (p : TrickPlay)
    (h : g.currentTrick.length < 4) :
    (pushCurrentTrick g p).currentTrick.length = g.currentTrick.length + 1 := by
  simp [pushCurrentTrick, h]

theorem pushCurrentTrick_cards_if (g : Game) (p : TrickPlay)
    (h : g.currentTrick.length < 4) :
    (pushCurrentTrick g p).currentTrick.map (fun q => q.card) =
      g.currentTrick.map (fun q => q.card) ++ [p.card] := by
  simp [pushCurrentTrick, h]

theorem pushTrickHistory_length_if (g : Game) (r : TrickRecord)
    (h : g.trickHistory.length < 5) :
    (pushTrickHistory g r).trickHistory.length = g.trickHistory.length + 1 := by
  simp [pushTrickHistory, h]

theorem addBuried_hands (g : Game) (c : Card) :
    (addBuried g c).hands = g.hands := by
  unfold addBuried
  split <;> rfl

theorem discard_hand_length (g : Game) (actor : Seat) (card : Card)
    (hactor : actor = g.dealer)
    (hmem : containsCard (g.hand actor) card = true) :
    match discard g actor card with
    | .ok (_, g') => (g'.hand actor).length + 1 = (g.hand actor).length
    | .error _ => True := by
  have hmemProp : card ∈ g.hand actor := (containsCard_eq_true_iff).mp hmem
  have hrem := removeFirstCard_length_of_mem (g.hand actor) card hmemProp
  unfold LdltEuchre.Game.discard
  have hneq : ¬ (actor ≠ g.dealer) := by intro h; exact h hactor
  simp only [hneq, ite_false, hmem, Bool.not_true]
  rw [addBuried_hands]
  simp [Game.hand]
  exact hrem

theorem discard_buried_length (g : Game) (actor : Seat) (card : Card)
    (hactor : actor = g.dealer)
    (hmem : containsCard (g.hand actor) card = true)
    (hburied : g.buried.length < 4) :
    match discard g actor card with
    | .ok (_, g') => g'.buried.length = g.buried.length + 1
    | .error _ => True := by
  unfold LdltEuchre.Game.discard
  have hneq : ¬ (actor ≠ g.dealer) := by intro h; exact h hactor
  simp only [hneq, ite_false, hmem, Bool.not_true]
  simp [addBuried, hburied]

theorem pushBid_hands (g : Game) (r : BidRecord) :
    (pushBid g r).hands = g.hands := by
  unfold pushBid
  split <;> rfl

theorem orderUp_dealer_hand_length (g : Game) (actor : Seat) {up : Card}
    (hup : g.upcard = some up)
    (hcontains : containsCard (g.hand g.dealer) up = false)
    (hlen : (g.hand g.dealer).length < 6) :
    match orderUp g actor with
    | .ok (_, g') => (g'.hand g.dealer).length = (g.hand g.dealer).length + 1
    | .error _ => True := by
  have hc' : containsCard (g.hands g.dealer.toFin) up = false := by
    simpa [Game.hand] using hcontains
  have hl' : (g.hands g.dealer.toFin).length < 6 := by
    simpa [Game.hand] using hlen
  have hge : ¬ (g.hands g.dealer.toFin).length ≥ 6 := by omega
  unfold orderUp
  simp only [hup]
  simp only [Game.hand]
  rw [pushBid_hands]
  simp only [if_pos rfl]
  unfold insertSortedCard
  simp [hc', Bool.false_eq_true, hge, insertSortedList_length]

theorem playCard_preserves_hand_total_with_trick
    (g : Game) (actor : Seat) (card : Card) {trump : Suit} {maker : Seat}
    (htrump : g.trump = some trump) (hmaker : g.maker = some maker)
    (hmem : containsCard (g.hand actor) card = true)
    (hcheck : checkFollowSuit (g.hand actor) g.currentTrick trump card = .ok ())
    (htrick : g.currentTrick.length < 3) :
    match playCard g actor card with
    | .ok (_, g') =>
        (g'.hand actor).length + 1 = (g.hand actor).length ∧
        g'.currentTrick.length = g.currentTrick.length + 1
    | .error _ => True := by
  have hmemProp : card ∈ g.hand actor := (containsCard_eq_true_iff).mp hmem
  have hrem := removeFirstCard_length_of_mem (g.hand actor) card hmemProp
  unfold playCard
  rw [htrump]
  dsimp only
  rw [hmaker]
  dsimp only
  simp only [hmem, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hcheck]
  dsimp only
  have hcond : g.currentTrick.length < 4 := by omega
  simp only [Game.hand, pushCurrentTrick, hcond, if_true, Bool.false_eq_true, ite_false]
  have hlenApp : (g.currentTrick ++ [({ player := actor, card := card } : TrickPlay)]).length =
      g.currentTrick.length + 1 := by simp
  have hlt : (g.currentTrick ++ [({ player := actor, card := card } : TrickPlay)]).length < 4 := by
    rw [hlenApp]; omega
  rw [if_pos hlt]
  simpa [Game.hand] using hrem

-- ---------------------------------------------------------------------------
-- Legal move-list ordering lemmas
-- ---------------------------------------------------------------------------

theorem legalMovesFor_matchOver_eq_nil (g : Game) (seat : Seat)
    (h : g.isMatchOver = true) : g.legalMovesFor seat = [] := by
  simp [legalMovesFor, h]

theorem legalMovesFor_not_active_eq_nil (g : Game) (seat : Seat)
    (hcur : g.currentPlayer ≠ some seat) : g.legalMovesFor seat = [] := by
  unfold legalMovesFor
  by_cases hm : g.isMatchOver = true
  · simp [hm]
  · have hmf : g.isMatchOver = false := by cases hb : g.isMatchOver <;> simp_all
    cases hcp : g.currentPlayer with
    | none => simp [hmf, hcp]
    | some current =>
        have hcs : current ≠ seat := by
          intro hEq
          apply hcur
          rw [hcp, hEq]
        simp [hmf, hcp, hcs]

theorem legalMovesFor_handComplete_eq_nil (g : Game) (seat : Seat)
    (hm : g.isMatchOver = false) (hp : g.phase = .handComplete) :
    g.legalMovesFor seat = [] := by
  unfold legalMovesFor
  cases hcp : g.currentPlayer with
  | none => simp [hm, hcp]
  | some current =>
      by_cases hce : current = seat
      · subst hce
        simp [hm, hcp, hp]
      · have hcs : current ≠ seat := hce
        simp [hm, hcp, hcs]

theorem legalMovesFor_orderUp_eq (g : Game) (seat : Seat)
    (hm : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hp : g.phase = .orderUp) :
    g.legalMovesFor seat = [Action.pass, Action.orderUp] := by
  simp [legalMovesFor, hm, hcur, hp]

theorem legalMovesFor_callTrump_eq (g : Game) (seat : Seat)
    (hm : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hp : g.phase = .callTrump) :
    g.legalMovesFor seat =
      (if g.config.stickTheDealer && decide (seat = g.dealer) then [] else [Action.pass]) ++
        (Suit.all.filterMap (fun s =>
          if g.upcard.map Card.suit = some s then none
          else some (Action.callTrump s))) := by
  simp [legalMovesFor, hm, hcur, hp]

theorem legalMovesFor_dealerDiscard_eq (g : Game) (seat : Seat)
    (hm : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hp : g.phase = .dealerDiscard) :
    g.legalMovesFor seat =
      if seat ≠ g.dealer then []
      else (g.hand seat).map Action.discard := by
  simp [legalMovesFor, hm, hcur, hp]

theorem legalMovesFor_playing_eq (g : Game) (seat : Seat)
    (hm : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hp : g.phase = .playing) :
    g.legalMovesFor seat =
      (legalPlayCards g.trump (g.hand seat) g.currentTrick).map Action.playCard := by
  simp [legalMovesFor, hm, hcur, hp]

end LdltEuchre
