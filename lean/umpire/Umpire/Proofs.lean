import Umpire.State
import Umpire.Journal
import Umpire.Authority

/-!
# Kernel-checked invariants and transition lemmas for the UMPIRE authority

All proofs in this file are ordinary kernel-checked Lean proofs (no
`native_decide`, no axioms). They cover the state-machine rules:
phase/round progression, score totals, rejection preservation, exact
transition logs, journal ordering/capacity, and reset behavior.
-/

namespace Umpire

namespace State

theorem new_inv : State.new.Inv := by
  simp [Inv, new, idleWithSeed, DEFAULT_ROUNDS]

@[simp] theorem startState_phase (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).phase = .playing := rfl
@[simp] theorem startState_round (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).round = 1 := rfl
@[simp] theorem startState_rounds (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).rounds = rounds := rfl
@[simp] theorem startState_seed (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).seed = seed := rfl
@[simp] theorem startState_wins (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).wins = 0 := rfl
@[simp] theorem startState_losses (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).losses = 0 := rfl
@[simp] theorem startState_draws (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).draws = 0 := rfl
@[simp] theorem startState_commitment (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).commitment = FNV_OFFSET_BASIS := rfl
@[simp] theorem startState_moves (seed : UInt64) (rounds : Nat) :
    (startState seed rounds).moves_this_round = 0 := rfl

@[simp] theorem idleWithSeed_phase (seed : UInt64) :
    (idleWithSeed seed).phase = .idle := rfl
@[simp] theorem idleWithSeed_round (seed : UInt64) :
    (idleWithSeed seed).round = 0 := rfl
@[simp] theorem idleWithSeed_rounds (seed : UInt64) :
    (idleWithSeed seed).rounds = DEFAULT_ROUNDS := rfl
@[simp] theorem idleWithSeed_seed (seed : UInt64) :
    (idleWithSeed seed).seed = seed := rfl
@[simp] theorem idleWithSeed_wins (seed : UInt64) :
    (idleWithSeed seed).wins = 0 := rfl
@[simp] theorem idleWithSeed_losses (seed : UInt64) :
    (idleWithSeed seed).losses = 0 := rfl
@[simp] theorem idleWithSeed_draws (seed : UInt64) :
    (idleWithSeed seed).draws = 0 := rfl
@[simp] theorem idleWithSeed_commitment (seed : UInt64) :
    (idleWithSeed seed).commitment = FNV_OFFSET_BASIS := rfl
@[simp] theorem idleWithSeed_moves (seed : UInt64) :
    (idleWithSeed seed).moves_this_round = 0 := rfl

/-- Updating exactly one of win/loss/draw increments the score total. -/
theorem score_sum_update (w l d : Nat) (o : Outcome) :
    (if o = .win then w + 1 else w) +
      (if o = .loss then l + 1 else l) +
      (if o = .draw then d + 1 else d) = w + l + d + 1 := by
  cases o <;> simp <;> omega

/-- Outcome table agrees with `Move.beats`. -/
theorem outcomeFor_eq_win_iff (p a : Move) :
    outcomeFor p a = .win ↔ p.beats a = true := by
  unfold outcomeFor
  cases p <;> cases a <;> decide

theorem apply_newMatch_bad (s : State) (seed : UInt64) {rounds : Nat}
    (hbad : rounds = 0 ∨ rounds > MAX_ROUNDS) :
    (s.apply (.newMatch seed rounds)).1 = s ∧
      (s.apply (.newMatch seed rounds)).2 = { events := [Event.rejected .badRounds] } := by
  simp [apply, hbad]

theorem apply_newMatch_ok (s : State) (seed : UInt64) {rounds : Nat}
    (hlo : 1 ≤ rounds) (hhi : rounds ≤ MAX_ROUNDS) :
    (s.apply (.newMatch seed rounds)).1 =
        (startState seed rounds).commitAll [Event.matchStarted seed rounds] ∧
      (s.apply (.newMatch seed rounds)).2 =
        { events := [Event.matchStarted seed rounds] } := by
  have hnot : ¬ (rounds = 0 ∨ rounds > MAX_ROUNDS) := by omega
  simp [apply, hnot]

theorem apply_reset (s : State) :
    (s.apply .reset).1 = idleWithSeed s.seed ∧
      (s.apply .reset).2 = { events := [] } := by
  simp [apply]

theorem apply_playMove_idle {s : State} (hphase : s.phase = .idle) (mv : Move) :
    (s.apply (.playMove mv)).1 = s ∧
      (s.apply (.playMove mv)).2 = { events := [Event.rejected .noMatch] } := by
  simp [apply, hphase]

theorem apply_playMove_matchOver {s : State} (hphase : s.phase = .matchOver)
    (mv : Move) :
    (s.apply (.playMove mv)).1 = s ∧
      (s.apply (.playMove mv)).2 = { events := [Event.rejected .matchOver] } := by
  simp [apply, hphase]

theorem apply_playMove_outOfTurn {s : State} (hphase : s.phase = .playing)
    (hmoves : s.moves_this_round ≠ 0) (mv : Move) :
    (s.apply (.playMove mv)).1 = s ∧
      (s.apply (.playMove mv)).2 = { events := [Event.rejected .outOfTurn] } := by
  have hcond : ¬ s.moves_this_round = 0 := hmoves
  simp [apply, hphase, hcond]

/-- Exact transition for a legal move that is not the final round. -/
theorem apply_playMove_continue {s : State} (hphase : s.phase = .playing)
    (hmoves : s.moves_this_round = 0) (hcont : s.round < s.rounds)
    (mv : Move) :
    let round := s.round
    let ai := aiMove s.seed round
    let outcome := outcomeFor mv ai
    let wins := if outcome = .win then s.wins + 1 else s.wins
    let losses := if outcome = .loss then s.losses + 1 else s.losses
    let draws := if outcome = .draw then s.draws + 1 else s.draws
    let s1 : State :=
      { s with wins := wins
               losses := losses
               draws := draws
               moves_this_round := 1 }
    let events :=
      [Event.moveAccepted round mv,
       Event.aiMoved round ai,
       Event.roundResolved round outcome wins losses draws]
    let s2 := s1.commitAll events
    (s.apply (.playMove mv)).1 =
        { s2 with round := round + 1
                  moves_this_round := 0 } ∧
      (s.apply (.playMove mv)).2 = { events := events } := by
  have hcond : ¬ s.moves_this_round ≠ 0 := by omega
  have hterm : ¬ s.round ≥ s.rounds := by omega
  simp [apply, hphase, hcond, hterm]

/-- Exact transition for a legal move that resolves the final round. -/
theorem apply_playMove_terminal {s : State} (hphase : s.phase = .playing)
    (hmoves : s.moves_this_round = 0) (hterm : s.round ≥ s.rounds)
    (mv : Move) :
    let round := s.round
    let ai := aiMove s.seed round
    let outcome := outcomeFor mv ai
    let wins := if outcome = .win then s.wins + 1 else s.wins
    let losses := if outcome = .loss then s.losses + 1 else s.losses
    let draws := if outcome = .draw then s.draws + 1 else s.draws
    let s1 : State :=
      { s with wins := wins
               losses := losses
               draws := draws
               moves_this_round := 1 }
    let events :=
      [Event.moveAccepted round mv,
       Event.aiMoved round ai,
       Event.roundResolved round outcome wins losses draws]
    let s2 := s1.commitAll events
    let over := Event.matchOver wins losses draws s2.commitment
    (s.apply (.playMove mv)).1 =
        ({ s2 with phase := .matchOver }).commitAll [over] ∧
      (s.apply (.playMove mv)).2 = { events := events ++ [over] } := by
  have hcond : ¬ s.moves_this_round ≠ 0 := by omega
  simp [apply, hphase, hcond, hterm]

/-- Every accepted nonterminal move preserves the invariant, regardless of
the emitted event stream (the invariant does not constrain commitment). -/
theorem inv_continue {s : State} (hphase : s.phase = .playing)
    (hrounds1 : 1 ≤ s.rounds) (hrounds9 : s.rounds ≤ MAX_ROUNDS)
    (_hround1 : 1 ≤ s.round) (_hroundle : s.round ≤ s.rounds)
    (hcont : s.round < s.rounds)
    (hsum : s.wins + s.losses + s.draws = s.round - 1)
    (outcome : Outcome) (events : List Event) :
    let wins := if outcome = .win then s.wins + 1 else s.wins
    let losses := if outcome = .loss then s.losses + 1 else s.losses
    let draws := if outcome = .draw then s.draws + 1 else s.draws
    let s1 : State :=
      { s with wins := wins
               losses := losses
               draws := draws
               moves_this_round := 1 }
    let s2 := s1.commitAll events
    let sNext : State :=
      { s2 with round := s.round + 1
                moves_this_round := 0 }
    sNext.Inv := by
  have hs := score_sum_update s.wins s.losses s.draws outcome
  simp only [Inv, hphase, commitAll_phase, commitAll_rounds, commitAll_wins,
    commitAll_losses, commitAll_draws]
  refine ⟨hrounds1, hrounds9, by omega, by omega, ?_, ?_⟩
  · rw [hs]; omega
  · trivial

/-- Every accepted terminal move preserves the invariant, regardless of the
emitted event stream and `match_over` event payload. -/
theorem inv_terminal {s : State} (hphase : s.phase = .playing)
    (hrounds1 : 1 ≤ s.rounds) (hrounds9 : s.rounds ≤ MAX_ROUNDS)
    (_hround1 : 1 ≤ s.round) (hroundle : s.round ≤ s.rounds)
    (hterm : s.round ≥ s.rounds)
    (hsum : s.wins + s.losses + s.draws = s.round - 1)
    (outcome : Outcome) (events : List Event) (over : Event) :
    let wins := if outcome = .win then s.wins + 1 else s.wins
    let losses := if outcome = .loss then s.losses + 1 else s.losses
    let draws := if outcome = .draw then s.draws + 1 else s.draws
    let s1 : State :=
      { s with wins := wins
               losses := losses
               draws := draws
               moves_this_round := 1 }
    let s2 := s1.commitAll events
    let s3 := ({ s2 with phase := .matchOver }).commitAll [over]
    s3.Inv := by
  have hs := score_sum_update s.wins s.losses s.draws outcome
  have hReq : s.round = s.rounds := by omega
  simp only [Inv, hphase, commitAll_phase, commitAll_round, commitAll_rounds,
    commitAll_wins, commitAll_losses, commitAll_draws]
  refine ⟨hrounds1, hrounds9, hReq, ?_, ?_⟩
  · rw [hs]; omega
  · simp

/-- Every `State.apply` preserves the reachability invariant. -/
theorem apply_preserves_inv {s : State} (h : s.Inv) (intent : Intent) :
    (s.apply intent).1.Inv := by
  cases intent with
  | newMatch seed rounds =>
      by_cases hbad : rounds = 0 ∨ rounds > MAX_ROUNDS
      · rw [(apply_newMatch_bad s seed hbad).1]
        exact h
      · have hlo : 1 ≤ rounds := by omega
        have hhi : rounds ≤ MAX_ROUNDS := by omega
        rw [(apply_newMatch_ok s seed hlo hhi).1]
        simp only [Inv, commitAll_phase, commitAll_round, commitAll_rounds,
          commitAll_wins, commitAll_losses, commitAll_draws, commitAll_moves]
        simp [startState, hlo, hhi]
  | reset =>
      rw [(apply_reset s).1]
      simp [Inv, idleWithSeed, DEFAULT_ROUNDS]
  | playMove mv =>
      cases hphase : s.phase with
      | idle =>
          rw [(apply_playMove_idle hphase mv).1]
          exact h
      | matchOver =>
          rw [(apply_playMove_matchOver hphase mv).1]
          exact h
      | playing =>
          by_cases hmoves : s.moves_this_round = 0
          · have hparts := h
            simp only [Inv, hphase] at hparts
            obtain ⟨hrounds1, hrounds9, hround1, hroundle, hsum, _⟩ := hparts
            by_cases hterm : s.round ≥ s.rounds
            · rw [(apply_playMove_terminal hphase hmoves hterm mv).1]
              exact inv_terminal (s := s) hphase hrounds1 hrounds9 hround1 hroundle
                hterm hsum (outcomeFor mv (aiMove s.seed s.round)) _ _
            · have hcont : s.round < s.rounds := by omega
              rw [(apply_playMove_continue hphase hmoves hcont mv).1]
              exact inv_continue (s := s) hphase hrounds1 hrounds9 hround1 hroundle
                hcont hsum (outcomeFor mv (aiMove s.seed s.round)) _
          · have hne : s.moves_this_round ≠ 0 := hmoves
            rw [(apply_playMove_outOfTurn hphase hne mv).1]
            exact h

/-- All states reachable from `State.new` satisfy `Inv`. -/
theorem reachable_inv {s : State} (h : s.Reachable) : s.Inv := by
  induction h with
  | fresh => exact new_inv
  | step _ ih => exact apply_preserves_inv ih _

/-- `apply` never emits `invalid_move`; that rejection is produced at the
wire parser boundary. -/
theorem apply_not_invalidMove (s : State) (intent : Intent) :
    Event.rejected .invalidMove ∉ (s.apply intent).2.events := by
  cases intent with
  | newMatch seed rounds =>
      by_cases hbad : rounds = 0 ∨ rounds > MAX_ROUNDS
      · rw [(apply_newMatch_bad s seed hbad).2]; simp
      · have hlo : 1 ≤ rounds := by omega
        have hhi : rounds ≤ MAX_ROUNDS := by omega
        rw [(apply_newMatch_ok s seed hlo hhi).2]; simp
  | playMove mv =>
      cases hphase : s.phase with
      | idle =>
          rw [(apply_playMove_idle hphase mv).2]; simp
      | matchOver =>
          rw [(apply_playMove_matchOver hphase mv).2]; simp
      | playing =>
          by_cases hmoves : s.moves_this_round = 0
          · by_cases hterm : s.round ≥ s.rounds
            · rw [(apply_playMove_terminal hphase hmoves hterm mv).2]; simp
            · have hcont : s.round < s.rounds := by omega
              rw [(apply_playMove_continue hphase hmoves hcont mv).2]; simp
          · have hne : s.moves_this_round ≠ 0 := hmoves
            rw [(apply_playMove_outOfTurn hphase hne mv).2]; simp
  | reset =>
      rw [(apply_reset s).2]; simp

/-- Every `apply` event batch fits within the declared capacity of 16 (in
fact at most four events are emitted). -/
theorem apply_events_length_le_four (s : State) (intent : Intent) :
    (s.apply intent).2.events.length ≤ 4 := by
  cases intent with
  | newMatch seed rounds =>
      by_cases hbad : rounds = 0 ∨ rounds > MAX_ROUNDS
      · rw [(apply_newMatch_bad s seed hbad).2]; simp
      · have hlo : 1 ≤ rounds := by omega
        have hhi : rounds ≤ MAX_ROUNDS := by omega
        rw [(apply_newMatch_ok s seed hlo hhi).2]; simp
  | playMove mv =>
      cases hphase : s.phase with
      | idle =>
          rw [(apply_playMove_idle hphase mv).2]; simp
      | matchOver =>
          rw [(apply_playMove_matchOver hphase mv).2]; simp
      | playing =>
          by_cases hmoves : s.moves_this_round = 0
          · by_cases hterm : s.round ≥ s.rounds
            · rw [(apply_playMove_terminal hphase hmoves hterm mv).2]
              simp
            · have hcont : s.round < s.rounds := by omega
              rw [(apply_playMove_continue hphase hmoves hcont mv).2]; simp
          · have hne : s.moves_this_round ≠ 0 := hmoves
            rw [(apply_playMove_outOfTurn hphase hne mv).2]; simp
  | reset =>
      rw [(apply_reset s).2]; simp

theorem apply_events_length_le_maxEvents (s : State) (intent : Intent) :
    (s.apply intent).2.events.length ≤ MAX_EVENTS := by
  have := apply_events_length_le_four s intent
  unfold MAX_EVENTS
  omega

/-- A legal nonterminal move emits exactly three events. -/
theorem apply_continue_events_length {s : State} (hphase : s.phase = .playing)
    (hmoves : s.moves_this_round = 0) (hcont : s.round < s.rounds) (mv : Move) :
    (s.apply (.playMove mv)).2.events.length = 3 := by
  rw [(apply_playMove_continue hphase hmoves hcont mv).2]
  rfl

/-- A legal terminal move emits exactly four events: three round events and
`match_over`. -/
theorem apply_terminal_events_length {s : State} (hphase : s.phase = .playing)
    (hmoves : s.moves_this_round = 0) (hterm : s.round ≥ s.rounds) (mv : Move) :
    (s.apply (.playMove mv)).2.events.length = 4 := by
  rw [(apply_playMove_terminal hphase hmoves hterm mv).2]
  rfl

/-- Reset returns to the canonical idle state while preserving the seed. -/
theorem apply_reset_fields (s : State) :
    (s.apply .reset).1 = idleWithSeed s.seed ∧
    (s.apply .reset).1.phase = .idle ∧
    (s.apply .reset).1.round = 0 ∧
    (s.apply .reset).1.rounds = DEFAULT_ROUNDS ∧
    (s.apply .reset).1.seed = s.seed ∧
    (s.apply .reset).1.wins = 0 ∧
    (s.apply .reset).1.losses = 0 ∧
    (s.apply .reset).1.draws = 0 ∧
    (s.apply .reset).1.moves_this_round = 0 ∧
    (s.apply .reset).1.commitment = FNV_OFFSET_BASIS ∧
    (s.apply .reset).2.events = [] := by
  simp [apply_reset, idleWithSeed, DEFAULT_ROUNDS]

theorem apply_reset_idempotent (s : State) :
    ((s.apply .reset).1.apply .reset).1 = (s.apply .reset).1 := by
  rw [(apply_reset s).1, (apply_reset (idleWithSeed s.seed)).1]
  rfl

theorem apply_reset_hash (s : State) :
    (s.apply .reset).1.hash = FNV_OFFSET_BASIS := by
  rw [(apply_reset s).1]
  rfl

/-- A configured match (`1..=9` rounds) followed by reset restores the
default five-round configuration and preserves the configured seed. -/
theorem newMatch_reset_rounds (s : State) (seed : UInt64) {rounds : Nat}
    (hlo : 1 ≤ rounds) (hhi : rounds ≤ MAX_ROUNDS) :
    (s.apply (.newMatch seed rounds)).1.rounds = rounds ∧
      (((s.apply (.newMatch seed rounds)).1.apply .reset).1).rounds = DEFAULT_ROUNDS ∧
      (((s.apply (.newMatch seed rounds)).1.apply .reset).1).seed = seed ∧
      (((s.apply (.newMatch seed rounds)).1.apply .reset).1).phase = .idle := by
  rw [(apply_newMatch_ok s seed hlo hhi).1]
  simp [apply_reset, idleWithSeed, DEFAULT_ROUNDS]

/-- Any valid `NewMatch` reinitialises from any phase and clears the score. -/
theorem apply_newMatch_resets_match (s : State) (seed : UInt64) {rounds : Nat}
    (hlo : 1 ≤ rounds) (hhi : rounds ≤ MAX_ROUNDS) :
    let s' := (s.apply (.newMatch seed rounds)).1
    s'.phase = .playing ∧ s'.round = 1 ∧ s'.rounds = rounds ∧
      s'.seed = seed ∧ s'.wins = 0 ∧ s'.losses = 0 ∧ s'.draws = 0 ∧
      s'.moves_this_round = 0 := by
  rw [(apply_newMatch_ok s seed hlo hhi).1]
  simp [startState]

/-- A terminal match rejects further moves unchanged. -/
theorem terminal_rejects_move {s : State} (hphase : s.phase = .matchOver)
    (mv : Move) :
    (s.apply (.playMove mv)).1 = s ∧
      (s.apply (.playMove mv)).2.events = [Event.rejected .matchOver] := by
  have := apply_playMove_matchOver hphase mv
  exact ⟨this.1, by simp [this.2]⟩

end State

namespace Authority

/-- Authority well-formedness combines state reachability-shape and journal
capacity. -/
def WellFormed (a : Authority) : Prop := a.state.Inv ∧ a.journal.Inv

theorem new_wellFormed : Authority.new.WellFormed :=
  ⟨State.new_inv, EventJournal.new_inv⟩

theorem apply_wellFormed {a : Authority} (h : a.WellFormed) (intent : Intent) :
    (a.apply intent).1.WellFormed := by
  constructor
  · rw [Authority.apply_state]
    exact State.apply_preserves_inv h.1 intent
  · exact Authority.apply_inv h.2 intent

theorem record_wellFormed {a : Authority} (h : a.WellFormed) (event : Event) :
    (a.record event).WellFormed := by
  constructor
  · exact h.1
  · exact Authority.record_inv h.2 event

/-- If the journal has room for the emitted batch, `Authority.apply`
appends the batch's entries in order with consecutive sequence numbers. -/
theorem apply_journal_exact {a : Authority} {intent : Intent}
    (hne : intent ≠ .reset)
    (hcap : a.journal.entries.length +
      (a.state.apply intent).2.events.length ≤ JOURNAL_CAP) :
    let events := (a.state.apply intent).2.events
    let j := (a.apply intent).1.journal
    j.entries = a.journal.entries ++ entriesFrom a.journal.nextSeq events ∧
      j.nextSeq = a.journal.nextSeq + events.length ∧
      j.dropped = a.journal.dropped := by
  have hJ := Authority.apply_journal_non_reset (a := a) hne
  rw [hJ]
  exact (pushEvents_under_cap a.journal (a.state.apply intent).2.events hcap).1
    |> fun h => by
      -- Project the four-part conjunction manually to keep the goal shape.
      have hall := pushEvents_under_cap a.journal (a.state.apply intent).2.events hcap
      exact ⟨hall.1, hall.2.1, hall.2.2.1⟩

/-- Every rejection emitted by one intent is journaled as the newest entry
with `warn` level, preserving prior retained entries. -/
theorem apply_rejected_records_last {a : Authority} (hj : a.journal.Inv)
    {intent : Intent} {reason : RejectReason}
    (hlog : (a.state.apply intent).2.events = [Event.rejected reason]) :
    ∃ pre : List JournalEntry,
      (a.apply intent).1.journal.entries =
        pre ++ [{ seq := a.journal.nextSeq, event := Event.rejected reason }] := by
  have hne : intent ≠ .reset := by
    intro hreset
    subst hreset
    simp [State.apply] at hlog
  rw [Authority.apply_journal_non_reset (a := a) hne, hlog]
  exact EventJournal.push_last hj (Event.rejected reason)

/-- Rejection events carry `warn` severity in the journal. -/
theorem rejected_level_warn (reason : RejectReason) :
    (Event.rejected reason).level = .warn := rfl

/-- Observable journal wrapper lines never change the state commitment. -/
theorem journal_cleared_on_reset (a : Authority) :
    a.reset.journal = EventJournal.new := Authority.reset_journal a

end Authority

/-- Every state reachable through the full authority (via any intent
sequence from `Authority.new`) is well formed, and its journal is within
capacity. -/
inductive AuthorityReachable : Authority → Prop where
  | fresh : AuthorityReachable Authority.new
  | step {a : Authority} {intent : Intent} :
      AuthorityReachable a → AuthorityReachable (a.apply intent).1
  | record {a : Authority} {event : Event} :
      AuthorityReachable a → AuthorityReachable (a.record event)

theorem authorityReachable_wellFormed {a : Authority}
    (h : AuthorityReachable a) : a.WellFormed := by
  induction h with
  | fresh => exact Authority.new_wellFormed
  | step _ ih => exact Authority.apply_wellFormed ih _
  | record _ ih => exact Authority.record_wellFormed ih _

theorem authorityReachable_state_inv {a : Authority}
    (h : AuthorityReachable a) : a.state.Inv :=
  (authorityReachable_wellFormed h).1

theorem authorityReachable_journal_inv {a : Authority}
    (h : AuthorityReachable a) : a.journal.Inv :=
  (authorityReachable_wellFormed h).2

end Umpire
