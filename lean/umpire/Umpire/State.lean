import Umpire.Types
import Umpire.Ai
import Umpire.Wire

/-!
# Authority state and transactional `apply`

Mirrors `crates/ldlt-umpire/src/state.rs`: stored fields, exact rejection
order, score updates, round/match phase transitions, and the FNV-1a
commitment fold over canonical committed events.

`rounds`, `round`, `wins`, `losses`, `draws`, and `moves_this_round` are
natural numbers in the model. The invariant below bounds them to the Rust
`u8` ranges used by RPS-0 (`rounds` in `1..=9`, each counter at most `9`).
-/

namespace Umpire

def DEFAULT_ROUNDS : Nat := 5
def MAX_ROUNDS : Nat := 9

/-- Authority state. Field names mirror Rust's `State`. -/
structure State where
  phase : Phase
  round : Nat
  rounds : Nat
  seed : UInt64
  wins : Nat
  losses : Nat
  draws : Nat
  commitment : UInt64
  moves_this_round : Nat
  deriving DecidableEq, Repr, Inhabited

namespace State

/-- Fresh idle state with default rounds and seed 0. -/
def idleWithSeed (seed : UInt64) : State :=
  { phase := .idle
    round := 0
    rounds := DEFAULT_ROUNDS
    seed := seed
    wins := 0
    losses := 0
    draws := 0
    commitment := FNV_OFFSET_BASIS
    moves_this_round := 0 }

def new : State := idleWithSeed 0

def snapshot (s : State) : State := s

def restore (_s : State) (snapshot : State) : State := snapshot

def hash (s : State) : UInt64 := s.commitment

/-- Fresh playing state for a validated `NewMatch`. -/
def startState (seed : UInt64) (rounds : Nat) : State :=
  { phase := .playing
    round := 1
    rounds := rounds
    seed := seed
    wins := 0
    losses := 0
    draws := 0
    commitment := FNV_OFFSET_BASIS
    moves_this_round := 0 }

/-- Outcome of `player` against `ai`, matching `outcome_for`. -/
def outcomeFor (player ai : Move) : Outcome :=
  if player.beats ai then .win
  else if ai.beats player then .loss
  else .draw

/-- Fold the canonical commitment for every committed event in order.
Uncommitted events (`rejected`, `match_over`) leave the hash unchanged. -/
def commitAll (s : State) : List Event → State
  | [] => s
  | e :: rest =>
      ({ s with commitment := foldEvent s.commitment e }).commitAll rest

@[simp] theorem commitAll_nil (s : State) : s.commitAll [] = s := rfl
@[simp] theorem commitAll_cons (s : State) (e : Event) (rest : List Event) :
    s.commitAll (e :: rest) =
      ({ s with commitment := foldEvent s.commitment e }).commitAll rest := rfl

@[simp] theorem commitAll_phase (s : State) (events : List Event) :
    (s.commitAll events).phase = s.phase := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

@[simp] theorem commitAll_round (s : State) (events : List Event) :
    (s.commitAll events).round = s.round := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

@[simp] theorem commitAll_rounds (s : State) (events : List Event) :
    (s.commitAll events).rounds = s.rounds := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

@[simp] theorem commitAll_seed (s : State) (events : List Event) :
    (s.commitAll events).seed = s.seed := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

@[simp] theorem commitAll_wins (s : State) (events : List Event) :
    (s.commitAll events).wins = s.wins := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

@[simp] theorem commitAll_losses (s : State) (events : List Event) :
    (s.commitAll events).losses = s.losses := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

@[simp] theorem commitAll_draws (s : State) (events : List Event) :
    (s.commitAll events).draws = s.draws := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

@[simp] theorem commitAll_moves (s : State) (events : List Event) :
    (s.commitAll events).moves_this_round = s.moves_this_round := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => simp [commitAll, ih]

/-- Apply one intent, returning the resulting state and semantic event log.
Rejections leave the state untouched and emit only `rejected`. -/
def apply (s : State) (intent : Intent) : State × EventLog :=
  match intent with
  | .newMatch seed rounds =>
      if rounds = 0 ∨ rounds > MAX_ROUNDS then
        (s, { events := [.rejected .badRounds] })
      else
        let events := [Event.matchStarted seed rounds]
        ((startState seed rounds).commitAll events, { events := events })
  | .playMove mv =>
      match s.phase with
      | .idle =>
          (s, { events := [.rejected .noMatch] })
      | .matchOver =>
          (s, { events := [.rejected .matchOver] })
      | .playing =>
          if s.moves_this_round ≠ 0 then
            (s, { events := [.rejected .outOfTurn] })
          else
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
            let roundEvents :=
              [Event.moveAccepted round mv,
               Event.aiMoved round ai,
               Event.roundResolved round outcome wins losses draws]
            let s2 := s1.commitAll roundEvents
            if round >= s.rounds then
              let overEvent := Event.matchOver wins losses draws s2.commitment
              let s3 := ({ s2 with phase := .matchOver }).commitAll [overEvent]
              (s3, { events := roundEvents ++ [overEvent] })
            else
              let sNext : State :=
                { s2 with round := round + 1
                          moves_this_round := 0 }
              (sNext, { events := roundEvents })
  | .reset =>
      (idleWithSeed s.seed, { events := [] })

/-- Reachability invariant for phases, configured rounds, score totals, and
the one-move latch. -/
def Inv (s : State) : Prop :=
  match s.phase with
  | .idle =>
      s.round = 0 ∧ s.rounds = DEFAULT_ROUNDS ∧
      s.wins = 0 ∧ s.losses = 0 ∧ s.draws = 0 ∧
      s.moves_this_round = 0 ∧ s.commitment = FNV_OFFSET_BASIS
  | .playing =>
      1 ≤ s.rounds ∧ s.rounds ≤ MAX_ROUNDS ∧
      1 ≤ s.round ∧ s.round ≤ s.rounds ∧
      s.wins + s.losses + s.draws = s.round - 1 ∧
      s.moves_this_round = 0
  | .matchOver =>
      1 ≤ s.rounds ∧ s.rounds ≤ MAX_ROUNDS ∧
      s.round = s.rounds ∧
      s.wins + s.losses + s.draws = s.rounds ∧
      s.moves_this_round = 1

/-- States reachable from the fresh authority state by `apply`. -/
inductive Reachable : State → Prop where
  | fresh : Reachable State.new
  | step {s : State} {intent : Intent} :
      Reachable s → Reachable (s.apply intent).1

end State

end Umpire
