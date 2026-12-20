import Umpire.State
import Umpire.Journal
import Umpire.Types

/-!
# Authority = pure game state + observer-only journal

Mirrors `crates/ldlt-umpire/src/authority.rs`. `apply` delegates game rules
to `State.apply`, appends every emitted event to the journal in order, and
clears the journal on `Reset`. `record` adds adapter-generated diagnostics
without touching state. The journal never feeds into the commitment.
-/

namespace Umpire

/-- Sequence a list of emitted events through `EventJournal.push`. -/
def pushEvents (j : EventJournal) (events : List Event) : EventJournal :=
  events.foldl EventJournal.push j

/-- When the journal has room for all `events`, pushing them appends exactly
the expected entries with consecutive sequence numbers starting at
`j.nextSeq`. -/
theorem pushEvents_under_cap (j : EventJournal) (events : List Event)
    (h : j.entries.length + events.length ≤ JOURNAL_CAP) :
    (pushEvents j events).entries =
        j.entries ++ entriesFrom j.nextSeq events ∧
      (pushEvents j events).nextSeq = j.nextSeq + events.length ∧
      (pushEvents j events).dropped = j.dropped ∧
      (pushEvents j events).Inv := by
  unfold pushEvents
  induction events generalizing j with
  | nil =>
      simp [entriesFrom, EventJournal.Inv]
      exact h
  | cons e rest ih =>
      rw [List.foldl_cons]
      have hlenlt : j.entries.length < JOURNAL_CAP := by
        simp only [List.length_cons] at h
        omega
      have hpush := EventJournal.push_len_below hlenlt e
      have hrec := ih (j.push e) (by
        rw [hpush.1]
        simp only [List.length_append, List.length_singleton]
        simp only [List.length_cons] at h
        omega)
      refine ⟨?_, ?_, ?_, hrec.2.2.2⟩
      · rw [hrec.1, hpush.1]
        simp only [List.append_assoc, List.singleton_append]
        rw [hpush.2.1, entriesFrom]
      · rw [hrec.2.1, hpush.2.1]
        simp only [List.length_cons]
        omega
      · rw [hrec.2.2.1, hpush.2.2]

/-- Every journal produced by pushing events into a valid journal remains
within capacity. -/
theorem pushEvents_inv {j : EventJournal} (h : j.Inv) (events : List Event) :
    (pushEvents j events).Inv := by
  unfold pushEvents
  induction events generalizing j with
  | nil => exact h
  | cons e rest ih =>
      rw [List.foldl_cons]
      exact ih (EventJournal.push_inv h e)

theorem pushEvents_nextSeq (j : EventJournal) (events : List Event) :
    (pushEvents j events).nextSeq = j.nextSeq + events.length := by
  unfold pushEvents
  induction events generalizing j with
  | nil => rfl
  | cons e rest ih =>
      rw [List.foldl_cons, ih, EventJournal.push_nextSeq]
      simp only [List.length_cons]
      omega

/-- Authority state: pure game state plus observer journal. -/
structure Authority where
  state : State
  journal : EventJournal
  deriving DecidableEq, Repr, Inhabited

namespace Authority

def new : Authority :=
  { state := State.new, journal := EventJournal.new }

def hash (a : Authority) : UInt64 := a.state.hash

/-- Apply one intent: journal every emitted event in order and clear the
journal on `Reset`. The returned event batch is exactly `State.apply`'s. -/
def apply (a : Authority) (intent : Intent) : Authority × EventLog :=
  let result := a.state.apply intent
  match intent with
  | .reset =>
      ({ state := result.1, journal := EventJournal.new }, result.2)
  | _ =>
      ({ state := result.1, journal := pushEvents a.journal result.2.events },
        result.2)

/-- Journal an adapter-generated event without mutating game state. -/
def record (a : Authority) (event : Event) : Authority :=
  { a with journal := a.journal.push event }

/-- Rebuild authority from restored parts. -/
def fromParts (state : State) (journal : EventJournal) : Authority :=
  { state := state, journal := journal }

/-- Host convenience: return to idle and clear the journal. -/
def reset (a : Authority) : Authority := (a.apply .reset).1

/-- Journal invariant: at most 32 retained entries. -/
def Inv (a : Authority) : Prop := a.journal.Inv

theorem new_inv : Authority.new.Inv := EventJournal.new_inv

@[simp] theorem apply_state (a : Authority) (intent : Intent) :
    (a.apply intent).1.state = (a.state.apply intent).1 := by
  unfold Authority.apply
  cases intent <;> rfl

@[simp] theorem apply_log (a : Authority) (intent : Intent) :
    (a.apply intent).2 = (a.state.apply intent).2 := by
  unfold Authority.apply
  cases intent <;> rfl

/-- `Authority.apply` journals every emitted event in order for every
non-reset intent, and clears the journal on reset. -/
theorem apply_journal_non_reset {a : Authority} {intent : Intent}
    (h : intent ≠ .reset) :
    (a.apply intent).1.journal =
      pushEvents a.journal (a.state.apply intent).2.events := by
  unfold Authority.apply
  cases intent with
  | newMatch seed rounds => rfl
  | playMove mv => rfl
  | reset => exact absurd rfl h

@[simp] theorem apply_reset_journal (a : Authority) :
    (a.apply .reset).1.journal = EventJournal.new := rfl

@[simp] theorem apply_reset_events (a : Authority) :
    (a.apply .reset).2.events = [] := rfl

theorem apply_inv {a : Authority} (h : a.Inv) (intent : Intent) :
    (a.apply intent).1.Inv := by
  unfold Inv at h ⊢
  cases intent with
  | reset => simp [Authority.apply, EventJournal.new_inv]
  | newMatch seed rounds =>
      simp only [Authority.apply]
      exact pushEvents_inv h _
  | playMove mv =>
      simp only [Authority.apply]
      exact pushEvents_inv h _

theorem record_state (a : Authority) (event : Event) :
    (a.record event).state = a.state := rfl

theorem record_hash (a : Authority) (event : Event) :
    (a.record event).hash = a.hash := rfl

theorem record_inv {a : Authority} (h : a.Inv) (event : Event) :
    (a.record event).Inv := EventJournal.push_inv h event

/-- Reading or changing the journal never changes the match commitment: the
hash is exactly the state's commitment field. -/
theorem hash_depends_only_on_state (a : Authority) :
    a.hash = a.state.commitment := rfl

/-- Resetting clears both state and journal. -/
theorem reset_state (a : Authority) :
    a.reset.state = State.idleWithSeed a.state.seed := by
  simp [Authority.reset, Authority.apply, State.apply, State.idleWithSeed]

theorem reset_journal (a : Authority) :
    a.reset.journal = EventJournal.new := by
  simp [Authority.reset, Authority.apply, Authority.apply]

theorem reset_from_new :
    (Authority.new.apply .reset).1 = Authority.new := by
  simp [Authority.apply, State.apply, Authority.new, EventJournal.new, State.idleWithSeed,
    State.new]

end Authority

end Umpire
