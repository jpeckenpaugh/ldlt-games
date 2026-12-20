import Umpire.Types
import Umpire.Wire

/-!
# Observer-only bounded event journal

Mirrors `crates/ldlt-umpire/src/journal.rs`. The observable state is the
oldest-to-newest list of retained entries (at most 32), the monotonic
`next_seq` counter, and the `dropped` overwrite counter. Pushing emits an
entry with sequence number `next_seq`; when the ring is full the oldest entry
is overwritten and `dropped` increments. The journal is never folded into a
match commitment.
-/

namespace Umpire

def JOURNAL_CAP : Nat := 32

/-- Journal entry list in oldest-to-newest order, with reconstructed
sequence numbers `next_seq - len + i`. -/
def entriesFrom (start : Nat) : List Event → List JournalEntry
  | [] => []
  | e :: rest =>
      { seq := start, event := e } :: entriesFrom (start + 1) rest

/-- Bounded observer journal. -/
structure EventJournal where
  entries : List JournalEntry
  nextSeq : Nat
  dropped : Nat
  deriving DecidableEq, Repr, Inhabited

namespace EventJournal

def new : EventJournal :=
  { entries := [], nextSeq := 0, dropped := 0 }

def len (j : EventJournal) : Nat := j.entries.length

def isEmpty (j : EventJournal) : Bool := j.entries.isEmpty

/-- Retained entries, oldest first. -/
def iter (j : EventJournal) : List JournalEntry := j.entries

/-- Entry by retained position (`0` is oldest). -/
def get? (j : EventJournal) (index : Nat) : Option JournalEntry :=
  j.entries[index]?

/-- Append an event, assigning the current `nextSeq`. When the ring is full,
overwrite the oldest retained entry and increment `dropped`. -/
def push (j : EventJournal) (event : Event) : EventJournal :=
  let entry : JournalEntry := { seq := j.nextSeq, event := event }
  if j.entries.length < JOURNAL_CAP then
    { entries := j.entries ++ [entry]
      nextSeq := j.nextSeq + 1
      dropped := j.dropped }
  else
    match j.entries with
    | [] =>
        -- Unreachable for a valid journal (capacity is positive), but keeps
        -- the operation total.
        { entries := [entry], nextSeq := j.nextSeq + 1, dropped := j.dropped }
    | _ :: rest =>
        { entries := rest ++ [entry]
          nextSeq := j.nextSeq + 1
          dropped := j.dropped + 1 }

/-- Drop every retained entry and reset all counters. -/
def clear (_j : EventJournal) : EventJournal := new

/-- Rebuild a journal from oldest-to-newest events. Sequence numbers are
reconstructed as `nextSeq - events.length + i`. Returns `none` when the
entry list exceeds capacity or `nextSeq < events.length`. -/
def fromEvents (events : List Event) (nextSeq dropped : Nat) : Option EventJournal :=
  if events.length > JOURNAL_CAP then none
  else if nextSeq < events.length then none
  else
    some { entries := entriesFrom (nextSeq - events.length) events
           nextSeq := nextSeq
           dropped := dropped }

@[simp] theorem len_new : EventJournal.new.len = 0 := rfl
@[simp] theorem len_clear (j : EventJournal) : j.clear.len = 0 := rfl

/-- Ring length is always at most capacity. -/
def Inv (j : EventJournal) : Prop := j.entries.length ≤ JOURNAL_CAP

theorem new_inv : EventJournal.new.Inv := by simp [Inv, EventJournal.new, JOURNAL_CAP]

theorem clear_inv (j : EventJournal) : j.clear.Inv := by
  simp [Inv, EventJournal.clear, EventJournal.new, JOURNAL_CAP]

theorem push_len_below {j : EventJournal} (h : j.entries.length < JOURNAL_CAP) (e : Event) :
    (j.push e).entries = j.entries ++ [{ seq := j.nextSeq, event := e }] ∧
      (j.push e).nextSeq = j.nextSeq + 1 ∧
      (j.push e).dropped = j.dropped := by
  simp [EventJournal.push, h]

/-- When the ring is full, the oldest retained entry is overwritten, order is
preserved, and `dropped` increments. -/
theorem push_full {j : EventJournal} (h : j.entries.length = JOURNAL_CAP) (e : Event) :
    (j.push e).entries = j.entries.tail ++ [{ seq := j.nextSeq, event := e }] ∧
      (j.push e).nextSeq = j.nextSeq + 1 ∧
      (j.push e).dropped = j.dropped + 1 := by
  have hnot : ¬ j.entries.length < JOURNAL_CAP := by omega
  cases hcases : j.entries with
  | nil =>
      simp [hcases, JOURNAL_CAP] at h
  | cons x rest =>
      have hnot' : ¬ (rest.length + 1 < JOURNAL_CAP) := by
        simp only [JOURNAL_CAP] at h ⊢
        simp [hcases] at h
        omega
      simp [EventJournal.push, hcases, hnot']

theorem push_inv {j : EventJournal} (h : j.Inv) (e : Event) : (j.push e).Inv := by
  by_cases hlt : j.entries.length < JOURNAL_CAP
  · unfold Inv
    rw [(push_len_below hlt e).1]
    simp only [List.length_append, List.length_singleton]
    have := h
    unfold Inv at this
    omega
  · have hlen : j.entries.length = JOURNAL_CAP := by
      unfold Inv at h
      omega
    unfold Inv
    rw [(push_full hlen e).1]
    cases hcases : j.entries with
    | nil => simp [hcases, JOURNAL_CAP] at hlen
    | cons x rest =>
        simp only [List.length_append, List.length_singleton, List.tail_cons]
        have hrest : rest.length + 1 = JOURNAL_CAP := by
          simpa [hcases] using hlen
        omega

/-- The entry appended by `push` is the newest retained entry and carries the
old `nextSeq`. -/
theorem push_last {j : EventJournal} (h : j.Inv) (e : Event) :
    ∃ pre : List JournalEntry,
      (j.push e).entries = pre ++ [{ seq := j.nextSeq, event := e }] := by
  by_cases hlt : j.entries.length < JOURNAL_CAP
  · exact ⟨j.entries, (push_len_below hlt e).1⟩
  · have hlen : j.entries.length = JOURNAL_CAP := by
      unfold Inv at h
      omega
    refine ⟨j.entries.tail, (push_full hlen e).1⟩

/-- Every push assigns the current `nextSeq` and advances it by one. -/
theorem push_nextSeq (j : EventJournal) (e : Event) :
    (j.push e).nextSeq = j.nextSeq + 1 := by
  by_cases hlt : j.entries.length < JOURNAL_CAP
  · exact (push_len_below hlt e).2.1
  · unfold EventJournal.push
    split
    · rfl
    · cases j.entries <;> rfl

/-- Every push emits the event as a retained entry with sequence `nextSeq`. -/
theorem push_mem {j : EventJournal} (h : j.Inv) (e : Event) :
    { seq := j.nextSeq, event := e } ∈ (j.push e).entries := by
  have ⟨pre, hp⟩ := push_last h e
  rw [hp]
  simp

theorem push_iter_length_le {j : EventJournal} (h : j.Inv) (e : Event) :
    (j.push e).len ≤ JOURNAL_CAP := push_inv h e

/-- Clearing removes all entries and resets `nextSeq` and `dropped`. -/
@[simp] theorem clear_entries (j : EventJournal) : j.clear.entries = [] := rfl
@[simp] theorem clear_nextSeq (j : EventJournal) : j.clear.nextSeq = 0 := rfl
@[simp] theorem clear_dropped (j : EventJournal) : j.clear.dropped = 0 := rfl

/-- Reconstruction from events validates capacity and sequence bounds. -/
theorem fromEvents_len_le {events : List Event} {nextSeq dropped : Nat}
    {j : EventJournal} (h : EventJournal.fromEvents events nextSeq dropped = some j) :
    events.length ≤ JOURNAL_CAP ∧ nextSeq ≥ events.length := by
  unfold EventJournal.fromEvents at h
  split at h
  · cases h
  · rename_i hcap
    split at h
    · cases h
    · rename_i hseq
      cases h
      exact ⟨by omega, by omega⟩

theorem fromEvents_entries {events : List Event} {nextSeq dropped : Nat}
    {j : EventJournal} (h : EventJournal.fromEvents events nextSeq dropped = some j) :
    j.entries = entriesFrom (nextSeq - events.length) events := by
  unfold EventJournal.fromEvents at h
  split at h
  · cases h
  · rename_i hcap
    split at h
    · cases h
    · cases h
      rfl

theorem entriesFrom_length (start : Nat) (events : List Event) :
    (entriesFrom start events).length = events.length := by
  induction events generalizing start with
  | nil => rfl
  | cons e rest ih => simp [entriesFrom, ih]

theorem entriesFrom_get? (start : Nat) (events : List Event) (i : Nat)
    (hi : i < events.length) :
    (entriesFrom start events)[i]? =
      some { seq := start + i, event := events[i]'(by exact hi) } := by
  induction events generalizing start i with
  | nil => simp at hi
  | cons e rest ih =>
      cases i with
      | zero => simp [entriesFrom]
      | succ i =>
          simp only [List.length_cons] at hi
          have hsucc : start + 1 + i = start + (i + 1) := by omega
          simp [entriesFrom, ih (start + 1) i (by omega), hsucc]

end EventJournal

end Umpire
