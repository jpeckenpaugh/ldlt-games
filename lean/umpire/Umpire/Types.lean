/-!
# Core types for the `ldlt-umpire` RPS-0 authority

These declarations mirror the public value types in
`crates/ldlt-umpire/src/state.rs`. Bounded `u8` counters are represented by
`Nat` and constrained by the reachability invariant in `State.lean`; the
64-bit seed and commitment are represented by `UInt64` so wrapping FNV-1a and
SplitMix64 arithmetic match Rust exactly.
-/

namespace Umpire

/-- Game phase. -/
inductive Phase where
  | idle
  | playing
  | matchOver
  deriving DecidableEq, Repr, Inhabited

/-- One Rock/Paper/Scissors move. -/
inductive Move where
  | rock
  | paper
  | scissors
  deriving DecidableEq, Repr, Inhabited

namespace Move

def asChar : Move → Char
  | rock => 'R'
  | paper => 'P'
  | scissors => 'S'

def asStr : Move → String
  | rock => "R"
  | paper => "P"
  | scissors => "S"

def parse : Char → Option Move
  | 'R' => some rock
  | 'r' => some rock
  | 'P' => some paper
  | 'p' => some paper
  | 'S' => some scissors
  | 's' => some scissors
  | _ => none

/-- `self` beats `other`. -/
def beats : Move → Move → Bool
  | rock, scissors => true
  | scissors, paper => true
  | paper, rock => true
  | _, _ => false

@[simp] theorem parse_asChar (m : Move) : parse m.asChar = some m := by
  cases m <;> rfl
@[simp] theorem beats_irrefl (m : Move) : beats m m = false := by
  cases m <;> rfl

end Move

inductive Outcome where
  | win
  | loss
  | draw
  deriving DecidableEq, Repr, Inhabited

namespace Outcome

def asStr : Outcome → String
  | win => "WIN"
  | loss => "LOSS"
  | draw => "DRAW"

end Outcome

/-- Journal severity. `diag` is reserved for adapters and not produced by
the authority. -/
inductive Level where
  | info
  | warn
  | diag
  deriving DecidableEq, Repr, Inhabited

namespace Level

def asStr : Level → String
  | info => "info"
  | warn => "warn"
  | diag => "diag"

end Level

inductive RejectReason where
  | invalidMove
  | outOfTurn
  | matchOver
  | badRounds
  | noMatch
  deriving DecidableEq, Repr, Inhabited

namespace RejectReason

def asStr : RejectReason → String
  | invalidMove => "invalid_move"
  | outOfTurn => "out_of_turn"
  | matchOver => "match_over"
  | badRounds => "bad_rounds"
  | noMatch => "no_match"

end RejectReason

/-- One authority intent. -/
inductive Intent where
  | newMatch (seed : UInt64) (rounds : Nat)
  | playMove (mv : Move)
  | reset
  deriving DecidableEq, Repr, Inhabited

/-- Semantic events emitted by `State.apply`. -/
inductive Event where
  | matchStarted (seed : UInt64) (rounds : Nat)
  | moveAccepted (round : Nat) (mv : Move)
  | aiMoved (round : Nat) (mv : Move)
  | roundResolved (round : Nat) (outcome : Outcome)
      (wins losses draws : Nat)
  | matchOver (wins losses draws : Nat) (hash : UInt64)
  | rejected (reason : RejectReason)
  deriving DecidableEq, Repr, Inhabited

namespace Event

def isCommitted : Event → Bool
  | .rejected _ => false
  | .matchOver _ _ _ _ => false
  | _ => true

def level : Event → Level
  | .rejected _ => .warn
  | _ => .info

@[simp] theorem isCommitted_rejected (r : RejectReason) :
    (Event.rejected r).isCommitted = false := rfl
@[simp] theorem isCommitted_matchOver (w l d : Nat) (h : UInt64) :
    (Event.matchOver w l d h).isCommitted = false := rfl
@[simp] theorem isCommitted_matchStarted (s : UInt64) (r : Nat) :
    (Event.matchStarted s r).isCommitted = true := rfl
@[simp] theorem level_rejected (r : RejectReason) :
    (Event.rejected r).level = .warn := rfl

end Event

/-- Maximum number of events an `apply` can emit. Rust's fixed `EventLog`
capacity is 16; the actual maximum is four (three round events plus
`match_over`). -/
def MAX_EVENTS : Nat := 16

/-- Fixed-batch event log, represented by its emitted sequence. `apply`
never emits more than four events, so the Rust capacity of 16 is never
reached. -/
structure EventLog where
  events : List Event
  deriving DecidableEq, Repr, Inhabited

namespace EventLog

def empty : EventLog := { events := [] }

def push (log : EventLog) (event : Event) : EventLog :=
  { events := log.events ++ [event] }

def len (log : EventLog) : Nat := log.events.length

def isEmpty (log : EventLog) : Bool := log.events.isEmpty

def get? (log : EventLog) (index : Nat) : Option Event := log.events[index]?

@[simp] theorem len_empty : EventLog.empty.len = 0 := rfl
@[simp] theorem events_push (log : EventLog) (e : Event) :
    (log.push e).events = log.events ++ [e] := rfl
@[simp] theorem len_push (log : EventLog) (e : Event) :
    (log.push e).len = log.len + 1 := by
  simp [EventLog.push, EventLog.len]

end EventLog

end Umpire
