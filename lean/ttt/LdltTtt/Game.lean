import Init.Omega
import LdltTtt.Round

/-!
# Formal model of `ldlt_ttt::game`

This file mirrors the best-of-N match state machine in
`crates/ldlt-ttt/src/game.rs`.  A match owns a configured round count in
`1..=10`, a round-result prefix, the current `Round`, and the match status.
-/

namespace LdltTtt

inductive MatchStatus where
  | inProgress
  | xWins
  | oWins
  | draw
  deriving DecidableEq, Repr, Inhabited

namespace MatchStatus

def isOver : MatchStatus → Bool
  | inProgress => false
  | xWins => true
  | oWins => true
  | draw => true

def asString : MatchStatus → String
  | inProgress => "in_progress"
  | xWins => "x_wins"
  | oWins => "o_wins"
  | draw => "draw"

@[simp] theorem isOver_inProgress : isOver inProgress = false := rfl
@[simp] theorem isOver_xWins : isOver xWins = true := rfl
@[simp] theorem isOver_oWins : isOver oWins = true := rfl
@[simp] theorem isOver_draw : isOver draw = true := rfl

theorem eq_inProgress_of_isOver_false {s : MatchStatus} (h : s.isOver = false) :
    s = inProgress := by
  cases s <;> simp [isOver] at h ⊢

end MatchStatus

inductive Action where
  | place (square : Nat)
  | nextRound
  | reset
  deriving DecidableEq, Repr, Inhabited

inductive Reject where
  | matchOver
  | roundOver
  | roundInProgress
  | outOfRange
  | occupied
  deriving DecidableEq, Repr, Inhabited

namespace Reject

def asString : Reject → String
  | matchOver => "match_over"
  | roundOver => "round_over"
  | roundInProgress => "round_in_progress"
  | outOfRange => "out_of_range"
  | occupied => "occupied"

end Reject

def rejectOfRound : RoundReject → Reject
  | .roundOver => .roundOver
  | .outOfRange => .outOfRange
  | .occupied => .occupied

def roundRejectOf : Reject → Option RoundReject
  | .roundOver => some .roundOver
  | .outOfRange => some .outOfRange
  | .occupied => some .occupied
  | _ => none

theorem roundRejectOf_rejectOfRound (r : RoundReject) :
    roundRejectOf (rejectOfRound r) = some r := by
  cases r <;> rfl

structure Score where
  x : Nat
  o : Nat
  draws : Nat
  deriving DecidableEq, Repr

def Score.played (s : Score) : Nat := s.x + s.o + s.draws

/-- Count completed (non-`none`) round slots. -/
def countSome : List (Option RoundStatus) → Nat
  | [] => 0
  | none :: rest => countSome rest
  | some _ :: rest => countSome rest + 1

/-- Count slots with a particular completed status. -/
def countStatus (status : RoundStatus) : List (Option RoundStatus) → Nat
  | [] => 0
  | none :: rest => countStatus status rest
  | some r :: rest => countStatus status rest + if r = status then 1 else 0

/-- Replace a slot at `index`, leaving the list unchanged past the end. -/
def setAt : List (Option RoundStatus) → Nat → Option RoundStatus →
    List (Option RoundStatus)
  | [], _, _ => []
  | _ :: rest, 0, value => value :: rest
  | slot :: rest, n + 1, value => slot :: setAt rest n value

/-- Every element is `none`. -/
def AllNone : List (Option RoundStatus) → Prop
  | [] => True
  | none :: rest => AllNone rest
  | some _ :: _ => False

/-- All `some` entries precede all `none` entries. -/
def CompletedPrefix : List (Option RoundStatus) → Prop
  | [] => True
  | some _ :: rest => CompletedPrefix rest
  | none :: rest => AllNone rest

/-- A best-of-N match, mirroring the stored fields of Rust `Game`. -/
structure Game where
  rounds : Nat
  round : Round
  results : List (Option RoundStatus)
  status : MatchStatus

def countResults (g : Game) (status : RoundStatus) : Nat :=
  countStatus status g.results

def Game.completedRounds (g : Game) : Nat := countSome g.results
def Game.xWins (g : Game) : Nat := countResults g .xWins
def Game.oWins (g : Game) : Nat := countResults g .oWins
def Game.draws (g : Game) : Nat := countResults g .draw
def Game.score (g : Game) : Score :=
  { x := g.xWins, o := g.oWins, draws := g.draws }
def Game.isOver (g : Game) : Bool := g.status.isOver
def Game.remainingRounds (g : Game) : Nat :=
  if g.status.isOver then 0 else g.rounds - g.completedRounds
def Game.roundNumber (g : Game) : Nat :=
  if g.status.isOver || g.round.status.isOver then
    g.completedRounds
  else
    g.completedRounds + 1
def Game.winTarget (g : Game) : Nat := g.rounds / 2 + 1

/-- Decide the match status from the result history and remaining rounds. -/
def Game.decide (g : Game) : MatchStatus :=
  let x := g.xWins
  let o := g.oWins
  let remaining := g.rounds - g.completedRounds
  if x > o + remaining then
    .xWins
  else if o > x + remaining then
    .oWins
  else if remaining = 0 then
    .draw
  else
    .inProgress

/-- The mark that opened the current round, inferred from completed-round
parity, matching Rust's `next_round` opener rule. -/
def Game.roundFirst (g : Game) : Mark :=
  if g.round.status = .inProgress then
    if g.completedRounds % 2 = 0 then .X else .O
  else
    if (g.completedRounds - 1) % 2 = 0 then .X else .O

def Game.fromRounds (rounds : Nat) : Game :=
  { rounds := rounds
    round := Round.new
    results := List.replicate rounds none
    status := .inProgress }

inductive ConfigError where
  | roundsOutOfRange (rounds : Nat)
  deriving DecidableEq, Repr

def validRounds (rounds : Nat) : Prop := 1 ≤ rounds ∧ rounds ≤ 10

def Game.new? (rounds : Nat) : Except ConfigError Game :=
  if _h : 1 ≤ rounds ∧ rounds ≤ 10 then .ok (Game.fromRounds rounds)
  else .error (.roundsOutOfRange rounds)

private def afterPlace (g : Game) (r' : Round) : Game :=
  let g1 : Game := { g with round := r' }
  if r'.status.isOver then
    let g2 : Game :=
      { g1 with results := setAt g1.results g1.completedRounds (some r'.status) }
    { g2 with status := g2.decide }
  else
    g1

private def placeAction (g : Game) (square : Nat) : Except Reject Game :=
  if g.status.isOver then
    .error .matchOver
  else if g.round.status.isOver then
    .error .roundOver
  else
    match g.round.place square with
    | .error err => .error (rejectOfRound err)
    | .ok r' => .ok (afterPlace g r')

private def nextRoundAction (g : Game) : Except Reject Game :=
  if g.status.isOver then
    .error .matchOver
  else if g.round.status = .inProgress then
    .error .roundInProgress
  else
    let first := if g.completedRounds % 2 = 0 then .X else .O
    .ok { g with round := Round.newWithFirst first }

/-- Apply one match action. Rejections return an error and produce no new
state, mirroring Rust's `Result<(), Reject>` mutation semantics. -/
def Game.apply (g : Game) (action : Action) : Except Reject Game :=
  match action with
  | .place square => placeAction g square
  | .nextRound => nextRoundAction g
  | .reset => .ok (Game.fromRounds g.rounds)

def Game.resetWithRounds (_g : Game) (rounds : Nat) :
    Except ConfigError Game :=
  if _h : 1 ≤ rounds ∧ rounds ≤ 10 then .ok (Game.fromRounds rounds)
  else .error (.roundsOutOfRange rounds)

/-! ## List and count lemmas -/

theorem countSome_nil : countSome [] = 0 := rfl
theorem countSome_none (rest) : countSome (none :: rest) = countSome rest := rfl
theorem countSome_some (r rest) : countSome (some r :: rest) = countSome rest + 1 := rfl

theorem countStatus_nil (s) : countStatus s [] = 0 := rfl
theorem countStatus_none (s rest) : countStatus s (none :: rest) = countStatus s rest := rfl
theorem countStatus_some (s r rest) :
    countStatus s (some r :: rest) = countStatus s rest + if r = s then 1 else 0 := rfl

theorem countStatus_none_list (s n) : countStatus s (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, countStatus_none, ih]

theorem countSome_none_list (n) : countSome (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, countSome_none, ih]

theorem countSome_le_length (ls) : countSome ls ≤ ls.length := by
  induction ls with
  | nil => simp [countSome]
  | cons x xs ih =>
    cases x with
    | none => simp [countSome]; omega
    | some r => simp [countSome]; omega

theorem AllNone.completedPrefix {ls} (h : AllNone ls) : CompletedPrefix ls := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [AllNone] at h
      exact h
    | some r => simp [AllNone] at h

theorem AllNone.countSome {ls} (h : AllNone ls) : countSome ls = 0 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [AllNone] at h
      exact ih h
    | some r => simp [AllNone] at h

theorem AllNone.countStatus (s : RoundStatus) {ls : List (Option RoundStatus)}
    (h : AllNone ls) : countStatus s ls = 0 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [AllNone] at h
      rw [countStatus_none]
      exact ih h
    | some r => simp [AllNone] at h

theorem allNone_replicate (n : Nat) : AllNone (List.replicate n none) := by
  induction n with
  | zero => trivial
  | succ n ih => simp [List.replicate_succ, AllNone, ih]

theorem completedPrefix_replicate (n : Nat) :
    CompletedPrefix (List.replicate n none) :=
  (allNone_replicate n).completedPrefix

theorem setAt_length (ls n v) : (setAt ls n v).length = ls.length := by
  induction ls generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simp [setAt, ih]

/-- Recording a result into the first empty slot advances the completed prefix
and its completed count by one. -/
theorem setAt_completedPrefix_of_lt {ls : List (Option RoundStatus)}
    {value : Option RoundStatus} (hv : value.isSome = true)
    (hp : CompletedPrefix ls) (hlt : countSome ls < ls.length) :
    CompletedPrefix (setAt ls (countSome ls) value) ∧
    countSome (setAt ls (countSome ls) value) = countSome ls + 1 := by
  induction ls with
  | nil => simp [countSome] at hlt
  | cons x xs ih =>
    cases x with
    | some r =>
      simp only [CompletedPrefix] at hp
      have hlt' : countSome xs < xs.length := by
        simp [countSome] at hlt; omega
      have hih := ih hp hlt'
      have hset : setAt (some r :: xs) (countSome (some r :: xs)) value =
          some r :: setAt xs (countSome xs) value := by
        simp [setAt, countSome]
      rw [hset]
      constructor
      · exact hih.1
      · show countSome (setAt xs (countSome xs) value) + 1 =
            countSome (some r :: xs) + 1
        rw [hih.2]
        simp [countSome]
    | none =>
      have hall : AllNone xs := hp
      have hzero : countSome (none :: xs) = 0 := by
        simp [countSome, hall.countSome]
      have hnew : setAt (none :: xs) (countSome (none :: xs)) value =
          value :: xs := by
        rw [hzero]
        rfl
      constructor
      · rw [hnew]
        cases value with
        | none => simp at hv
        | some v =>
          show CompletedPrefix xs
          exact hall.completedPrefix
      · rw [hnew]
        cases value with
        | none => simp at hv
        | some v =>
          show countSome xs + 1 = countSome (none :: xs) + 1
          rw [hzero, hall.countSome]

theorem countStatus_setAt_completed_same {ls : List (Option RoundStatus)}
    {r : RoundStatus} (hp : CompletedPrefix ls)
    (hlt : countSome ls < ls.length) :
    countStatus r (setAt ls (countSome ls) (some r)) = countStatus r ls + 1 := by
  induction ls with
  | nil => simp [countSome] at hlt
  | cons x xs ih =>
    cases x with
    | some s =>
      simp only [CompletedPrefix] at hp
      have hlt' : countSome xs < xs.length := by
        simp [countSome] at hlt; omega
      have hset : setAt (some s :: xs) (countSome (some s :: xs)) (some r) =
          some s :: setAt xs (countSome xs) (some r) := by
        simp [setAt, countSome]
      rw [hset]
      simp only [countStatus]
      have hih := ih hp hlt'
      rw [hih]
      omega
    | none =>
      have hall : AllNone xs := hp
      have hzero : countSome (none :: xs) = 0 := by
        simp [countSome, hall.countSome]
      have hset : setAt (none :: xs) (countSome (none :: xs)) (some r) =
          some r :: xs := by
        rw [hzero]; rfl
      rw [hset]
      simp [countStatus, hall.countStatus]

theorem countStatus_setAt_completed_other {ls : List (Option RoundStatus)}
    {r s : RoundStatus} (hne : r ≠ s) (hp : CompletedPrefix ls)
    (hlt : countSome ls < ls.length) :
    countStatus r (setAt ls (countSome ls) (some s)) = countStatus r ls := by
  have hsr : s ≠ r := fun h => hne h.symm
  induction ls with
  | nil => simp [countSome] at hlt
  | cons x xs ih =>
    cases x with
    | some t =>
      simp only [CompletedPrefix] at hp
      have hlt' : countSome xs < xs.length := by
        simp [countSome] at hlt; omega
      have hset : setAt (some t :: xs) (countSome (some t :: xs)) (some s) =
          some t :: setAt xs (countSome xs) (some s) := by
        simp [setAt, countSome]
      rw [hset]
      simp only [countStatus]
      have hih := ih hp hlt'
      rw [hih]
    | none =>
      have hall : AllNone xs := hp
      have hzero : countSome (none :: xs) = 0 := by
        simp [countSome, hall.countSome]
      have hset : setAt (none :: xs) (countSome (none :: xs)) (some s) =
          some s :: xs := by
        rw [hzero]; rfl
      rw [hset]
      simp [countStatus, hsr, hall.countStatus]

/-- A completed round status is never `inProgress`. -/
theorem roundFinished_status_ne_inProgress {r : Round}
    (h : r.status.isOver = true) : r.status ≠ .inProgress := by
  cases hs : r.status <;> simp [RoundStatus.isOver, hs] at h ⊢

/-- A round status that is not `inProgress` is one of the three terminal
statuses. -/
theorem terminal_status_cases {s : RoundStatus} (h : s ≠ .inProgress) :
    s = .xWins ∨ s = .oWins ∨ s = .draw := by
  cases s <;> simp at h ⊢

/-! ## Match invariant -/

structure GameInvariant (g : Game) : Prop where
  roundsRange : 1 ≤ g.rounds ∧ g.rounds ≤ 10
  resultsLen : g.results.length = g.rounds
  resultsPrefix : CompletedPrefix g.results
  resultsTerminal : ∀ r ∈ g.results, ∀ s, r = some s → s ≠ .inProgress
  completedLe : g.completedRounds ≤ g.rounds
  roundSlot : g.round.status = .inProgress → g.completedRounds < g.rounds
  statusDecided : g.status = g.decide
  roundInv : RoundInvariantFrom g.roundFirst g.round

inductive GameReachableFromRounds (rounds : Nat) : Game → Prop where
  | fresh : validRounds rounds → GameReachableFromRounds rounds (Game.fromRounds rounds)
  | step {g g' : Game} {action : Action} :
      GameReachableFromRounds rounds g →
      g.apply action = .ok g' →
      GameReachableFromRounds rounds g'

theorem Game.fromRounds_roundInv (rounds : Nat) :
    RoundInvariantFrom
      (Game.fromRounds rounds).roundFirst (Game.fromRounds rounds).round := by
  have hcomp : (Game.fromRounds rounds).completedRounds = 0 := by
    simp [Game.fromRounds, Game.completedRounds, countSome_none_list]
  have hrf : (Game.fromRounds rounds).roundFirst = Mark.X := by
    have hstatus : (Game.fromRounds rounds).round.status = .inProgress := rfl
    simp [Game.roundFirst, hstatus, hcomp]
  rw [hrf]
  simpa [Game.fromRounds, Round.new] using roundInvariant_fresh Mark.X

theorem decide_fromRounds (rounds : Nat) (hvalid : validRounds rounds) :
    (Game.fromRounds rounds).decide = .inProgress := by
  obtain ⟨h1, h10⟩ := hvalid
  have hx : (Game.fromRounds rounds).xWins = 0 := by
    simp [Game.xWins, countResults, Game.fromRounds, countStatus_none_list]
  have ho : (Game.fromRounds rounds).oWins = 0 := by
    simp [Game.oWins, countResults, Game.fromRounds, countStatus_none_list]
  have hc : (Game.fromRounds rounds).completedRounds = 0 := by
    simp [Game.fromRounds, Game.completedRounds, countSome_none_list]
  have hnot : ¬ (0 > 0 + (Game.fromRounds rounds).rounds) := by
    simp [Game.fromRounds]
  have hne : (Game.fromRounds rounds).rounds ≠ 0 := by
    simp [Game.fromRounds]
    omega
  simp [Game.decide, hx, ho, hc, hne]

theorem gameInvariant_fresh {rounds : Nat} (hvalid : validRounds rounds) :
    GameInvariant (Game.fromRounds rounds) := by
  obtain ⟨h1, h10⟩ := hvalid
  have hcomp : (Game.fromRounds rounds).completedRounds = 0 := by
    simp [Game.fromRounds, Game.completedRounds, countSome_none_list]
  refine ⟨⟨h1, h10⟩, ?_, ?_, ?_, ?_, ?_, ?_, Game.fromRounds_roundInv rounds⟩
  · simp [Game.fromRounds]
  · simpa [Game.fromRounds] using completedPrefix_replicate rounds
  · intro r hr s hs
    rw [Game.fromRounds] at hr
    simp only [List.mem_replicate] at hr
    rcases hr with ⟨_, rfl⟩
    cases hs
  · rw [hcomp]
    exact Nat.zero_le rounds
  · intro _
    rw [hcomp]
    show 0 < rounds
    omega
  · show MatchStatus.inProgress = (Game.fromRounds rounds).decide
    rw [decide_fromRounds rounds ⟨h1, h10⟩]


/-! ## Additional decision and list lemmas -/

theorem RoundStatus.isOver_eq_true_iff {s : RoundStatus} :
    s.isOver = true ↔ s ≠ .inProgress := by
  cases s <;> simp [RoundStatus.isOver]

theorem RoundStatus.isOver_eq_false_iff {s : RoundStatus} :
    s.isOver = false ↔ s = .inProgress := by
  cases s <;> simp [RoundStatus.isOver]

theorem Game.decide_set_round (g : Game) (r : Round) :
    ({ g with round := r }).decide = g.decide := by
  rfl

theorem Game.decide_eq_inProgress_iff (g : Game) :
    g.decide = .inProgress ↔
      ¬ (g.xWins > g.oWins + (g.rounds - g.completedRounds)) ∧
      ¬ (g.oWins > g.xWins + (g.rounds - g.completedRounds)) ∧
      g.rounds - g.completedRounds ≠ 0 := by
  unfold Game.decide
  by_cases hx : g.oWins + (g.rounds - g.completedRounds) < g.xWins
  · simp [hx]
  · by_cases ho : g.xWins + (g.rounds - g.completedRounds) < g.oWins
    · simp [hx, ho]
    · by_cases hr : g.rounds - g.completedRounds = 0
      · simp only [hr, Nat.add_zero] at hx ho
        simp [hx, ho, hr]
      · simp [hx, ho, hr]

theorem Game.decide_eq_xWins_iff (g : Game) :
    g.decide = .xWins ↔
      g.xWins > g.oWins + (g.rounds - g.completedRounds) := by
  unfold Game.decide
  by_cases hx : g.oWins + (g.rounds - g.completedRounds) < g.xWins
  · simp [hx]
  · by_cases ho : g.xWins + (g.rounds - g.completedRounds) < g.oWins
    · simp [hx, ho]
    · by_cases hr : g.rounds - g.completedRounds = 0
      · simp only [hr, Nat.add_zero] at hx ho
        simp [hx, ho, hr]
      · simp [hx, ho, hr]

theorem Game.decide_eq_oWins_iff (g : Game) :
    g.decide = .oWins ↔
      ¬ (g.xWins > g.oWins + (g.rounds - g.completedRounds)) ∧
      g.oWins > g.xWins + (g.rounds - g.completedRounds) := by
  unfold Game.decide
  by_cases hx : g.oWins + (g.rounds - g.completedRounds) < g.xWins
  · simp [hx]
  · by_cases ho : g.xWins + (g.rounds - g.completedRounds) < g.oWins
    · simp [hx, ho]
    · by_cases hr : g.rounds - g.completedRounds = 0
      · simp only [hr, Nat.add_zero] at hx ho
        simp [hx, ho, hr]
      · simp [hx, ho, hr]

theorem Game.decide_eq_draw_iff (g : Game) :
    g.decide = .draw ↔
      ¬ (g.xWins > g.oWins + (g.rounds - g.completedRounds)) ∧
      ¬ (g.oWins > g.xWins + (g.rounds - g.completedRounds)) ∧
      g.rounds - g.completedRounds = 0 := by
  unfold Game.decide
  by_cases hx : g.oWins + (g.rounds - g.completedRounds) < g.xWins
  · simp [hx]
  · by_cases ho : g.xWins + (g.rounds - g.completedRounds) < g.oWins
    · simp [hx, ho]
    · by_cases hr : g.rounds - g.completedRounds = 0
      · simp only [hr, Nat.add_zero] at hx ho
        simp [hx, ho, hr]
      · simp [hx, ho, hr]

theorem mem_setAt {ls : List (Option RoundStatus)} {n : Nat}
    {value : Option RoundStatus} {x : Option RoundStatus}
    (h : x ∈ setAt ls n value) : x ∈ ls ∨ x = value := by
  induction ls generalizing n with
  | nil => simp [setAt] at h
  | cons slot rest ih =>
    cases n with
    | zero =>
      have hset : setAt (slot :: rest) 0 value = value :: rest := rfl
      rw [hset] at h
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem slot hmem)
    | succ n =>
      have hset : setAt (slot :: rest) (n + 1) value =
          slot :: setAt rest n value := rfl
      rw [hset] at h
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl List.mem_cons_self
      · rcases ih hmem with hol | hval
        · exact Or.inl (List.mem_cons_of_mem slot hol)
        · exact Or.inr hval

theorem countSome_eq_sum_status {ls : List (Option RoundStatus)}
    (ht : ∀ r ∈ ls, ∀ s, r = some s → s ≠ .inProgress) :
    countSome ls = countStatus .xWins ls + countStatus .oWins ls +
      countStatus .draw ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have hxs : ∀ r ∈ xs, ∀ s, r = some s → s ≠ .inProgress := by
      intro r hr; exact ht r (List.mem_cons_of_mem x hr)
    have hih := ih hxs
    cases x with
    | none =>
      simp [countSome, countStatus, hih]
    | some s =>
      have hterm : s ≠ .inProgress := ht (some s) List.mem_cons_self s rfl
      rcases terminal_status_cases hterm with hs | hs | hs
      · simp [countSome, countStatus, hs, hih]
        omega
      · simp [countSome, countStatus, hs, hih]
        omega
      · simp [countSome, countStatus, hs, hih]
        omega

theorem Game.score_played_eq_completed (g : Game)
    (ht : ∀ r ∈ g.results, ∀ s, r = some s → s ≠ .inProgress) :
    g.score.played = g.completedRounds := by
  have h := countSome_eq_sum_status ht
  unfold Score.played Game.score
  dsimp only
  unfold Game.completedRounds Game.xWins Game.oWins Game.draws countResults
  omega

theorem Game.decide_remaining_ne_zero_of_inProgress {g : Game}
    (h : g.decide = .inProgress) : g.rounds - g.completedRounds ≠ 0 := by
  have h' := (Game.decide_eq_inProgress_iff g).mp h
  exact h'.2.2

/-! ## Preservation of the match invariant -/

theorem gameInvariant_afterPlace {g : Game} {r' : Round} {square : Nat}
    (hinv : GameInvariant g)
    (hround : g.round.status = .inProgress)
    (hstep : g.round.place square = .ok r') :
    GameInvariant (afterPlace g r') := by
  let first : Mark := if g.completedRounds % 2 = 0 then .X else .O
  have hfirst : g.roundFirst = first := by
    simp [Game.roundFirst, hround, first]
  have hinvStep : RoundInvariantFrom first r' := by
    have h := roundInvariant_step (first := g.roundFirst) hinv.roundInv hstep
    simpa [hfirst] using h
  by_cases hover : r'.status.isOver = true
  · -- the round just finished: record the result and decide the match
    have hterm : r'.status ≠ .inProgress :=
      roundFinished_status_ne_inProgress hover
    let results' : List (Option RoundStatus) :=
      setAt g.results g.completedRounds (some r'.status)
    let g2 : Game := { g with round := r', results := results' }
    let g3 : Game := { g2 with status := g2.decide }
    have hafter : afterPlace g r' = g3 := by
      simp [afterPlace, hover, g2, g3, results', Game.completedRounds]
    rw [hafter]
    have hlt : g.completedRounds < g.rounds := hinv.roundSlot hround
    have hltList : countSome g.results < g.results.length := by
      rw [hinv.resultsLen]
      exact hlt
    have hset := setAt_completedPrefix_of_lt
      (ls := g.results) (value := some r'.status) (by rfl)
      hinv.resultsPrefix hltList
    have hprefix : CompletedPrefix results' := hset.1
    have hcount' : countSome results' = countSome g.results + 1 := hset.2
    have hcomp3 : g3.completedRounds = g.completedRounds + 1 := hcount'
    have hlen3 : g3.results.length = g3.rounds := by
      simp [g3, g2, results', setAt_length, hinv.resultsLen]
    have hterm3 : ∀ r ∈ g3.results, ∀ s, r = some s → s ≠ .inProgress := by
      intro r hr s hs
      have hm := mem_setAt (ls := g.results) (n := g.completedRounds)
        (value := some r'.status) hr
      rcases hm with hold | hval
      · exact hinv.resultsTerminal r hold s hs
      · rw [hval] at hs
        cases hs
        exact hterm
    have hle3 : g3.completedRounds ≤ g3.rounds := by
      simp [g3, g2] at hcomp3 ⊢
      omega
    have hslot3 : g3.round.status = .inProgress → g3.completedRounds < g3.rounds := by
      intro hcon
      exact absurd hcon hterm
    have hrf : g3.roundFirst = first := by
      unfold Game.roundFirst
      have hnot : g3.round.status ≠ .inProgress := hterm
      simp [hnot, hcomp3, first]
    refine ⟨hinv.roundsRange, hlen3, ?_, hterm3, hle3, hslot3, ?_, ?_⟩
    · exact hprefix
    · rfl
    · simpa [hrf] using hinvStep
  · -- the round is still in progress
    have hnotOver : r'.status.isOver = false := by
      cases hv : r'.status.isOver <;> simp [hv] at hover ⊢
    have hround' : r'.status = .inProgress :=
      RoundStatus.eq_inProgress_of_isOver_false hnotOver
    let g3 : Game := { g with round := r' }
    have hafter : afterPlace g r' = g3 := by
      simp [afterPlace, hover, g3]
    rw [hafter]
    have hfirst3 : g3.roundFirst = first := by
      have hcomp3 : g3.completedRounds = g.completedRounds := rfl
      have hstatus3 : g3.round.status = .inProgress := by simpa [g3] using hround'
      unfold Game.roundFirst
      rw [ite_eq_left hstatus3]
      simp [hcomp3, first]
    refine ⟨hinv.roundsRange, ?_, ?_, hinv.resultsTerminal, ?_,
      ?_, ?_, ?_⟩
    · simpa [g3] using hinv.resultsLen
    · simpa [g3] using hinv.resultsPrefix
    · have : g3.completedRounds = g.completedRounds := rfl
      simpa [this] using hinv.completedLe
    · intro _
      have : g3.completedRounds = g.completedRounds := rfl
      simpa [this] using hinv.roundSlot hround
    · have hdec3 : g3.decide = g.decide := Game.decide_set_round g r'
      change g.status = g3.decide
      rw [hdec3]
      exact hinv.statusDecided
    · simpa [hfirst3] using hinvStep

theorem gameInvariant_placeAction {g g' : Game} {square : Nat}
    (hinv : GameInvariant g) (h : placeAction g square = .ok g') :
    GameInvariant g' := by
  unfold placeAction at h
  by_cases hso : g.status.isOver = true
  · simp [hso] at h
  · by_cases hro : g.round.status.isOver = true
    · simp [hso, hro] at h
    · simp [hso, hro] at h
      have hround : g.round.status = .inProgress := by
        have hfalse : g.round.status.isOver = false := by
          cases hb : g.round.status.isOver <;> simp [hb] at hro ⊢
        exact RoundStatus.eq_inProgress_of_isOver_false hfalse
      cases hrp : g.round.place square with
      | error err => simp [hrp] at h
      | ok r' =>
        simp [hrp] at h
        cases h
        exact gameInvariant_afterPlace hinv hround hrp

theorem gameInvariant_nextRoundAction {g g' : Game}
    (hinv : GameInvariant g) (h : nextRoundAction g = .ok g') :
    GameInvariant g' := by
  unfold nextRoundAction at h
  by_cases hso : g.status.isOver = true
  · simp [hso] at h
  · by_cases hri : g.round.status = .inProgress
    · simp [hso, hri] at h
    · simp [hso, hri] at h
      have hstatusOverFalse : g.status.isOver = false := by
        cases hb : g.status.isOver <;> simp [hb] at hso ⊢
      have hstatus : g.status = .inProgress :=
        MatchStatus.eq_inProgress_of_isOver_false hstatusOverFalse
      let first : Mark := if g.completedRounds % 2 = 0 then .X else .O
      let g3 : Game := { g with round := Round.newWithFirst first }
      cases h
      change GameInvariant g3
      have hdec : g.decide = .inProgress := by
        rw [← hinv.statusDecided]
        exact hstatus
      have hrem : g.rounds - g.completedRounds ≠ 0 :=
        Game.decide_remaining_ne_zero_of_inProgress hdec
      have hlt : g.completedRounds < g.rounds := by
        have := hinv.completedLe; omega
      have hdec3 : g3.decide = .inProgress := by
        simp [g3, Game.decide_set_round, hdec]
      refine ⟨hinv.roundsRange, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [g3] using hinv.resultsLen
      · simpa [g3] using hinv.resultsPrefix
      · simpa [g3] using hinv.resultsTerminal
      · have hcomp : g3.completedRounds = g.completedRounds := rfl
        simpa [hcomp] using hinv.completedLe
      · intro _
        have hcomp : g3.completedRounds = g.completedRounds := rfl
        simpa [hcomp] using hlt
      · have hdec3' : g3.decide = g.decide :=
          Game.decide_set_round g (Round.newWithFirst first)
        rw [hdec3']
        simpa using hinv.statusDecided
      · have hfirst3 : g3.roundFirst = first := by
          have hcomp : g3.completedRounds = g.completedRounds := rfl
          have hst : g3.round.status = .inProgress := rfl
          unfold Game.roundFirst
          rw [ite_eq_left hst]
          simp [hcomp, first]
        have hfresh : RoundInvariantFrom first (Round.newWithFirst first) :=
          roundInvariant_fresh first
        rw [hfirst3]
        simpa [first] using hfresh

theorem gameInvariant_of_reachable {rounds : Nat} {g : Game}
    (h : GameReachableFromRounds rounds g) : GameInvariant g := by
  induction h with
  | fresh hvalid => exact gameInvariant_fresh hvalid
  | step hreach hstep ih =>
    rename_i g g' action
    match action with
    | Action.place square => exact gameInvariant_placeAction ih hstep
    | Action.nextRound => exact gameInvariant_nextRoundAction ih hstep
    | Action.reset =>
      simp [Game.apply] at hstep
      cases hstep
      exact gameInvariant_fresh ih.roundsRange


/-! ## High-level guarantees for reachable matches -/

theorem Game.apply_reset (g : Game) :
    g.apply .reset = .ok (Game.fromRounds g.rounds) := rfl

theorem Game.apply_place_matchOver {g : Game} {square : Nat}
    (h : g.status.isOver = true) :
    g.apply (.place square) = .error .matchOver := by
  simp [Game.apply, placeAction, h]

theorem Game.apply_nextRound_matchOver {g : Game}
    (h : g.status.isOver = true) :
    g.apply .nextRound = .error .matchOver := by
  simp [Game.apply, nextRoundAction, h]

theorem Game.apply_nextRound_roundInProgress {g : Game}
    (hso : g.status.isOver = false) (hri : g.round.status = .inProgress) :
    g.apply .nextRound = .error .roundInProgress := by
  simp [Game.apply, nextRoundAction, hso, hri]

theorem Game.apply_place_roundOver {g : Game} {square : Nat}
    (hso : g.status.isOver = false) (hro : g.round.status.isOver = true) :
    g.apply (.place square) = .error .roundOver := by
  simp [Game.apply, placeAction, hso, hro]

theorem Game.apply_place_roundError {g : Game} {square : Nat} {err : RoundReject}
    (hso : g.status.isOver = false) (hro : g.round.status.isOver = false)
    (hr : g.round.place square = .error err) :
    g.apply (.place square) = .error (rejectOfRound err) := by
  simp [Game.apply, placeAction, hso, hro, hr]

theorem Game.apply_place_ok {g : Game} {square : Nat} {r' : Round}
    (hso : g.status.isOver = false) (hro : g.round.status.isOver = false)
    (hr : g.round.place square = .ok r') :
    g.apply (.place square) = .ok (afterPlace g r') := by
  simp [Game.apply, placeAction, hso, hro, hr]

theorem Game.apply_nextRound_ok {g : Game}
    (hso : g.status.isOver = false) (hri : g.round.status ≠ .inProgress) :
    g.apply .nextRound = .ok
      { g with round :=
          Round.newWithFirst (if g.completedRounds % 2 = 0 then .X else .O) } := by
  simp [Game.apply, nextRoundAction, hso, hri]

theorem Game.resetWithRounds_valid {g : Game} {rounds : Nat}
    (h1 : 1 ≤ rounds) (h10 : rounds ≤ 10) :
    g.resetWithRounds rounds = .ok (Game.fromRounds rounds) := by
  unfold Game.resetWithRounds
  simp [h1, h10]

theorem Game.resetWithRounds_invalid {g : Game} {rounds : Nat}
    (h : ¬ validRounds rounds) :
    g.resetWithRounds rounds = .error (.roundsOutOfRange rounds) := by
  unfold Game.resetWithRounds
  unfold validRounds at h
  simp [h]

theorem Game.new?_valid {rounds : Nat} (h1 : 1 ≤ rounds) (h10 : rounds ≤ 10) :
    Game.new? rounds = .ok (Game.fromRounds rounds) := by
  unfold Game.new?
  simp [h1, h10]

theorem Game.new?_invalid {rounds : Nat} (h : ¬ validRounds rounds) :
    Game.new? rounds = .error (.roundsOutOfRange rounds) := by
  unfold Game.new?
  unfold validRounds at h
  simp [h]

theorem Game.roundFirst_of_inProgress {g : Game}
    (h : g.round.status = .inProgress) :
    g.roundFirst = if g.completedRounds % 2 = 0 then .X else .O := by
  simp [Game.roundFirst, h]

theorem Game.roundFirst_of_finished {g : Game}
    (h : g.round.status ≠ .inProgress) :
    g.roundFirst = if (g.completedRounds - 1) % 2 = 0 then .X else .O := by
  simp [Game.roundFirst, h]

theorem GameInvariant.score_played (hinv : GameInvariant g) :
    g.score.played = g.completedRounds :=
  Game.score_played_eq_completed g hinv.resultsTerminal

theorem GameInvariant.status_xWins_implies_clinched (hinv : GameInvariant g)
    (h : g.status = .xWins) :
    g.xWins > g.oWins + (g.rounds - g.completedRounds) := by
  have hdec : g.decide = .xWins := by
    rw [← hinv.statusDecided]; exact h
  exact (Game.decide_eq_xWins_iff g).mp hdec

theorem GameInvariant.status_oWins_implies_clinched (hinv : GameInvariant g)
    (h : g.status = .oWins) :
    g.oWins > g.xWins + (g.rounds - g.completedRounds) := by
  have hdec : g.decide = .oWins := by
    rw [← hinv.statusDecided]; exact h
  exact ((Game.decide_eq_oWins_iff g).mp hdec).2

theorem GameInvariant.status_draw_implies_equal_wins (hinv : GameInvariant g)
    (h : g.status = .draw) :
    g.xWins = g.oWins ∧ g.completedRounds = g.rounds := by
  have hdec : g.decide = .draw := by
    rw [← hinv.statusDecided]; exact h
  have hd := (Game.decide_eq_draw_iff g).mp hdec
  obtain ⟨hx, ho, hr⟩ := hd
  have hcomp : g.completedRounds = g.rounds := by
    have := hinv.completedLe
    omega
  have hxle : g.xWins ≤ g.oWins := by omega
  have hole : g.oWins ≤ g.xWins := by omega
  exact ⟨by omega, hcomp⟩

theorem GameInvariant.status_inProgress_implies_remaining (hinv : GameInvariant g)
    (h : g.status = .inProgress) : g.rounds - g.completedRounds ≠ 0 := by
  have hdec : g.decide = .inProgress := by
    rw [← hinv.statusDecided]; exact h
  exact Game.decide_remaining_ne_zero_of_inProgress hdec

theorem GameInvariant.remainingRounds_le (_hinv : GameInvariant g) :
    g.remainingRounds ≤ g.rounds := by
  unfold Game.remainingRounds
  by_cases h : g.status.isOver = true
  · simp [h]
  · simp [h]

theorem GameInvariant.roundNumber_le (hinv : GameInvariant g) :
    g.roundNumber ≤ g.rounds := by
  unfold Game.roundNumber
  by_cases h : (g.status.isOver || g.round.status.isOver) = true
  · simp [h]
    exact hinv.completedLe
  · have hnot : (g.status.isOver || g.round.status.isOver) = false := by
      cases hb : (g.status.isOver || g.round.status.isOver) <;> simp [hb] at h ⊢
    have hstatusNotOver : g.status.isOver = false := by
      cases hb : g.status.isOver
      · rfl
      · simp [hb] at hnot
    have hroundNotOver : g.round.status.isOver = false := by
      cases hb : g.round.status.isOver
      · rfl
      · simp [hb] at hnot
    have hstatus : g.status = .inProgress :=
      MatchStatus.eq_inProgress_of_isOver_false hstatusNotOver
    have hround : g.round.status = .inProgress :=
      RoundStatus.eq_inProgress_of_isOver_false hroundNotOver
    have hslot := hinv.roundSlot hround
    simp [hnot]
    omega

theorem GameInvariant.completed_lt_rounds_of_roundInProgress (hinv : GameInvariant g)
    (h : g.round.status = .inProgress) : g.completedRounds < g.rounds :=
  hinv.roundSlot h

theorem Game.apply_nextRound_preserves_format {g g' : Game}
    (h : g.apply .nextRound = .ok g') :
    g'.rounds = g.rounds ∧ g'.results = g.results ∧
    g'.completedRounds = g.completedRounds := by
  unfold Game.apply nextRoundAction at h
  by_cases hso : g.status.isOver = true
  · simp [hso] at h
  · by_cases hri : g.round.status = .inProgress
    · simp [hso, hri] at h
    · simp [hso, hri] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

theorem Game.apply_nextRound_opener {g g' : Game}
    (h : g.apply .nextRound = .ok g') :
    g'.round = Round.newWithFirst
      (if g.completedRounds % 2 = 0 then .X else .O) := by
  unfold Game.apply nextRoundAction at h
  by_cases hso : g.status.isOver = true
  · simp [hso] at h
  · by_cases hri : g.round.status = .inProgress
    · simp [hso, hri] at h
    · simp [hso, hri] at h
      cases h
      rfl

theorem Game.apply_place_preserves_rounds {g g' : Game} {square : Nat}
    (h : g.apply (.place square) = .ok g') :
    g'.rounds = g.rounds := by
  unfold Game.apply placeAction at h
  by_cases hso : g.status.isOver = true
  · simp [hso] at h
  · by_cases hro : g.round.status.isOver = true
    · simp [hso, hro] at h
    · simp [hso, hro] at h
      cases hrp : g.round.place square with
      | error err => simp [hrp] at h
      | ok r' =>
        simp [hrp] at h
        cases h
        unfold afterPlace
        by_cases hov : r'.status.isOver = true
        · simp [hov]
        · simp [hov]

end LdltTtt
