import Init.Omega

/-!
# Formal model of `ldlt_ttt::round`

This file mirrors the one-round state machine in `crates/ldlt-ttt/src/round.rs`.
The model keeps the stored fields of the Rust `Round` (`board`, `turn`,
`status`, `ply`, `winning_line`) and gives `place` the same rejection order:
round over, out of range, occupied.

We define an inductive reachability invariant and prove that construction and
every accepted placement preserve it.
-/

namespace LdltTtt

inductive Mark where
  | X
  | O
  deriving DecidableEq, Repr, Inhabited

namespace Mark

def other : Mark → Mark
  | X => O
  | O => X

def code : Mark → Nat
  | X => 1
  | O => 2

def asChar : Mark → Char
  | X => 'X'
  | O => 'O'

@[simp] theorem other_X : other X = O := rfl
@[simp] theorem other_O : other O = X := rfl
@[simp] theorem other_other (m : Mark) : other (other m) = m := by cases m <;> rfl
theorem other_ne (m : Mark) : other m ≠ m := by cases m <;> decide

end Mark

inductive RoundStatus where
  | inProgress
  | xWins
  | oWins
  | draw
  deriving DecidableEq, Repr, Inhabited

namespace RoundStatus

def isOver : RoundStatus → Bool
  | inProgress => false
  | xWins => true
  | oWins => true
  | draw => true

def asString : RoundStatus → String
  | inProgress => "in_progress"
  | xWins => "x_wins"
  | oWins => "o_wins"
  | draw => "draw"

@[simp] theorem isOver_inProgress : isOver inProgress = false := rfl
@[simp] theorem isOver_xWins : isOver xWins = true := rfl
@[simp] theorem isOver_oWins : isOver oWins = true := rfl
@[simp] theorem isOver_draw : isOver draw = true := rfl

theorem eq_inProgress_of_isOver_false {s : RoundStatus} (h : s.isOver = false) :
    s = inProgress := by
  cases s <;> simp [isOver] at h ⊢

end RoundStatus

/-- Round status resulting from a win by `m`. -/
def winnerStatus : Mark → RoundStatus
  | .X => .xWins
  | .O => .oWins

theorem winnerStatus_ne_inProgress (m : Mark) : winnerStatus m ≠ .inProgress := by
  cases m <;> decide

inductive RoundReject where
  | roundOver
  | outOfRange
  | occupied
  deriving DecidableEq, Repr, Inhabited

namespace RoundReject

def asString : RoundReject → String
  | roundOver => "round_over"
  | outOfRange => "out_of_range"
  | occupied => "occupied"

end RoundReject

structure WinLine where
  a : Fin 9
  b : Fin 9
  c : Fin 9
  deriving DecidableEq, Repr, Inhabited

private def f0 : Fin 9 := ⟨0, by decide⟩
private def f1 : Fin 9 := ⟨1, by decide⟩
private def f2 : Fin 9 := ⟨2, by decide⟩
private def f3 : Fin 9 := ⟨3, by decide⟩
private def f4 : Fin 9 := ⟨4, by decide⟩
private def f5 : Fin 9 := ⟨5, by decide⟩
private def f6 : Fin 9 := ⟨6, by decide⟩
private def f7 : Fin 9 := ⟨7, by decide⟩
private def f8 : Fin 9 := ⟨8, by decide⟩

theorem fin9_cases (x : Fin 9) :
    x = f0 ∨ x = f1 ∨ x = f2 ∨ x = f3 ∨ x = f4 ∨
    x = f5 ∨ x = f6 ∨ x = f7 ∨ x = f8 := by
  have h : x.val < 9 := x.isLt
  have h' : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨
      x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 := by omega
  rcases h' with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Or.inl (Fin.ext h1))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h6)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h7))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h8))))))))

/-- The eight winning lines in the same order as `WIN_LINES` in Rust. -/
def winLines : List WinLine :=
  [ { a := f0, b := f1, c := f2 }
  , { a := f3, b := f4, c := f5 }
  , { a := f6, b := f7, c := f8 }
  , { a := f0, b := f3, c := f6 }
  , { a := f1, b := f4, c := f7 }
  , { a := f2, b := f5, c := f8 }
  , { a := f0, b := f4, c := f8 }
  , { a := f2, b := f4, c := f6 }
  ]

def lineWins (board : Fin 9 → Option Mark) (m : Mark) (line : WinLine) : Bool :=
  board line.a == some m && board line.b == some m && board line.c == some m

/-- First winning line for `m`, matching Rust's `WIN_LINES.into_iter().find(...)`. -/
def findWin (board : Fin 9 → Option Mark) (m : Mark) : Option WinLine :=
  winLines.find? (lineWins board m)

theorem findWin_some_mem {board : Fin 9 → Option Mark} {m : Mark} {line : WinLine}
    (h : findWin board m = some line) :
    line ∈ winLines ∧ lineWins board m line = true := by
  unfold findWin at h
  exact ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem findWin_none_iff {board : Fin 9 → Option Mark} {m : Mark} :
    findWin board m = none ↔ ∀ line ∈ winLines, lineWins board m line = false := by
  unfold findWin
  constructor
  · intro h line hline
    have := List.find?_eq_none.mp h line hline
    simpa using this
  · intro h
    apply List.find?_eq_none.mpr
    intro line hline
    have := h line hline
    simpa using this

theorem lineWins_update_other {board : Fin 9 → Option Mark} {sq : Fin 9}
    {m n : Mark} (hmn : m ≠ n) {line : WinLine}
    (h : lineWins (fun i => if i = sq then some m else board i) n line = true) :
    lineWins board n line = true := by
  unfold lineWins at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  have notSq : line.a ≠ sq ∧ line.b ≠ sq ∧ line.c ≠ sq := by
    constructor
    · intro hs
      subst hs
      simp at ha
      exact hmn ha
    constructor
    · intro hs
      subst hs
      simp at hb
      exact hmn hb
    · intro hs
      subst hs
      simp at hc
      exact hmn hc
  simp only [notSq.1, ite_false] at ha
  simp only [notSq.2.1, ite_false] at hb
  simp only [notSq.2.2, ite_false] at hc
  simp [ha, hb, hc]

theorem findWin_update_other_none {board : Fin 9 → Option Mark} {sq : Fin 9}
    {m n : Mark} (hmn : m ≠ n) (h : findWin board n = none) :
    findWin (fun i => if i = sq then some m else board i) n = none := by
  rw [findWin_none_iff] at h ⊢
  intro line hline
  cases hw : lineWins (fun i => if i = sq then some m else board i) n line with
  | false => rfl
  | true =>
    have hold := lineWins_update_other hmn hw
    have := h line hline
    rw [this] at hold
    cases hold

/-- Number of squares marked `m`, expanded over the nine squares. -/
def countMark (board : Fin 9 → Option Mark) (m : Mark) : Nat :=
  (if board f0 = some m then 1 else 0) +
  (if board f1 = some m then 1 else 0) +
  (if board f2 = some m then 1 else 0) +
  (if board f3 = some m then 1 else 0) +
  (if board f4 = some m then 1 else 0) +
  (if board f5 = some m then 1 else 0) +
  (if board f6 = some m then 1 else 0) +
  (if board f7 = some m then 1 else 0) +
  (if board f8 = some m then 1 else 0)

def setCell (board : Fin 9 → Option Mark) (sq : Fin 9) (value : Option Mark) :
    Fin 9 → Option Mark :=
  fun i => if i = sq then value else board i

theorem countMark_setCell_same {board : Fin 9 → Option Mark} {sq : Fin 9} {m : Mark}
    (h : board sq = none) :
    countMark (setCell board sq (some m)) m = countMark board m + 1 := by
  rcases fin9_cases sq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [countMark, setCell, h] <;> omega

theorem countMark_setCell_other {board : Fin 9 → Option Mark} {sq : Fin 9} {m n : Mark}
    (h : board sq = none) (hmn : m ≠ n) :
    countMark (setCell board sq (some m)) n = countMark board n := by
  rcases fin9_cases sq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [countMark, setCell, h, hmn]

/-- One deterministic tic-tac-toe round, mirroring the stored fields in Rust. -/
structure Round where
  board : Fin 9 → Option Mark
  turn : Mark
  status : RoundStatus
  ply : Nat
  winningLine : Option WinLine

def emptyBoard : Fin 9 → Option Mark := fun _ => none

def Round.newWithFirst (first : Mark) : Round :=
  { board := emptyBoard
    turn := first
    status := .inProgress
    ply := 0
    winningLine := none }

def Round.new : Round :=
  Round.newWithFirst .X

/-- The only mutator. The check order matches the Rust implementation exactly. -/
def Round.place (r : Round) (square : Nat) : Except RoundReject Round :=
  if r.status.isOver then
    .error .roundOver
  else if h : square < 9 then
    let sq : Fin 9 := ⟨square, h⟩
    match r.board sq with
    | some _ => .error .occupied
    | none =>
      let board' := setCell r.board sq (some r.turn)
      let ply' := r.ply + 1
      match findWin board' r.turn with
      | some line =>
        .ok { board := board'
              turn := r.turn
              status := winnerStatus r.turn
              ply := ply'
              winningLine := some line }
      | none =>
        if ply' = 9 then
          .ok { board := board'
                turn := r.turn
                status := .draw
                ply := ply'
                winningLine := none }
        else
          .ok { board := board'
                turn := r.turn.other
                status := .inProgress
                ply := ply'
                winningLine := none }
  else
    .error .outOfRange

def Round.isLegal (r : Round) (square : Nat) : Bool :=
  if h : square < 9 then
    let sq : Fin 9 := ⟨square, h⟩
    !r.status.isOver && (r.board sq).isNone
  else
    false

/-- Bit `i` is set iff square `i` is legal, mirroring `Round::legal_mask`. -/
def Round.legalMask (r : Round) : Nat :=
  (if r.isLegal 0 then 1 <<< 0 else 0) |||
  (if r.isLegal 1 then 1 <<< 1 else 0) |||
  (if r.isLegal 2 then 1 <<< 2 else 0) |||
  (if r.isLegal 3 then 1 <<< 3 else 0) |||
  (if r.isLegal 4 then 1 <<< 4 else 0) |||
  (if r.isLegal 5 then 1 <<< 5 else 0) |||
  (if r.isLegal 6 then 1 <<< 6 else 0) |||
  (if r.isLegal 7 then 1 <<< 7 else 0) |||
  (if r.isLegal 8 then 1 <<< 8 else 0)

/-! ## Reachability invariants for a round -/

/-- Stored status agrees with the board and the stored winning line. -/
def statusConsistent (r : Round) : Prop :=
  match r.status with
  | .inProgress =>
      r.winningLine = none ∧
      findWin r.board .X = none ∧
      findWin r.board .O = none ∧
      r.ply < 9
  | .xWins =>
      r.winningLine.isSome ∧
      findWin r.board .X = r.winningLine ∧
      findWin r.board .O = none
  | .oWins =>
      r.winningLine.isSome ∧
      findWin r.board .O = r.winningLine ∧
      findWin r.board .X = none
  | .draw =>
      r.winningLine = none ∧
      findWin r.board .X = none ∧
      findWin r.board .O = none ∧
      r.ply = 9

/-- Invariant relative to the mark that opened the round.

`first` is a ghost parameter: Rust does not store it in `Round`, but `Game`
knows it from the round parity. Keeping it explicit lets the proof cover both
`Round::new()` (X opens) and `Round::new_with_first(O)`. -/
structure RoundInvariantFrom (first : Mark) (r : Round) : Prop where
  plyLe : r.ply ≤ 9
  countSum : countMark r.board .X + countMark r.board .O = r.ply
  countDiff :
    (r.ply % 2 = 0 ∧ countMark r.board .X = countMark r.board .O) ∨
    (r.ply % 2 = 1 ∧
      ((first = .X ∧ countMark r.board .X = countMark r.board .O + 1) ∨
       (first = .O ∧ countMark r.board .O = countMark r.board .X + 1)))
  turnInProgress :
    r.status = .inProgress →
      r.turn = if r.ply % 2 = 0 then first else first.other
  turnFinished :
    r.status ≠ .inProgress →
      r.turn = if r.ply % 2 = 1 then first else first.other
  statusOk : statusConsistent r

/-- Every round state reachable from a fresh round opened by `first`. -/
inductive RoundReachableFrom (first : Mark) : Round → Prop where
  | fresh : RoundReachableFrom first (Round.newWithFirst first)
  | step {r r' : Round} {square : Nat} :
      RoundReachableFrom first r →
      r.place square = .ok r' →
      RoundReachableFrom first r'

theorem countMark_empty (m : Mark) : countMark emptyBoard m = 0 := by
  simp [countMark, emptyBoard]

theorem roundInvariant_fresh (first : Mark) :
    RoundInvariantFrom first (Round.newWithFirst first) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Round.newWithFirst]
  · simp [Round.newWithFirst, countMark_empty]
  · left
    constructor
    · rfl
    · simp [Round.newWithFirst, countMark_empty]
  · intro _
    simp [Round.newWithFirst]
  · intro h
    simp [Round.newWithFirst] at h
  · simp [statusConsistent, Round.newWithFirst, findWin, winLines, lineWins, emptyBoard]

/-- Preconditions extracted from an accepted placement. -/
theorem place_ok_conditions {r r' : Round} {square : Nat}
    (h : r.place square = .ok r') :
    r.status = .inProgress ∧
    ∃ hlt : square < 9, r.board ⟨square, hlt⟩ = none := by
  unfold Round.place at h
  split at h
  · cases h
  · rename_i hsNotOver
    split at h
    · rename_i hlt
      refine ⟨?_, ⟨hlt, ?_⟩⟩
      · have hstatus : r.status.isOver = false := by simpa using hsNotOver
        exact RoundStatus.eq_inProgress_of_isOver_false hstatus
      · cases hcell : r.board ⟨square, hlt⟩ with
        | some _ => simp [hcell] at h
        | none => rfl
    · cases h

/-- The result expression of an accepted placement, with all guard proofs
discharged. -/
theorem place_ok_eq {r : Round} {square : Nat}
    (hstatus : r.status = .inProgress) (hlt : square < 9)
    (hempty : r.board ⟨square, hlt⟩ = none) :
    r.place square =
      (let sq : Fin 9 := ⟨square, hlt⟩
       let board' := setCell r.board sq (some r.turn)
       let ply' := r.ply + 1
       match findWin board' r.turn with
       | some line =>
         .ok { board := board'
               turn := r.turn
               status := winnerStatus r.turn
               ply := ply'
               winningLine := some line }
       | none =>
         if ply' = 9 then
           .ok { board := board'
                 turn := r.turn
                 status := .draw
                 ply := ply'
                 winningLine := none }
         else
           .ok { board := board'
                 turn := r.turn.other
                 status := .inProgress
                 ply := ply'
                 winningLine := none }) := by
  unfold Round.place
  simp [hstatus, RoundStatus.isOver, hlt, hempty]

/-- Count invariants are preserved by an accepted placement. -/
theorem countInv_step {first : Mark} {r : Round} {sq : Fin 9}
    (hinv : RoundInvariantFrom first r)
    (hstatus : r.status = .inProgress)
    (hempty : r.board sq = none) :
    let board' := setCell r.board sq (some r.turn)
    let ply' := r.ply + 1
    countMark board' .X + countMark board' .O = ply' ∧
    ((ply' % 2 = 0 ∧ countMark board' .X = countMark board' .O) ∨
     (ply' % 2 = 1 ∧
       ((first = .X ∧ countMark board' .X = countMark board' .O + 1) ∨
        (first = .O ∧ countMark board' .O = countMark board' .X + 1)))) := by
  have hcx := countMark_setCell_same (board := r.board) (sq := sq) (m := r.turn) hempty
  have hco := countMark_setCell_other (board := r.board) (sq := sq) (m := r.turn)
    (n := r.turn.other) hempty (Mark.other_ne r.turn).symm
  have hturn := hinv.turnInProgress hstatus
  have hsum := hinv.countSum
  have hdiff := hinv.countDiff
  rcases hdiff with ⟨hp, hEq⟩ | ⟨hp, hEq⟩
  · have hp1 : (r.ply + 1) % 2 = 1 := by omega
    cases hf : first <;> cases ht : r.turn <;>
      simp [hf, ht, hp, hp1, Mark.other] at hturn hcx hco hsum hEq ⊢ <;>
      omega
  · have hp1 : (r.ply + 1) % 2 = 0 := by omega
    cases hf : first <;> cases ht : r.turn <;>
      simp [hf, ht, hp, hp1, Mark.other] at hturn hcx hco hsum hEq ⊢ <;>
      omega

/-- Turn invariant for continuing play after a placement. -/
theorem turn_next_inProgress {first : Mark} {r : Round}
    (hturn : r.turn = if r.ply % 2 = 0 then first else first.other) :
    r.turn.other = if (r.ply + 1) % 2 = 0 then first else first.other := by
  rcases Nat.mod_two_eq_zero_or_one r.ply with hp | hp
  · have hp1 : (r.ply + 1) % 2 = 1 := by omega
    cases hf : first <;> cases ht : r.turn <;>
      simp [hf, ht, hp, hp1] at hturn ⊢
  · have hp1 : (r.ply + 1) % 2 = 0 := by omega
    cases hf : first <;> cases ht : r.turn <;>
      simp [hf, ht, hp, hp1, Mark.other] at hturn ⊢

/-- Turn invariant for a terminal result, where the last mover stays in `turn`. -/
theorem turn_next_finished {first : Mark} {r : Round}
    (hturn : r.turn = if r.ply % 2 = 0 then first else first.other) :
    r.turn = if (r.ply + 1) % 2 = 1 then first else first.other := by
  rcases Nat.mod_two_eq_zero_or_one r.ply with hp | hp
  · have hp1 : (r.ply + 1) % 2 = 1 := by omega
    cases hf : first <;> cases ht : r.turn <;>
      simp [hf, ht, hp, hp1] at hturn ⊢
  · have hp1 : (r.ply + 1) % 2 = 0 := by omega
    cases hf : first <;> cases ht : r.turn <;>
      simp [hf, ht, hp, hp1, Mark.other] at hturn ⊢

/-- Winning status consistency helper. -/
theorem statusConsistent_win {board' : Fin 9 → Option Mark} {turn : Mark}
    {ply' : Nat} {line : WinLine}
    (hline : findWin board' turn = some line)
    (hother : findWin board' turn.other = none) :
    statusConsistent
      { board := board'
        turn := turn
        status := winnerStatus turn
        ply := ply'
        winningLine := some line } := by
  cases turn with
  | X =>
    simp only [Mark.other_X] at hother
    simp [statusConsistent, winnerStatus, hline, hother]
  | O =>
    simp only [Mark.other_O] at hother
    simp [statusConsistent, winnerStatus, hline, hother]

/-- Non-winning status consistency helper for an in-progress state. -/
theorem statusConsistent_inProgress {board' : Fin 9 → Option Mark} {turn : Mark}
    {ply' : Nat} (hply : ply' < 9)
    (hnoTurn : findWin board' turn = none)
    (hother : findWin board' turn.other = none) :
    statusConsistent
      { board := board'
        turn := turn.other
        status := .inProgress
        ply := ply'
        winningLine := none } := by
  cases turn with
  | X =>
    simp only [Mark.other_X] at hother
    simp [statusConsistent, hnoTurn, hother, hply]
  | O =>
    simp only [Mark.other_O] at hother
    simp [statusConsistent, hnoTurn, hother, hply]

/-- Non-winning status consistency helper for a draw. -/
theorem statusConsistent_draw {board' : Fin 9 → Option Mark} {turn : Mark}
    {ply' : Nat} (hply : ply' = 9)
    (hnoTurn : findWin board' turn = none)
    (hother : findWin board' turn.other = none) :
    statusConsistent
      { board := board'
        turn := turn
        status := .draw
        ply := ply'
        winningLine := none } := by
  cases turn with
  | X =>
    simp only [Mark.other_X] at hother
    simp [statusConsistent, hnoTurn, hother, hply]
  | O =>
    simp only [Mark.other_O] at hother
    simp [statusConsistent, hnoTurn, hother, hply]

/-- Every accepted move preserves the round invariant. -/
theorem roundInvariant_step {first : Mark} {r r' : Round} {square : Nat}
    (hinv : RoundInvariantFrom first r)
    (h : r.place square = .ok r') :
    RoundInvariantFrom first r' := by
  obtain ⟨hstatus, hlt, hempty⟩ := place_ok_conditions h
  let sq : Fin 9 := ⟨square, hlt⟩
  have hcx := countMark_setCell_same (board := r.board) (sq := sq) (m := r.turn) hempty
  have hco := countMark_setCell_other (board := r.board) (sq := sq) (m := r.turn)
    (n := r.turn.other) hempty (Mark.other_ne r.turn).symm
  have hturn := hinv.turnInProgress hstatus
  have hsOld := hinv.statusOk
  simp [statusConsistent, hstatus] at hsOld
  have hnoX : findWin r.board .X = none := hsOld.2.1
  have hnoO : findWin r.board .O = none := hsOld.2.2.1
  have hplylt : r.ply < 9 := hsOld.2.2.2
  have hotherNone :
      findWin (setCell r.board sq (some r.turn)) r.turn.other = none := by
    apply findWin_update_other_none (m := r.turn) (n := r.turn.other) (sq := sq)
    · exact (Mark.other_ne r.turn).symm
    · cases r.turn <;> simp [hnoX, hnoO]
  have hplace := place_ok_eq (r := r) (square := square) hstatus hlt hempty
  rw [hplace] at h
  dsimp only at h
  have hcount := countInv_step hinv hstatus hempty
  dsimp only at hcount
  have hcountSum := hcount.1
  have hcountDiff := hcount.2
  split at h
  · -- winning line
    rename_i line hline
    cases h
    have hturnFin := turn_next_finished (first := first) (r := r) hturn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show r.ply + 1 ≤ 9; omega
    · simpa using hcountSum
    · simpa using hcountDiff
    · intro hcon; exact absurd hcon (winnerStatus_ne_inProgress r.turn)
    · intro _
      simpa using hturnFin
    · exact statusConsistent_win (board' := setCell r.board sq (some r.turn))
        (turn := r.turn) (ply' := r.ply + 1) (line := line) hline hotherNone
  · -- no winning line
    rename_i hnotwin
    split at h
    · -- draw: ply' = 9
      rename_i hp9
      cases h
      have hturnFin := turn_next_finished (first := first) (r := r) hturn
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show r.ply + 1 ≤ 9; omega
      · simpa using hcountSum
      · simpa using hcountDiff
      · intro hcon; cases hcon
      · intro _
        simpa using hturnFin
      · exact statusConsistent_draw (board' := setCell r.board sq (some r.turn))
          (turn := r.turn) (ply' := r.ply + 1) (by exact hp9) hnotwin hotherNone
    · -- continue: status in progress
      rename_i hpnot9
      cases h
      have hturnNext := turn_next_inProgress (first := first) (r := r) hturn
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show r.ply + 1 ≤ 9; omega
      · simpa using hcountSum
      · simpa using hcountDiff
      · intro _
        simpa using hturnNext
      · intro hcon; exact absurd rfl hcon
      · exact statusConsistent_inProgress (board' := setCell r.board sq (some r.turn))
          (turn := r.turn) (ply' := r.ply + 1) (by omega) hnotwin hotherNone

theorem roundInvariant_of_reachable {first : Mark} {r : Round}
    (h : RoundReachableFrom first r) : RoundInvariantFrom first r := by
  induction h with
  | fresh => exact roundInvariant_fresh _
  | step _ hstep ih => exact roundInvariant_step ih hstep

/-- Exact rejection reasons, mirroring the check order in `Round::place`. -/
theorem Round.place_roundOver {r : Round} {square : Nat}
    (h : r.status.isOver = true) :
    r.place square = .error .roundOver := by
  unfold Round.place
  simp [h]

theorem Round.place_outOfRange {r : Round} {square : Nat}
    (hstatus : r.status.isOver = false) (h : ¬ square < 9) :
    r.place square = .error .outOfRange := by
  unfold Round.place
  simp [hstatus, h]

theorem Round.place_occupied {r : Round} {square : Nat} {m : Mark}
    (hstatus : r.status.isOver = false) (hlt : square < 9)
    (hcell : r.board ⟨square, hlt⟩ = some m) :
    r.place square = .error .occupied := by
  unfold Round.place
  simp [hstatus, hlt, hcell]

/-- A rejected placement never returns an accepted state. -/
theorem place_error_ne_ok {r : Round} {square : Nat} {err : RoundReject}
    (h : r.place square = .error err) :
    r.place square ≠ .ok r := by
  rw [h]
  intro h'
  cases h'

/-- `isLegal` agrees with the preconditions of `place`. -/
theorem isLegal_iff {r : Round} {square : Nat} :
    r.isLegal square = true ↔
      r.status = .inProgress ∧ ∃ hlt : square < 9, r.board ⟨square, hlt⟩ = none := by
  unfold Round.isLegal
  split
  · rename_i hlt
    constructor
    · intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hstatusBool, hcell⟩ := h
      have hstatus : r.status = .inProgress :=
        RoundStatus.eq_inProgress_of_isOver_false hstatusBool
      exact ⟨hstatus, hlt, by simpa using hcell⟩
    · rintro ⟨hstatus, _, hcell⟩
      simp [hstatus, RoundStatus.isOver, hcell]
  · constructor
    · intro h; cases h
    · rintro ⟨_, hlt, _⟩
      exact absurd hlt (by assumption)

end LdltTtt
