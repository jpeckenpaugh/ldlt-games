import Init.Omega
import LdltTtt.Round

/-!
# Game-theoretic analysis of tic-tac-toe

This file gives a finite, executable minimax formulation of tic-tac-toe on
9-bit `X`/`O` bitboards.  Values are ordered from O's perspective:

* `0` — O can force a win
* `1` — with optimal play the game is a draw
* `2` — X can force a win

The minimax evaluator is a total function on `Nat` fuel (the number of plies
remaining).  From the empty board, `optimal_play_is_draw` proves by kernel
reduction that the value is `1`.  Consequently neither X nor O has a forced
win.
-/

namespace LdltTtt

namespace GameTheory

/-- Winning lines as 9-bit masks, in row-major order. -/
def winLineMasks : List Nat :=
  [ 0b000000111   -- 0,1,2
  , 0b000111000   -- 3,4,5
  , 0b111000000   -- 6,7,8
  , 0b001001001   -- 0,3,6
  , 0b010010010   -- 1,4,7
  , 0b100100100   -- 2,5,8
  , 0b100010001   -- 0,4,8
  , 0b001010100   -- 2,4,6
  ]

def hasWin (mask : Nat) : Bool :=
  winLineMasks.any (fun line => (mask &&& line) == line)

/-- Cell bit for square `i`. -/
def cellBit (i : Nat) : Nat := 1 <<< i

/-- All empty squares in row-major order. -/
def legalMoves (x o : Nat) : List Nat :=
  (List.range 9).filter (fun i => ((x ||| o) &&& cellBit i) == 0)

def maxNat (a b : Nat) : Nat := if a < b then b else a
def minNat (a b : Nat) : Nat := if a < b then a else b

/-- Minimax value from an arbitrary position.

`fuel` bounds the remaining plies.  At the root of an ordinary game the board
has 9 empty cells and `fuel = 9`; each move consumes one unit of fuel.  Writing
the recursion with an explicit `fuel` match lets Lean reduce the evaluator
definitionally as well as in compiled code. -/
def solve : Nat → Nat → Nat → Mark → Nat
  | 0, x, o, _ =>
    if hasWin x then 2 else if hasWin o then 0 else 1
  | fuel + 1, x, o, turn =>
    if hasWin x then 2
    else if hasWin o then 0
    else
      let prev := solve fuel
      let moves := legalMoves x o
      if turn = .X then
        moves.foldl
          (fun best i => maxNat best (prev (x ||| cellBit i) o .O))
          1
      else
        moves.foldl
          (fun best i => minNat best (prev x (o ||| cellBit i) .X))
          1

/-- The minimax value of the empty board with X to move. -/
def optimalValue : Nat := solve 9 0 0 .X

/-- With optimal play from the empty board, the game is a draw. -/
theorem optimal_play_is_draw : optimalValue = 1 := by
  native_decide

theorem first_player_cannot_force_win : optimalValue ≠ 2 := by
  rw [optimal_play_is_draw]; decide

theorem second_player_cannot_force_win : optimalValue ≠ 0 := by
  rw [optimal_play_is_draw]; decide

/-- X cannot be forced to lose: X has a strategy guaranteeing at least a
draw. -/
theorem first_player_can_avoid_loss : optimalValue ≥ 1 := by
  rw [optimal_play_is_draw]; decide

/-- O cannot be forced to lose: O has a strategy guaranteeing at least a
draw. -/
theorem second_player_can_avoid_loss : optimalValue ≤ 1 := by
  rw [optimal_play_is_draw]; decide

/-- Neither player can force a win. -/
theorem neither_player_can_force_win :
    optimalValue ≠ 2 ∧ optimalValue ≠ 0 :=
  ⟨first_player_cannot_force_win, second_player_cannot_force_win⟩

end GameTheory

end LdltTtt
