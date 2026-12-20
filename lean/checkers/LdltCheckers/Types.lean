import Init.Omega

/-!
# Core types, board geometry, and evaluation for `ldlt-checkers`

This module mirrors the public constants, piece/player encodings, 32-square
board geometry, move record, difficulty metadata, and material evaluator of
`crates/ldlt-checkers/src/lib.rs`.
-/

namespace LdltCheckers

/-- Number of playable dark squares on the 8×8 English Draughts board. -/
def BOARD_SIZE : Nat := 32

/-- Draw threshold in half-moves without a capture or man advance. -/
def DRAW_RULE_HALF_MOVES : Nat := 80

/-- Capacity of Rust's fixed-size `MoveList`. -/
def MAX_LEGAL_MOVES : Nat := 48

/-- `u16::MAX` and `u32::MAX` bounds mirrored by the state invariants. -/
def U16_MAX : Nat := 65535
def U32_MAX : Nat := 4294967295

def WEIGHT_MAN : Int := 100
def WEIGHT_KING : Int := 180
def BONUS_BACK_RANK : Int := 15
def BONUS_CENTER : Int := 10
def BONUS_ADVANCED_RANK : Int := 5
def PENALTY_EDGE : Int := 8

/-- Piece codes mirror Rust's signed `i8` board cells. -/
inductive Piece
  | empty
  | redMan
  | redKing
  | blackMan
  | blackKing
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

namespace Piece

/-- Exact `i8` value stored by the Rust crate. -/
def codeI8 : Piece → Int
  | .empty => 0
  | .redMan => 1
  | .redKing => 2
  | .blackMan => -1
  | .blackKing => -2

/-- Exact `u8` byte obtained by `board[i] as u8` in Rust. -/
def byte : Piece → UInt8
  | .empty => 0
  | .redMan => 1
  | .redKing => 2
  | .blackMan => 255
  | .blackKing => 254

/-- Compact one-character symbol used in conformance state keys. -/
def symbol : Piece → Char
  | .empty => '.'
  | .redMan => 'r'
  | .redKing => 'R'
  | .blackMan => 'b'
  | .blackKing => 'B'

def isRed : Piece → Bool
  | .redMan | .redKing => true
  | _ => false

def isBlack : Piece → Bool
  | .blackMan | .blackKing => true
  | _ => false

def isKing : Piece → Bool
  | .redKing | .blackKing => true
  | _ => false

end Piece

/-- Players are encoded as `+1` (Red) and `-1` (Black) in Rust. -/
inductive Player
  | red
  | black
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

namespace Player

def opponent : Player → Player
  | .red => .black
  | .black => .red

def codeI8 : Player → Int
  | .red => 1
  | .black => -1

def byte : Player → UInt8
  | .red => 1
  | .black => 255

def symbol : Player → Char
  | .red => 'R'
  | .black => 'B'

end Player

def isPlayerPiece (piece : Piece) (player : Player) : Bool :=
  match player with
  | .red => piece.isRed
  | .black => piece.isBlack

def isOpponentPiece (piece : Piece) (player : Player) : Bool :=
  isPlayerPiece piece player.opponent

/-- Winner/status codes: `0` ongoing, `1` Red, `2` Black, `3` Draw. -/
inductive Winner
  | ongoing
  | redWins
  | blackWins
  | draw
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

namespace Winner

def code : Winner → Nat
  | .ongoing => 0
  | .redWins => 1
  | .blackWins => 2
  | .draw => 3

def symbol : Winner → String
  | .ongoing => "ongoing"
  | .redWins => "red"
  | .blackWins => "black"
  | .draw => "draw"

end Winner

/-- A total assignment of squares to pieces. -/
abbrev Board := Fin 32 → Piece

namespace Board

def empty : Board := fun _ => .empty

@[simp] def get (b : Board) (sq : Fin 32) : Piece := b sq

def set (b : Board) (sq : Fin 32) (x : Piece) : Board :=
  fun s => if s = sq then x else b s

@[simp] theorem set_self (b : Board) (sq : Fin 32) (x : Piece) :
    set b sq x sq = x := by
  simp [set]

@[simp] theorem set_of_ne (b : Board) (sq other : Fin 32) (x : Piece)
    (h : other ≠ sq) : set b sq x other = b other := by
  simp [set, h]

theorem set_set_same (b : Board) (sq : Fin 32) (x y : Piece) :
    set (set b sq x) sq y = set b sq y := by
  funext s
  by_cases h : s = sq <;> simp [set, h]

theorem set_comm (b : Board) (a c : Fin 32) (x y : Piece) (h : a ≠ c) :
    set (set b a x) c y = set (set b c y) a x := by
  funext s
  by_cases hs : s = a
  · subst s
    simp [set, h]
  · by_cases hc : s = c
    · subst s
      simp [set, hs]
    · simp [set, hs, hc]

end Board

/-! ## 32-square coordinate geometry -/

/-- Maps a 32-square index to its `(row, col)` coordinate. -/
def squareCoord (sq : Fin 32) : Nat × Nat :=
  let idx := sq.val
  let row := idx / 4
  let col := if row % 2 = 0 then (idx % 4) * 2 + 1 else (idx % 4) * 2
  (row, col)

/-- Maps any natural index (masked modulo 32, matching Rust's `index & 31`). -/
def indexToCoord (index : Nat) : Nat × Nat :=
  squareCoord ⟨index % 32, Nat.mod_lt index (by decide)⟩

theorem indexToCoord_of_lt {index : Nat} (h : index < 32) :
    indexToCoord index = squareCoord ⟨index, h⟩ := by
  unfold indexToCoord
  have hmod : index % 32 = index := Nat.mod_eq_of_lt h
  have hval : (⟨index % 32, Nat.mod_lt index (by decide)⟩ : Fin 32).val =
      (⟨index, h⟩ : Fin 32).val := hmod
  unfold squareCoord
  simp [hmod]

def squareRow (sq : Fin 32) : Nat := (squareCoord sq).1

def squareCol (sq : Fin 32) : Nat := (squareCoord sq).2

/-- Maps an 8×8 dark-square coordinate to a 32-square index, or `none`. -/
def coordToIndex (row col : Nat) : Option (Fin 32) :=
  if h : row < 8 ∧ col < 8 ∧ (row + col) % 2 = 1 then
    some ⟨row * 4 + col / 2, by omega⟩
  else
    none

/-- Coordinates are dark squares within the 8×8 grid. -/
def isDarkSquare (row col : Nat) : Bool :=
  row < 8 && col < 8 && (row + col) % 2 == 1

def isCenterSquare (sq : Fin 32) : Bool :=
  match sq.val with
  | 9 | 10 | 13 | 14 | 17 | 18 | 21 | 22 => true
  | _ => false

def isEdgeSquare (sq : Fin 32) : Bool :=
  let col := squareCol sq
  col == 0 || col == 7

def indexToNotation (index : Nat) : Nat :=
  index % 32 + 1

def notationToIndex (n : Nat) : Option (Fin 32) :=
  if h : n ≥ 1 ∧ n ≤ 32 then
    some ⟨n - 1, by omega⟩
  else
    none

/-! ## Directions and move records -/

/-- The four diagonal directions in the exact order emitted by Rust:
up-left, up-right, down-left, down-right. -/
inductive Dir
  | ul
  | ur
  | dl
  | dr
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

namespace Dir

/-- Row delta `-1` for up, `+1` for down. -/
def rowDelta : Dir → Int
  | .ul | .ur => -1
  | .dl | .dr => 1

/-- Column delta `-1` for left, `+1` for right. -/
def colDelta : Dir → Int
  | .ul | .dl => -1
  | .ur | .dr => 1

def name : Dir → String
  | .ul => "ul"
  | .ur => "ur"
  | .dl => "dl"
  | .dr => "dr"

end Dir

def allDirs : List Dir := [.ul, .ur, .dl, .dr]

/-- Whether `piece` is allowed to travel in direction `d` on a one-hop or
two-square move. Men are directional; kings move both ways. -/
def allowedDir (piece : Piece) (d : Dir) : Bool :=
  match piece, d with
  | .redMan, .ul => true
  | .redMan, .ur => true
  | .blackMan, .dl => true
  | .blackMan, .dr => true
  | .redKing, _ => true
  | .blackKing, _ => true
  | _, _ => false

/-- Convert in-grid integer coordinates to a dark-square index. -/
def darkIndexAt (row col : Int) : Option (Fin 32) :=
  if 0 ≤ row ∧ row < 8 ∧ 0 ≤ col ∧ col < 8 then
    coordToIndex row.toNat col.toNat
  else
    none

/-- Destination of a one-square step from `sq` in direction `d`. -/
def stepCoord (sq : Fin 32) (d : Dir) : Option (Fin 32) :=
  let (r, c) := squareCoord sq
  darkIndexAt (Int.ofNat r + d.rowDelta) (Int.ofNat c + d.colDelta)

/-- `(captured, destination)` of a two-square jump from `sq` in direction
`d`, or `none` if either square leaves the board. -/
def jumpCoord (sq : Fin 32) (d : Dir) : Option (Fin 32 × Fin 32) :=
  let (r, c) := squareCoord sq
  let r1 := Int.ofNat r + d.rowDelta
  let c1 := Int.ofNat c + d.colDelta
  let r2 := Int.ofNat r + 2 * d.rowDelta
  let c2 := Int.ofNat c + 2 * d.colDelta
  match darkIndexAt r1 c1, darkIndexAt r2 c2 with
  | some cap, some to => some (cap, to)
  | _, _ => none

/-- A move record mirrors `CheckersMove`. `captured = none` stands for the
Rust sentinel `0xFF` on non-jumps. -/
structure Move where
  fromSq : Fin 32
  toSq : Fin 32
  isJump : Bool
  captured : Option (Fin 32)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

namespace Move

def capturedByte (m : Move) : Nat :=
  match m.captured with
  | some sq => sq.val
  | none => 255

def toNotation (sq : Fin 32) : Nat := sq.val + 1

def label (m : Move) : String :=
  match m.captured with
  | some c => s!"{m.fromSq.val}x{c.val}>{m.toSq.val}"
  | none => s!"{m.fromSq.val}>{m.toSq.val}"

end Move

/-! ## Difficulty metadata (search policy lives in Rust; metadata is mirrored) -/

inductive Difficulty
  | easy
  | medium
  | hard
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

namespace Difficulty

def fromI32 (v : Int) : Difficulty :=
  match v with
  | 0 => .easy
  | 2 => .hard
  | _ => .medium

def next : Difficulty → Difficulty
  | .easy => .medium
  | .medium => .hard
  | .hard => .easy

def depth : Difficulty → Nat
  | .easy => 2
  | .medium => 4
  | .hard => 6

def quiescence : Difficulty → Bool
  | .hard => true
  | _ => false

def maxQPly : Difficulty → Nat
  | _ => 2

def name : Difficulty → String
  | .easy => "easy"
  | .medium => "medium"
  | .hard => "hard"

def label : Difficulty → String
  | .easy => "AI: Easy (2-Ply)"
  | .medium => "AI: Medium (4-Ply)"
  | .hard => "AI: Hard (6-Ply)"

end Difficulty

/-! ## Material evaluation (matches `evaluate_board`) -/

def redContribution (piece : Piece) (sq : Fin 32) : Int :=
  let row := squareRow sq
  let center := isCenterSquare sq
  let edge := isEdgeSquare sq
  match piece with
  | .redMan =>
      WEIGHT_MAN
      + (if row == 7 then BONUS_BACK_RANK else 0)
      + Int.ofNat (7 - row) * BONUS_ADVANCED_RANK
      + (if center then BONUS_CENTER else 0)
      - (if edge then PENALTY_EDGE else 0)
  | .redKing =>
      WEIGHT_KING + (if center then BONUS_CENTER else 0)
  | _ => 0

def blackContribution (piece : Piece) (sq : Fin 32) : Int :=
  let row := squareRow sq
  let center := isCenterSquare sq
  let edge := isEdgeSquare sq
  match piece with
  | .blackMan =>
      WEIGHT_MAN
      + (if row == 0 then BONUS_BACK_RANK else 0)
      + Int.ofNat row * BONUS_ADVANCED_RANK
      + (if center then BONUS_CENTER else 0)
      - (if edge then PENALTY_EDGE else 0)
  | .blackKing =>
      WEIGHT_KING + (if center then BONUS_CENTER else 0)
  | _ => 0

def evaluateBoard (board : Board) (player : Player) : Int :=
  let redScore := (List.finRange 32).foldl
    (fun acc sq => acc + redContribution (board sq) sq) 0
  let blackScore := (List.finRange 32).foldl
    (fun acc sq => acc + blackContribution (board sq) sq) 0
  match player with
  | .red => redScore - blackScore
  | .black => blackScore - redScore

end LdltCheckers
