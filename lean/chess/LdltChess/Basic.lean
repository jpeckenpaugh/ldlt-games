import Std
import Init.Omega

/-!
# Basic types for the `ldlt-chess` model

This module mirrors the public value types in
`crates/ldlt-chess/src/lib.rs` using typed squares, pieces, and parsed
castling rights.  The byte-level encoding used by `state_hash` and the
conformance oracle lives in `LdltChess.Wire`.
-/

namespace LdltChess

/-- A board square, numbered rank * 8 + file with file/rank in `0..7`. -/
abbrev Square := Fin 64

def squareFile (sq : Square) : Nat := sq.val % 8
def squareRank (sq : Square) : Nat := sq.val / 8

/-- Convert possibly-negative file/rank coordinates to a square. -/
def intCoordToSquare (f r : Int) : Option Square :=
  if hf0 : 0 ≤ f then
    if hf7 : f < 8 then
      if hr0 : 0 ≤ r then
        if hr7 : r < 8 then
          some ⟨r.toNat * 8 + f.toNat, by
            have hfn : f.toNat < 8 := by
              have h := Int.toNat_of_nonneg hf0
              omega
            have hrn : r.toNat < 8 := by
              have h := Int.toNat_of_nonneg hr0
              omega
            omega⟩
        else none
      else none
    else none
  else none

/-- Convert natural file/rank coordinates to a square (Rust `coord_to_square`). -/
def coordToSquare (f r : Nat) : Option Square :=
  intCoordToSquare (Int.ofNat f) (Int.ofNat r)

theorem coordToSquare_eq_intCoordToSquare (f r : Nat) :
    coordToSquare f r = intCoordToSquare (Int.ofNat f) (Int.ofNat r) := rfl

theorem intCoordToSquare_eq_some_iff (f r : Int) (sq : Square) :
    intCoordToSquare f r = some sq ↔
      0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8 ∧
      sq.val = r.toNat * 8 + f.toNat := by
  unfold intCoordToSquare
  by_cases hf0 : 0 ≤ f
  · by_cases hf7 : f < 8
    · by_cases hr0 : 0 ≤ r
      · by_cases hr7 : r < 8
        · simp only [dite_eq_left hf0, dite_eq_left hf7, dite_eq_left hr0, dite_eq_left hr7]
          constructor
          · intro h
            injection h with h
            rw [← h]
            refine ⟨hf0, hf7, hr0, hr7, ?_⟩
            simp
          · rintro ⟨h1, h2, h3, h4, h5⟩
            apply congrArg some
            apply Fin.ext
            simp [h5]
        · simp [hf0, hf7, hr0, hr7]
      · simp [hf0, hf7, hr0]
    · simp [hf0, hf7]
  · simp [hf0]

theorem intCoordToSquare_some_bounds {f r : Int} {sq : Square}
    (h : intCoordToSquare f r = some sq) :
    0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8 := by
  have h' := (intCoordToSquare_eq_some_iff f r sq).mp h
  exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

theorem intCoordToSquare_some_val {f r : Int} {sq : Square}
    (h : intCoordToSquare f r = some sq) :
    sq.val = r.toNat * 8 + f.toNat := by
  have h' := (intCoordToSquare_eq_some_iff f r sq).mp h
  exact h'.2.2.2.2

theorem intCoordToSquare_some_file {f r : Int} {sq : Square}
    (h : intCoordToSquare f r = some sq) :
    squareFile sq = f.toNat := by
  unfold squareFile
  rw [intCoordToSquare_some_val h]
  have hb := intCoordToSquare_some_bounds h
  have hfn : f.toNat < 8 := by
    have h := Int.toNat_of_nonneg hb.1
    omega
  omega

theorem intCoordToSquare_some_rank {f r : Int} {sq : Square}
    (h : intCoordToSquare f r = some sq) :
    squareRank sq = r.toNat := by
  unfold squareRank
  rw [intCoordToSquare_some_val h]
  have hb := intCoordToSquare_some_bounds h
  have hfn : f.toNat < 8 := by
    have h := Int.toNat_of_nonneg hb.1
    omega
  omega

inductive Color where
  | white
  | black
  deriving DecidableEq, BEq, Repr, Inhabited

instance : LawfulBEq Color where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

@[simp] theorem color_beq_white_white : (Color.white == Color.white) = true := by decide
@[simp] theorem color_beq_white_black : (Color.white == Color.black) = false := by decide
@[simp] theorem color_beq_black_white : (Color.black == Color.white) = false := by decide
@[simp] theorem color_beq_black_black : (Color.black == Color.black) = true := by decide

namespace Color

def opponent : Color → Color
  | .white => .black
  | .black => .white

def toByte : Color → UInt8
  | .white => 8
  | .black => 16

theorem opponent_opponent (c : Color) : c.opponent.opponent = c := by
  cases c <;> rfl

theorem opponent_ne (c : Color) : c.opponent ≠ c := by
  cases c <;> decide

end Color

inductive PieceKind where
  | pawn | knight | bishop | rook | queen | king
  deriving DecidableEq, BEq, Repr, Inhabited

instance : LawfulBEq PieceKind where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace PieceKind

def toByte : PieceKind → UInt8
  | .pawn => 1
  | .knight => 2
  | .bishop => 3
  | .rook => 4
  | .queen => 5
  | .king => 6

end PieceKind

structure Piece where
  color : Color
  kind : PieceKind
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Piece

def toByte (p : Piece) : UInt8 :=
  p.color.toByte ||| p.kind.toByte

end Piece

abbrev Board := Square → Option Piece

namespace Board

def empty : Board := fun _ => none

def set (b : Board) (sq : Square) (p : Option Piece) : Board :=
  fun s => if s = sq then p else b s

@[simp] theorem set_same (b : Board) (sq : Square) (p : Option Piece) :
    set b sq p sq = p := by
  unfold set
  simp

@[simp] theorem set_other (b : Board) (sq sq' : Square) (p : Option Piece)
    (h : sq' ≠ sq) : set b sq p sq' = b sq' := by
  unfold set
  simp [h]

theorem set_set_same (b : Board) (sq : Square) (p q : Option Piece) :
    set (set b sq p) sq q = set b sq q := by
  funext s
  by_cases h : s = sq
  · subst h; simp
  · simp [h]

theorem set_set_other (b : Board) (sq sq' : Square) (p q : Option Piece)
    (h : sq' ≠ sq) : set (set b sq' p) sq q = set (set b sq q) sq' p := by
  funext s
  simp only [set]
  by_cases hs : s = sq
  · subst s
    have hne : sq ≠ sq' := fun hh => h hh.symm
    simp [hne]
  · by_cases hs' : s = sq'
    · subst s
      simp [h]
    · simp [hs, hs']

end Board

/-- Castling rights, matching the four low bits of the Rust `castling` field. -/
structure CastlingRights where
  whiteKingside : Bool
  whiteQueenside : Bool
  blackKingside : Bool
  blackQueenside : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

namespace CastlingRights

def all : CastlingRights :=
  { whiteKingside := true, whiteQueenside := true,
    blackKingside := true, blackQueenside := true }

def none : CastlingRights :=
  { whiteKingside := false, whiteQueenside := false,
    blackKingside := false, blackQueenside := false }

def toNat (r : CastlingRights) : Nat :=
  (if r.whiteKingside then 1 else 0) +
  (if r.whiteQueenside then 2 else 0) +
  (if r.blackKingside then 4 else 0) +
  (if r.blackQueenside then 8 else 0)

def toByte (r : CastlingRights) : UInt8 := UInt8.ofNat r.toNat

def clearWhite (r : CastlingRights) : CastlingRights :=
  { r with whiteKingside := false, whiteQueenside := false }

def clearBlack (r : CastlingRights) : CastlingRights :=
  { r with blackKingside := false, blackQueenside := false }

def clearWhiteKingside (r : CastlingRights) : CastlingRights :=
  { r with whiteKingside := false }

def clearWhiteQueenside (r : CastlingRights) : CastlingRights :=
  { r with whiteQueenside := false }

def clearBlackKingside (r : CastlingRights) : CastlingRights :=
  { r with blackKingside := false }

def clearBlackQueenside (r : CastlingRights) : CastlingRights :=
  { r with blackQueenside := false }

end CastlingRights

/-- A promotion choice: `none` mirrors Rust `promo == 0`; otherwise a piece kind. -/
abbrev Promo := Option PieceKind

def promoToByte : Promo → UInt8
  | none => 0
  | some k => k.toByte

structure ChessMove where
  fromSq : Square
  toSq : Square
  promo : Promo
  isCapture : Bool
  isCastling : Bool
  isEnPassant : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

namespace ChessMove

def new (fromSq toSq : Square) : ChessMove :=
  { fromSq, toSq, promo := none, isCapture := false, isCastling := false,
    isEnPassant := false }

end ChessMove

inductive GameStatus where
  | inPlay | check | checkmate | stalemate | draw50
  deriving DecidableEq, BEq, Repr, Inhabited

def GameStatus.toByte : GameStatus → UInt8
  | .inPlay => 0
  | .check => 1
  | .checkmate => 2
  | .stalemate => 3
  | .draw50 => 4

/-- Stored state of the `ldlt-chess` rule machine. -/
structure State where
  board : Board
  turn : Color
  castling : CastlingRights
  enPassant : Option Square
  halfmoveClock : Nat
  fullmoveNumber : Nat
  status : GameStatus

/-- Initial standard chess position, mirroring `ChessState::new`. -/
def initialBoard : Board :=
  fun sq =>
    let f := squareFile sq
    let r := squareRank sq
    if r = 0 then
      if f = 0 then some ⟨.white, .rook⟩
      else if f = 1 then some ⟨.white, .knight⟩
      else if f = 2 then some ⟨.white, .bishop⟩
      else if f = 3 then some ⟨.white, .queen⟩
      else if f = 4 then some ⟨.white, .king⟩
      else if f = 5 then some ⟨.white, .bishop⟩
      else if f = 6 then some ⟨.white, .knight⟩
      else some ⟨.white, .rook⟩
    else if r = 1 then some ⟨.white, .pawn⟩
    else if r = 6 then some ⟨.black, .pawn⟩
    else if r = 7 then
      if f = 0 then some ⟨.black, .rook⟩
      else if f = 1 then some ⟨.black, .knight⟩
      else if f = 2 then some ⟨.black, .bishop⟩
      else if f = 3 then some ⟨.black, .queen⟩
      else if f = 4 then some ⟨.black, .king⟩
      else if f = 5 then some ⟨.black, .bishop⟩
      else if f = 6 then some ⟨.black, .knight⟩
      else some ⟨.black, .rook⟩
    else none

def State.new : State :=
  { board := initialBoard
    turn := .white
    castling := CastlingRights.all
    enPassant := none
    halfmoveClock := 0
    fullmoveNumber := 1
    status := .inPlay }

end LdltChess
