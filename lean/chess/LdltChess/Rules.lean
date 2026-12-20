import Std
import Init.Omega
import LdltChess.Basic

/-!
# Rules of `ldlt-chess`

Executable transcription of the rule machine in
`crates/ldlt-chess/src/lib.rs`: attack detection, pseudo-legal generation,
the 128-slot move-buffer cap, legal-move filtering, unchecked application,
status update, and the checked `apply_move` wrapper.
-/

namespace LdltChess

def squareOfFR (f r : Nat) : Square :=
  ⟨(r % 8) * 8 + (f % 8), by
    have hf := Nat.mod_lt f (by decide : 0 < 8)
    have hr := Nat.mod_lt r (by decide : 0 < 8)
    omega⟩

theorem squareOfFR_val (f r : Nat) (hf : f < 8) (hr : r < 8) :
    (squareOfFR f r).val = r * 8 + f := by
  unfold squareOfFR
  simp only [Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hr]

theorem squareFile_squareOfFR (f r : Nat) (hf : f < 8) :
    squareFile (squareOfFR f r) = f := by
  unfold squareFile squareOfFR
  simp only [Nat.mod_eq_of_lt hf]
  omega

theorem squareRank_squareOfFR (f r : Nat) (hr : r < 8) :
    squareRank (squareOfFR f r) = r := by
  unfold squareRank squareOfFR
  simp only [Nat.mod_eq_of_lt hr]
  omega

@[simp] theorem squareFile_lt (sq : Square) : squareFile sq < 8 :=
  Nat.mod_lt _ (y := 8) (by decide)

@[simp] theorem squareRank_lt (sq : Square) : squareRank sq < 8 :=
  Nat.div_lt_of_lt_mul (by have := sq.isLt; omega)

theorem square_eq_of_file_rank (sq sq' : Square)
    (hf : squareFile sq = squareFile sq')
    (hr : squareRank sq = squareRank sq') : sq = sq' := by
  apply Fin.ext
  unfold squareFile at hf
  unfold squareRank at hr
  have hsq := sq.isLt
  omega

def pieceColorByte? (p : Option Piece) : Option Color :=
  match p with | none => none | some q => some q.color

def pieceKind? (p : Option Piece) : Option PieceKind :=
  match p with | none => none | some q => some q.kind

def isColoredKind (p : Option Piece) (c : Color) (k : PieceKind) : Bool :=
  match p with
  | none => false
  | some q => (q.color == c) && (q.kind == k)

def isPieceColor (p : Option Piece) (c : Color) : Bool :=
  match p with
  | none => false
  | some q => q.color == c

def isPieceKind (p : Option Piece) (k : PieceKind) : Bool :=
  match p with
  | none => false
  | some q => q.kind == k

/-- Rust `ChessState::find_king`: first king of `color` in square order. -/
def findKingAux (board : Board) (color : Color) : List Square → Option Square
  | [] => none
  | sq :: rest =>
      if isColoredKind (board sq) color .king then some sq
      else findKingAux board color rest

def findKing (board : Board) (color : Color) : Option Square :=
  findKingAux board color (List.finRange 64)

def knightDeltas : List (Int × Int) :=
  [(-2, -1), (-2, 1), (-1, -2), (-1, 2), (1, -2), (1, 2), (2, -1), (2, 1)]

def kingDeltas : List (Int × Int) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

def orthoDirs : List (Int × Int) :=
  [(-1, 0), (1, 0), (0, -1), (0, 1)]

def diagDirs : List (Int × Int) :=
  [(-1, -1), (-1, 1), (1, -1), (1, 1)]

def isOrthoSlider (p : Option Piece) (attacker : Color) : Bool :=
  match p with
  | none => false
  | some q => q.color == attacker && (q.kind == .rook || q.kind == .queen)

def isDiagSlider (p : Option Piece) (attacker : Color) : Bool :=
  match p with
  | none => false
  | some q => q.color == attacker && (q.kind == .bishop || q.kind == .queen)

/-- Fueled mirror of Rust's unbounded ray loops (8x8 board has at most 7 steps). -/
def slideAttackedAux (board : Board) (f r df dr : Int) (attacker : Color)
    (diagonal : Bool) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      match intCoordToSquare (f + df) (r + dr) with
      | none => false
      | some sq =>
          match board sq with
          | none => slideAttackedAux board (f + df) (r + dr) df dr attacker diagonal fuel
          | some _ =>
              if diagonal then isDiagSlider (board sq) attacker
              else isOrthoSlider (board sq) attacker

/-- Pawn attack component of Rust `is_square_attacked`. -/
def pawnAttacks (board : Board) (sq : Square) (attacker : Color) : Bool :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  let pawnR : Int := if attacker == .white then r - 1 else r + 1
  if 0 ≤ pawnR && pawnR < 8 then
    (f > 0 &&
      isColoredKind
        (match intCoordToSquare (f - 1) pawnR with
         | some s => board s | none => none) attacker .pawn) ||
    (f < 7 &&
      isColoredKind
        (match intCoordToSquare (f + 1) pawnR with
         | some s => board s | none => none) attacker .pawn)
  else false

def knightAttacks (board : Board) (sq : Square) (attacker : Color) : Bool :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  knightDeltas.any (fun (df, dr) =>
    match intCoordToSquare (f + df) (r + dr) with
    | none => false
    | some s => isColoredKind (board s) attacker .knight)

def kingAttacks (board : Board) (sq : Square) (attacker : Color) : Bool :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  kingDeltas.any (fun (df, dr) =>
    match intCoordToSquare (f + df) (r + dr) with
    | none => false
    | some s => isColoredKind (board s) attacker .king)

def orthoAttacks (board : Board) (sq : Square) (attacker : Color) : Bool :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  orthoDirs.any (fun (df, dr) =>
    slideAttackedAux board f r df dr attacker false 7)

def diagAttacks (board : Board) (sq : Square) (attacker : Color) : Bool :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  diagDirs.any (fun (df, dr) =>
    slideAttackedAux board f r df dr attacker true 7)

/-- Rust `ChessState::is_square_attacked`. -/
def isSquareAttacked (board : Board) (sq : Square) (attacker : Color) : Bool :=
  pawnAttacks board sq attacker ||
  knightAttacks board sq attacker ||
  kingAttacks board sq attacker ||
  orthoAttacks board sq attacker ||
  diagAttacks board sq attacker

/-- Rust `ChessState::is_in_check`. -/
def isInCheck (s : State) (color : Color) : Bool :=
  match findKing s.board color with
  | none => false
  | some ks => isSquareAttacked s.board ks color.opponent

def optionCasesList {α β : Type _} (default : List β) (o : Option α)
    (f : α → List β) : List β :=
  match o with
  | none => default
  | some a => f a

@[simp] theorem mem_optionCasesList {α β : Type _} (x : β) (d : List β)
    (o : Option α) (f : α → List β) :
    x ∈ optionCasesList d o f ↔
      (o = none ∧ x ∈ d) ∨ ∃ a, o = some a ∧ x ∈ f a := by
  cases o <;> simp [optionCasesList]

@[simp] theorem mem_ite_list {α : Type _} (x : α) (c : Prop) [Decidable c]
    (a b : List α) :
    x ∈ (if c then a else b) ↔ (c ∧ x ∈ a) ∨ (¬c ∧ x ∈ b) := by
  by_cases h : c <;> simp [h]

def promoKinds : List PieceKind := [.queen, .rook, .bishop, .knight]

def mkMove (fromSq toSq : Square) (promo : Promo := none)
    (isCapture : Bool := false) (isCastling : Bool := false)
    (isEnPassant : Bool := false) : ChessMove :=
  { fromSq, toSq, promo, isCapture, isCastling, isEnPassant }

def pawnMoves (s : State) (sq : Square) : List ChessMove :=
  let f := squareFile sq
  let r := squareRank sq
  let turn := s.turn
  let opp := turn.opponent
  let forwardR : Int :=
    if turn == .white then Int.ofNat r + 1 else Int.ofNat r - 1
  let startR : Nat := if turn == .white then 1 else 6
  let promoR : Int := if turn == .white then 7 else 0
  let fi : Int := Int.ofNat f

  let forwardMoves : List ChessMove :=
    optionCasesList [] (intCoordToSquare fi forwardR) (fun fwdSq =>
      if (s.board fwdSq).isNone then
        if forwardR == promoR then
          promoKinds.map (fun k => mkMove sq fwdSq (some k) false false false)
        else
          let one := mkMove sq fwdSq
          if r == startR then
            let doubleR : Int :=
              if turn == .white then Int.ofNat r + 2 else Int.ofNat r - 2
            optionCasesList [one] (intCoordToSquare fi doubleR) (fun dblSq =>
              if (s.board dblSq).isNone then
                [one, mkMove sq dblSq]
              else [one])
          else [one]
      else [])

  let diagMoves : List ChessMove :=
    [-1, 1].flatMap (fun df =>
      optionCasesList [] (intCoordToSquare (fi + df) forwardR) (fun capSq =>
        let target := s.board capSq
        if isPieceColor target opp then
          if forwardR == promoR then
            promoKinds.map (fun k => mkMove sq capSq (some k) true false false)
          else
            [mkMove sq capSq none true false false]
        else if s.enPassant == some capSq then
          [mkMove sq capSq none true false true]
        else []))

  forwardMoves ++ diagMoves

def knightMoves (s : State) (sq : Square) : List ChessMove :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  let opp := s.turn.opponent
  knightDeltas.flatMap (fun (df, dr) =>
    optionCasesList [] (intCoordToSquare (f + df) (r + dr)) (fun dest =>
      optionCasesList [mkMove sq dest] (s.board dest) (fun tp =>
        if tp.color == opp then [mkMove sq dest none true false false] else [])))

def rayStep (s : State) (fromSq dest : Square) (tail : List ChessMove) : List ChessMove :=
  match s.board dest with
  | none => mkMove fromSq dest :: tail
  | some tp =>
      if tp.color == s.turn.opponent then
        [mkMove fromSq dest none true false false]
      else []

def rayMoves (s : State) (fromSq : Square) (f r df dr : Int) : Nat → List ChessMove
  | 0 => []
  | fuel + 1 =>
      optionCasesList [] (intCoordToSquare (f + df) (r + dr)) (fun dest =>
        rayStep s fromSq dest
          (rayMoves s fromSq (f + df) (r + dr) df dr fuel))

def sliderMoves (s : State) (sq : Square) (kind : PieceKind) : List ChessMove :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  let checkOrtho := kind == .rook || kind == .queen
  let checkDiag := kind == .bishop || kind == .queen
  let ortho :=
    if checkOrtho then
      orthoDirs.flatMap (fun (df, dr) => rayMoves s sq f r df dr 7)
    else []
  let diag :=
    if checkDiag then
      diagDirs.flatMap (fun (df, dr) => rayMoves s sq f r df dr 7)
    else []
  ortho ++ diag

def kingMoves (s : State) (sq : Square) : List ChessMove :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  let turn := s.turn
  let opp := turn.opponent
  let normal :=
    kingDeltas.flatMap (fun (df, dr) =>
      optionCasesList [] (intCoordToSquare (f + df) (r + dr)) (fun dest =>
        optionCasesList [mkMove sq dest] (s.board dest) (fun tp =>
          if tp.color == opp then [mkMove sq dest none true false false] else [])))
  let castling : List ChessMove :=
    if turn == .white && sq.val == 4 then
      let kingside :=
        if s.castling.whiteKingside
            && (s.board (6 : Square)).isNone
            && (s.board (5 : Square)).isNone
            && isColoredKind (s.board (7 : Square)) .white .rook
            && !isSquareAttacked s.board (4 : Square) .black
            && !isSquareAttacked s.board (5 : Square) .black
            && !isSquareAttacked s.board (6 : Square) .black then
          [mkMove (4 : Square) (6 : Square) none false true false]
        else []
      let queenside :=
        if s.castling.whiteQueenside
            && (s.board (1 : Square)).isNone
            && (s.board (2 : Square)).isNone
            && (s.board (3 : Square)).isNone
            && isColoredKind (s.board (0 : Square)) .white .rook
            && !isSquareAttacked s.board (4 : Square) .black
            && !isSquareAttacked s.board (3 : Square) .black
            && !isSquareAttacked s.board (2 : Square) .black then
          [mkMove (4 : Square) (2 : Square) none false true false]
        else []
      kingside ++ queenside
    else if turn == .black && sq.val == 60 then
      let kingside :=
        if s.castling.blackKingside
            && (s.board (61 : Square)).isNone
            && (s.board (62 : Square)).isNone
            && isColoredKind (s.board (63 : Square)) .black .rook
            && !isSquareAttacked s.board (60 : Square) .white
            && !isSquareAttacked s.board (61 : Square) .white
            && !isSquareAttacked s.board (62 : Square) .white then
          [mkMove (60 : Square) (62 : Square) none false true false]
        else []
      let queenside :=
        if s.castling.blackQueenside
            && (s.board (57 : Square)).isNone
            && (s.board (58 : Square)).isNone
            && (s.board (59 : Square)).isNone
            && isColoredKind (s.board (56 : Square)) .black .rook
            && !isSquareAttacked s.board (60 : Square) .white
            && !isSquareAttacked s.board (59 : Square) .white
            && !isSquareAttacked s.board (58 : Square) .white then
          [mkMove (60 : Square) (58 : Square) none false true false]
        else []
      kingside ++ queenside
    else []
  normal ++ castling

def movesAtSquare (s : State) (sq : Square) : List ChessMove :=
  optionCasesList [] (s.board sq) (fun p =>
    if p.color == s.turn then
      match p.kind with
      | .pawn => pawnMoves s sq
      | .knight => knightMoves s sq
      | .bishop => sliderMoves s sq .bishop
      | .rook => sliderMoves s sq .rook
      | .queen => sliderMoves s sq .queen
      | .king => kingMoves s sq
    else [])

def pseudoMovesRaw (s : State) : List ChessMove :=
  (List.finRange 64).flatMap (fun sq => movesAtSquare s sq)

/-- Mirrors Rust `MoveBuffer` capacity 128 (extra pushes are dropped). -/
def pseudoMoves (s : State) : List ChessMove :=
  (pseudoMovesRaw s).take 128

def satSucc16 (n : Nat) : Nat := Nat.min 65535 (n + 1)

def epAfter (s : State) (m : ChessMove) : Option Square :=
  if m.isCastling || m.isEnPassant then none
  else
    match s.board m.fromSq with
    | some p =>
        if p.kind == .pawn then
          let fromR := squareRank m.fromSq
          let toR := squareRank m.toSq
          if (fromR + 2 = toR) || (toR + 2 = fromR) then
            coordToSquare (squareFile m.fromSq) ((fromR + toR) / 2)
          else none
        else none
    | none => none

/-- Rust `ChessState::apply_move_unchecked` (typed in-bounds model). -/
def applyMoveUnchecked (s : State) (m : ChessMove) : State :=
  let pieceOpt := s.board m.fromSq
  let pType := pieceKind? pieceOpt
  let turn := s.turn
  let halfmove : Nat :=
    if pType == some .pawn || m.isCapture then 0
    else satSucc16 s.halfmoveClock
  let fullmove : Nat :=
    if turn == .black then satSucc16 s.fullmoveNumber else s.fullmoveNumber

  let boardAfter : Board :=
    if m.isCastling then
      let b0 := Board.set s.board m.fromSq none
      let b1 := Board.set b0 m.toSq pieceOpt
      if m.toSq.val == 6 then
        Board.set (Board.set b1 (7 : Square) none) (5 : Square) (some ⟨.white, .rook⟩)
      else if m.toSq.val == 2 then
        Board.set (Board.set b1 (0 : Square) none) (3 : Square) (some ⟨.white, .rook⟩)
      else if m.toSq.val == 62 then
        Board.set (Board.set b1 (63 : Square) none) (61 : Square) (some ⟨.black, .rook⟩)
      else if m.toSq.val == 58 then
        Board.set (Board.set b1 (56 : Square) none) (59 : Square) (some ⟨.black, .rook⟩)
      else b1
    else if m.isEnPassant then
      let b0 := Board.set s.board m.fromSq none
      let b1 := Board.set b0 m.toSq pieceOpt
      let cap : Option Square :=
        let f : Int := Int.ofNat (squareFile m.toSq)
        let r : Int := Int.ofNat (squareRank m.toSq)
        if turn == .white then intCoordToSquare f (r - 1)
        else intCoordToSquare f (r + 1)
      match cap with
      | some c => Board.set b1 c none
      | none => b1
    else
      let b0 := Board.set s.board m.fromSq none
      match m.promo with
      | some k => Board.set b0 m.toSq (some ⟨turn, k⟩)
      | none => Board.set b0 m.toSq pieceOpt

  let castle1 :=
    if m.fromSq.val == 4 || m.toSq.val == 4 then s.castling.clearWhite
    else s.castling
  let castle2 :=
    if m.fromSq.val == 60 || m.toSq.val == 60 then castle1.clearBlack
    else castle1
  let castle3 :=
    if m.fromSq.val == 0 || m.toSq.val == 0 then castle2.clearWhiteQueenside
    else castle2
  let castle4 :=
    if m.fromSq.val == 7 || m.toSq.val == 7 then castle3.clearWhiteKingside
    else castle3
  let castle5 :=
    if m.fromSq.val == 56 || m.toSq.val == 56 then castle4.clearBlackQueenside
    else castle4
  let castle6 :=
    if m.fromSq.val == 63 || m.toSq.val == 63 then castle5.clearBlackKingside
    else castle5

  { s with
    board := boardAfter
    turn := turn.opponent
    castling := castle6
    enPassant := epAfter s m
    halfmoveClock := halfmove
    fullmoveNumber := fullmove }

/-- Rust `ChessState::legal_moves`. -/
def legalMoves (s : State) : List ChessMove :=
  (pseudoMoves s).filter (fun m =>
    !isInCheck (applyMoveUnchecked s m) s.turn)

/-- Rust `ChessState::update_status`. -/
def updateStatus (s : State) : State :=
  let moves := legalMoves s
  let inChk := isInCheck s s.turn
  let st : GameStatus :=
    if moves.isEmpty then
      if inChk then .checkmate else .stalemate
    else if s.halfmoveClock ≥ 100 then .draw50
    else if inChk then .check
    else .inPlay
  { s with status := st }

def moveMatches (a b : ChessMove) : Bool :=
  a.fromSq == b.fromSq && a.toSq == b.toSq && a.promo == b.promo

/-- Rust `ChessState::apply_move`: returns `(accepted, new_state)`. -/
def applyMove (s : State) (m : ChessMove) : Bool × State :=
  if (legalMoves s).any (fun cand => moveMatches cand m) then
    let next := updateStatus (applyMoveUnchecked s m)
    (true, next)
  else
    (false, s)

end LdltChess
