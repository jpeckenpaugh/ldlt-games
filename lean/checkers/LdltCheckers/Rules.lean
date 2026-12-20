import LdltCheckers.Types

/-!
# English Draughts rules and state machine for `ldlt-checkers`

This module mirrors the executable behavior of `get_piece_jumps`,
`get_piece_steps`, `get_legal_moves`, `apply_move_in_place`, `undo_move_in_place`,
`check_game_over`, `CheckersState::{new, legal_moves, apply_hop, state_hash}`,
and the piece/king counters of `crates/ldlt-checkers/src/lib.rs`.
-/

namespace LdltCheckers

/-! ## Board counts -/

namespace Board

def redCount (b : Board) : Nat :=
  (List.finRange 32).countP (fun sq => (b sq).isRed)

def blackCount (b : Board) : Nat :=
  (List.finRange 32).countP (fun sq => (b sq).isBlack)

def redKingCount (b : Board) : Nat :=
  (List.finRange 32).countP (fun sq => b sq == .redKing)

def blackKingCount (b : Board) : Nat :=
  (List.finRange 32).countP (fun sq => b sq == .blackKing)

/-- Number of pieces belonging to `player` on the board. -/
def playerCount (b : Board) (player : Player) : Nat :=
  (List.finRange 32).countP (fun sq => isPlayerPiece (b sq) player)

/-- Squares occupied by `player`'s pieces in ascending square order. -/
def ownSquares (b : Board) (player : Player) : List (Fin 32) :=
  (List.finRange 32).filter (fun sq => isPlayerPiece (b sq) player)

theorem ownSquares_length (b : Board) (player : Player) :
    (ownSquares b player).length = playerCount b player := by
  simp [ownSquares, playerCount, List.countP_eq_length_filter]

end Board

/-! ## Legal move generation -/

/-- Non-capturing one-square moves from `sq` in Rust's direction order. -/
def getPieceSteps (board : Board) (sq : Fin 32) (player : Player) : List Move :=
  if !isPlayerPiece (board sq) player then
    []
  else
    allDirs.filterMap fun d =>
      if allowedDir (board sq) d then
        match stepCoord sq d with
        | some to =>
            if board to == .empty then
              some { fromSq := sq, toSq := to, isJump := false, captured := none }
            else
              none
        | none => none
      else
        none

/-- Jump moves from `sq` in Rust's direction order. -/
def getPieceJumps (board : Board) (sq : Fin 32) (player : Player) : List Move :=
  if !isPlayerPiece (board sq) player then
    []
  else
    allDirs.filterMap fun d =>
      if allowedDir (board sq) d then
        match jumpCoord sq d with
        | some (cap, to) =>
            if board to == .empty && isOpponentPiece (board cap) player then
              some { fromSq := sq, toSq := to, isJump := true, captured := some cap }
            else
              none
        | none => none
      else
        none

/-- Raw `u8`-indexed jump lookup; out-of-range indices return no moves. -/
def getPieceJumpsNat (board : Board) (fromIndex : Nat) (player : Player) : List Move :=
  if h : fromIndex < 32 then
    getPieceJumps board ⟨fromIndex, h⟩ player
  else
    []

/-- Raw `u8`-indexed step lookup; out-of-range indices return no moves. -/
def getPieceStepsNat (board : Board) (fromIndex : Nat) (player : Player) : List Move :=
  if h : fromIndex < 32 then
    getPieceSteps board ⟨fromIndex, h⟩ player
  else
    []

/-- Generates all legal moves for `player`, enforcing mandatory captures and
the `required_piece` multi-jump continuation lock. Move order and the
48-entry capacity truncation match Rust's `get_legal_moves`. -/
def getLegalMoves (board : Board) (player : Player) (requiredPiece : Option (Fin 32)) :
    List Move :=
  match requiredPiece with
  | some sq => getPieceJumps board sq player
  | none =>
      let pieces := Board.ownSquares board player
      let jumps := pieces.flatMap (fun sq => getPieceJumps board sq player)
      if !jumps.isEmpty then
        jumps.take MAX_LEGAL_MOVES
      else
        let steps := pieces.flatMap (fun sq => getPieceSteps board sq player)
        steps.take MAX_LEGAL_MOVES

/-! ## Game-over status -/

/-- Evaluates terminal status, mirroring Rust's check order:
draw threshold, no Red pieces, no Black pieces, no legal move for the player
to move. -/
def checkGameOver (board : Board) (currentPlayer : Player)
    (halfMovesNoProgress : Nat) : Winner :=
  if halfMovesNoProgress ≥ DRAW_RULE_HALF_MOVES then
    .draw
  else if Board.redCount board == 0 then
    .blackWins
  else if Board.blackCount board == 0 then
    .redWins
  else
    let legal := getLegalMoves board currentPlayer none
    if legal.isEmpty then
      if currentPlayer == .red then .blackWins else .redWins
    else
      .ongoing

/-! ## State -/

/-- The initial 12-vs-12 English Draughts position. -/
def initialBoard : Board :=
  fun sq =>
    if sq.val < 12 then .blackMan
    else if sq.val ≥ 20 then .redMan
    else .empty

/-- Core 32-square English Draughts state, mirroring `CheckersState`. -/
structure State where
  board : Board
  turn : Player
  mustContinueFrom : Option (Fin 32)
  halfMovesNoProgress : Nat
  moveCount : Nat
  winner : Winner

namespace State

def new : State :=
  { board := initialBoard
    turn := .red
    mustContinueFrom := none
    halfMovesNoProgress := 0
    moveCount := 0
    winner := .ongoing }

def legalMoves (s : State) : List Move :=
  getLegalMoves s.board s.turn s.mustContinueFrom

def pieceCounts (s : State) : Nat × Nat :=
  (s.board.redCount, s.board.blackCount)

def kingCounts (s : State) : Nat × Nat :=
  (s.board.redKingCount, s.board.blackKingCount)

end State

/-! ## Move application -/

/-- Counterfactual `u16::saturating_add(1)`. -/
def satAddU16 (n : Nat) : Nat :=
  if n ≥ U16_MAX then U16_MAX else n + 1

/-- Counterfactual `u32::wrapping_add(1)`. -/
def wrapAddU32 (n : Nat) : Nat :=
  if n ≥ U32_MAX then 0 else n + 1

structure UndoRecord where
  prevPiece : Piece
  capturedPiece : Piece
  crowned : Bool

/-- Result of a single hop, mirroring `ApplyResult`. -/
structure ApplyResult where
  valid : Bool
  isJump : Bool
  crowned : Bool
  canContinueJump : Bool
  turnComplete : Bool

def invalidResult : ApplyResult :=
  { valid := false
    isJump := false
    crowned := false
    canContinueJump := false
    turnComplete := false }

/-- Promotion rule: Red men crown on indices 0..3 (rank 0), Black men on
indices 28..31 (rank 7). -/
def finalPiece (prev : Piece) (to : Fin 32) : Piece × Bool :=
  if prev == .redMan && to.val <= 3 then
    (.redKing, true)
  else if prev == .blackMan && to.val >= 28 then
    (.blackKing, true)
  else
    (prev, false)

/-- Applies a move to a board in Rust's exact mutation order. -/
def applyMoveInPlace (board : Board) (mv : Move) : Board × UndoRecord :=
  let prev := board mv.fromSq
  let b1 := Board.set board mv.fromSq .empty
  let capturedPiece :=
    if mv.isJump then
      match mv.captured with
      | some c => b1 c
      | none => .empty
    else
      .empty
  let b2 :=
    if mv.isJump then
      match mv.captured with
      | some c => Board.set b1 c .empty
      | none => b1
    else
      b1
  let (piece, crowned) := finalPiece prev mv.toSq
  let b3 := Board.set b2 mv.toSq piece
  (b3, { prevPiece := prev, capturedPiece := capturedPiece, crowned := crowned })

/-- Undo helper mirroring `undo_move_in_place`. -/
def undoMoveInPlace (board : Board) (mv : Move) (rec : UndoRecord) : Board :=
  let b1 := Board.set board mv.toSq .empty
  let b2 := Board.set b1 mv.fromSq rec.prevPiece
  if mv.isJump then
    match mv.captured with
    | some c => Board.set b2 c rec.capturedPiece
    | none => b2
  else
    b2

/-- Board result of applying `mv` in place. -/
def moveBoard (s : State) (mv : Move) : Board :=
  (applyMoveInPlace s.board mv).1

/-- Undo record produced by applying `mv` in place. -/
def moveUndo (s : State) (mv : Move) : UndoRecord :=
  (applyMoveInPlace s.board mv).2

/-- Whether the moving piece is a man (either colour), mirroring Rust's
`is_man_advance`. -/
def manAdvance (s : State) (mv : Move) : Bool :=
  let prev := s.board mv.fromSq
  prev == .redMan || prev == .blackMan

/-- Continuation condition: a jump that did not crown and leaves another jump
from the landing square for the same player. -/
def canContinue (s : State) (mv : Move) : Bool :=
  mv.isJump && !(moveUndo s mv).crowned &&
    !(getPieceJumps (moveBoard s mv) mv.toSq s.turn).isEmpty

/-- Half-move counter update on turn completion. -/
def nextHalfMoves (s : State) (mv : Move) : Nat :=
  if mv.isJump || manAdvance s mv then 0 else satAddU16 s.halfMovesNoProgress

def contState (s : State) (mv : Move) : State :=
  { s with board := moveBoard s mv, mustContinueFrom := some mv.toSq }

def contResult (s : State) (mv : Move) : ApplyResult :=
  { valid := true
    isJump := mv.isJump
    crowned := (moveUndo s mv).crowned
    canContinueJump := true
    turnComplete := false }

def completeState (s : State) (mv : Move) : State :=
  { s with
      board := moveBoard s mv
      turn := s.turn.opponent
      mustContinueFrom := none
      halfMovesNoProgress := nextHalfMoves s mv
      moveCount := wrapAddU32 s.moveCount
      winner := checkGameOver (moveBoard s mv) s.turn.opponent (nextHalfMoves s mv) }

def completeResult (s : State) (mv : Move) : ApplyResult :=
  { valid := true
    isJump := mv.isJump
    crowned := (moveUndo s mv).crowned
    canContinueJump := false
    turnComplete := true }

/-- Apply a chosen legal move (Rust's body of `apply_hop` after lookup). -/
def applyChosen (s : State) (mv : Move) : State × ApplyResult :=
  if canContinue s mv then (contState s mv, contResult s mv)
  else (completeState s mv, completeResult s mv)

/-- Find the first legal move matching `(from, to)`, mirroring the Rust scan. -/
def findMove (legal : List Move) (fromIdx toIdx : Fin 32) : Option Move :=
  legal.find? (fun m => m.fromSq == fromIdx && m.toSq == toIdx)

/-- Apply a single hop, mirroring `CheckersState::apply_hop`. Terminal states
reject every hop; non-legal `(from, to)` pairs are rejected unchanged. -/
def applyHop (s : State) (fromIdx toIdx : Fin 32) : State × ApplyResult :=
  if s.winner = .ongoing then
    match findMove s.legalMoves fromIdx toIdx with
    | some mv => applyChosen s mv
    | none => (s, invalidResult)
  else
    (s, invalidResult)

/-- Raw natural-indexed wrapper mirroring the `u8` parameters of Rust's
`apply_hop`. Values outside `0..31` can never match a legal move. -/
def applyHopNat (s : State) (fromIdx toIdx : Nat) : State × ApplyResult :=
  if h : fromIdx < 32 ∧ toIdx < 32 then
    applyHop s ⟨fromIdx, by omega⟩ ⟨toIdx, by omega⟩
  else
    (s, invalidResult)

/-! ## Canonical 32-bit FNV-1a state hash -/

def fnvInit32 : UInt32 := 0x811c9dc5

def fnvPrime32 : UInt32 := 0x01000193

def fnvByte32 (h : UInt32) (byte : UInt8) : UInt32 :=
  (h ^^^ UInt32.ofNat byte.toNat) * fnvPrime32

/-- Deterministic 32-bit FNV-1a hash over `board[0..32]`, `turn`,
`must_continue_from.unwrap_or(0xFF)`, and `winner`. -/
def stateHash (s : State) : UInt32 :=
  let h0 := (List.finRange 32).foldl
    (fun h sq => fnvByte32 h (s.board sq).byte) fnvInit32
  let h1 := fnvByte32 h0 s.turn.byte
  let h2 := fnvByte32 h1
    (match s.mustContinueFrom with
     | some sq => UInt8.ofNat sq.val
     | none => 255)
  fnvByte32 h2 (UInt8.ofNat s.winner.code)

end LdltCheckers
