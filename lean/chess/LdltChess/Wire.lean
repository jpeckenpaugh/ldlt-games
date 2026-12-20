import Std
import LdltChess.Basic
import LdltChess.Rules

/-!
# Canonical encoding, FNV-1a state hash, and renderings for conformance

Mirrors the byte layout used by `ChessState::state_hash` in
`crates/ldlt-chess/src/lib.rs`.  Also defines the deterministic key strings
compared byte-for-byte between the Lean and Rust conformance oracles.
-/

namespace LdltChess

def pieceByte (p : Option Piece) : UInt8 :=
  match p with
  | none => 0
  | some q => q.toByte

def boardBytes (b : Board) : List UInt8 :=
  (List.finRange 64).map (fun sq => pieceByte (b sq))

def stateHash (s : State) : UInt32 :=
  let fnvOffset : UInt32 := 2166136261
  let fnvPrime : UInt32 := 16777619
  let step (h : UInt32) (b : UInt8) : UInt32 :=
    (h ^^^ UInt8.toUInt32 b) * fnvPrime
  let h0 := (boardBytes s.board).foldl step fnvOffset
  let h1 := step h0 s.turn.toByte
  let h2 := step h1 s.castling.toByte
  let epByte : UInt8 :=
    match s.enPassant with
    | none => 255
    | some sq => UInt8.ofNat sq.val
  step h2 epByte

def boolBit (b : Bool) : String := if b then "1" else "0"

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexByte (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigitLower (n / 16), hexDigitLower (n % 16)]

def hexU32 (x : UInt32) : String :=
  let rec go (n : Nat) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => go (n / 16) k (hexDigitLower (n % 16) :: acc)
  String.ofList (go x.toNat 8 [])

def boardKey (b : Board) : String :=
  String.intercalate "" ((boardBytes b).map hexByte)

def boardPieceList (b : Board) : String :=
  String.intercalate "," ((boardBytes b).map toString)

def statusName : GameStatus → String
  | .inPlay => "inplay"
  | .check => "check"
  | .checkmate => "checkmate"
  | .stalemate => "stalemate"
  | .draw50 => "draw50"

def colorName : Color → String
  | .white => "w"
  | .black => "b"

def stateKey (s : State) : String :=
  let ep := match s.enPassant with
    | none => "-"
    | some sq => toString sq.val
  s!"board={boardKey s.board}|turn={colorName s.turn}|castle={s.castling.toByte.toNat}|ep={ep}|hm={s.halfmoveClock}|fm={s.fullmoveNumber}|status={statusName s.status}|hash={hexU32 (stateHash s)}"

def stateKeyNoStatus (s : State) : String :=
  let ep := match s.enPassant with
    | none => "-"
    | some sq => toString sq.val
  s!"board={boardKey s.board}|turn={colorName s.turn}|castle={s.castling.toByte.toNat}|ep={ep}|hm={s.halfmoveClock}|fm={s.fullmoveNumber}|hash={hexU32 (stateHash s)}"

def moveKey (m : ChessMove) : String :=
  let p := match m.promo with | none => 0 | some k => k.toByte.toNat
  s!"{m.fromSq.val}->{m.toSq.val}/p{p}/c{boolBit m.isCapture}/k{boolBit m.isCastling}/e{boolBit m.isEnPassant}"

def moveListKey (ms : List ChessMove) : String :=
  if ms.isEmpty then "-"
  else String.intercalate " " (ms.map moveKey)

end LdltChess
