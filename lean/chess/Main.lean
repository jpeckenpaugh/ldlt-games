import Std
import LdltChess

/-!
# Rust/Lean conformance oracle for `ldlt-chess`

Emits a deterministic report covering fixtures, legal move listings, canonical
state keys/hashes, perft counts, scripted games, rejection/no-mutation cases,
and bounded move-tree canonical digests.  `rust_conformance/src/main.rs` emits
the exact same report directly from the Rust crate; `check_conformance.sh`
diffs them byte for byte.
-/

open LdltChess

namespace ChessConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def decodePieceChar : Char → Option Piece
  | 'P' => some ⟨.white, .pawn⟩
  | 'N' => some ⟨.white, .knight⟩
  | 'B' => some ⟨.white, .bishop⟩
  | 'R' => some ⟨.white, .rook⟩
  | 'Q' => some ⟨.white, .queen⟩
  | 'K' => some ⟨.white, .king⟩
  | 'p' => some ⟨.black, .pawn⟩
  | 'n' => some ⟨.black, .knight⟩
  | 'b' => some ⟨.black, .bishop⟩
  | 'r' => some ⟨.black, .rook⟩
  | 'q' => some ⟨.black, .queen⟩
  | 'k' => some ⟨.black, .king⟩
  | _ => none

def fillFenRow (b : Board) (rank : Nat) (row : String) : Board :=
  let rec go (b : Board) (file : Nat) : List Char → Board
    | [] => b
    | c :: cs =>
        let n := c.toNat
        if 48 ≤ n && n ≤ 57 then
          go b (file + (n - 48)) cs
        else
          match decodePieceChar c with
          | some p =>
              go (Board.set b (squareOfFR file rank) (some p)) (file + 1) cs
          | none => go b file cs
  go b 0 row.toList

def parseFenBoard (field : String) : Board :=
  let rec go (idx : Nat) (b : Board) (rows : List String) : Board :=
    match rows with
    | [] => b
    | row :: rest => go (idx + 1) (fillFenRow b (7 - idx) row) rest
  go 0 Board.empty (field.splitOn "/")

def parseFen (fen : String) : State :=
  let parts := fen.splitOn " "
  let board := parseFenBoard (parts.getD 0 "")
  let turn := if parts.getD 1 "w" == "b" then Color.black else Color.white
  let cast := (parts.getD 2 "-").toList
  let castling : CastlingRights :=
    { whiteKingside := cast.any (fun c => c == 'K')
      whiteQueenside := cast.any (fun c => c == 'Q')
      blackKingside := cast.any (fun c => c == 'k')
      blackQueenside := cast.any (fun c => c == 'q') }
  let enPassant : Option Square :=
    match parts.getD 3 "-" with
    | "-" => none
    | ep =>
        match ep.toList with
        | c1 :: c2 :: _ =>
            let f := c1.toNat - 97
            let r := c2.toNat - 49
            coordToSquare f r
        | _ => none
  let hm := (parts.getD 4 "0").toNat?.getD 0
  let fm := (parts.getD 5 "1").toNat?.getD 1
  { board, turn, castling, enPassant,
    halfmoveClock := hm, fullmoveNumber := fm, status := .inPlay }

def perft (state : State) : Nat → Nat
  | 0 => 1
  | 1 => (legalMoves state).length
  | d + 2 =>
      (legalMoves state).foldl (fun acc m =>
        let next := applyMoveUnchecked state m
        acc + perft next (d + 1)) 0
termination_by depth => depth

def fnv64Offset : UInt64 := 0xcbf29ce484222325
def fnv64Prime : UInt64 := 0x100000001b3

def fnv64Step (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * fnv64Prime

def fnv64String (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl fnv64Step h

def fnv64Line (h : UInt64) (s : String) : UInt64 :=
  fnv64Step (fnv64String h s) (UInt8.ofNat 10)

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexU64 (x : UInt64) : String :=
  let rec go (n : Nat) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => go (n / 16) k (hexDigitLower (n % 16) :: acc)
  String.ofList (go x.toNat 16 [])

def moveListKey (moves : List ChessMove) : String :=
  if moves.isEmpty then "-"
  else String.intercalate " " (moves.map moveKey)

def collectTree (state : State) (depth : Nat) (path : List ChessMove) : List String :=
  match depth with
  | 0 =>
      let pathKey :=
        if path.isEmpty then "-"
        else String.intercalate ";" (path.map moveKey)
      [s!"{pathKey}|{stateKeyNoStatus state}"]
  | d + 1 =>
      (legalMoves state).flatMap (fun m =>
        let next := applyMoveUnchecked state m
        collectTree next d (path ++ [m]))

def treeDigest (state : State) (depth : Nat) : Nat × UInt64 :=
  let out := (collectTree state depth []).mergeSort (fun a b => compare a b != .gt)
  let h := out.foldl fnv64Line fnv64Offset
  (out.length, h)

def fixtureDefs : List (String × String) :=
  [("initial", "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"),
   ("kiwipete", "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1"),
   ("endgame_ep", "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1"),
   ("promo_pos4", "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1"),
   ("promo_pos5", "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8"),
   ("ep_ready", "4k3/8/8/3pP3/8/8/8/4K3 w - d6 0 1"),
   ("castle_both_white", "r3k2r/8/8/8/8/8/8/R3K2R w KQkq - 0 1"),
   ("castle_both_black", "r3k2r/8/8/8/8/8/8/R3K2R b KQkq - 0 2"),
   ("castle_f_attacked", "k4r2/8/8/8/8/8/8/4K2R w K - 0 1"),
   ("castle_b_attacked_allowed", "1r5k/8/8/8/8/8/8/R3K3 w Q - 0 1"),
   ("castle_in_check", "4r2k/8/8/8/8/8/8/4K2R w K - 0 1"),
   ("castle_missing_rook", "4k3/8/8/8/8/8/8/4K3 w K - 0 1"),
   ("promotion_ready", "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1"),
   ("stalemate", "k7/8/1QK5/8/8/8/8/8 b - - 0 1"),
   ("checkmate", "7k/6Q1/6K1/8/8/8/8/8 b - - 0 1"),
   ("pinned_knight", "4r2k/8/8/8/8/8/4N3/4K3 w - - 0 1"),
   ("king_into_attack", "3r3k/8/8/8/8/8/8/4K3 w - - 0 1"),
   ("draw50_ready", "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 100 1")]

def fixtureFen (name : String) : String :=
  match (fixtureDefs.find? (fun p => p.1 == name)) with
  | some p => p.2
  | none => ""

def testFen : String :=
  "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"

def scriptedGames : List (String × String × List (Nat × Nat × Nat)) :=
  [("fools_mate", testFen,
    [(13, 21, 0), (52, 36, 0), (14, 30, 0), (59, 31, 0)]),
   ("scholars_mate", testFen,
    [(12, 28, 0), (52, 36, 0), (5, 26, 0), (57, 42, 0),
     (3, 39, 0), (62, 45, 0), (39, 53, 0)]),
   ("castling_game", testFen,
    [(12, 28, 0), (52, 36, 0), (6, 21, 0), (51, 43, 0),
     (5, 12, 0), (58, 44, 0), (4, 6, 0), (57, 42, 0),
     (8, 16, 0), (59, 51, 0), (9, 17, 0), (60, 58, 0)]),
   ("en_passant_game", testFen,
    [(12, 28, 0), (48, 40, 0), (28, 36, 0), (51, 35, 0), (36, 43, 0)]),
   ("check_evasion", testFen,
    [(12, 28, 0), (52, 36, 0), (3, 39, 0), (57, 42, 0),
     (39, 53, 0), (60, 53, 0)]),
   ("promotion_push", "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1",
    [(48, 56, 5), (57, 56, 0)]),
   ("promotion_capture", "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1",
    [(48, 57, 5)])]

def sqVal (n : Nat) : Square :=
  ⟨n % 64, Nat.mod_lt n (by decide)⟩

def mkRawMove (frm dst promo : Nat) (capture castling ep : Bool) : ChessMove :=
  let p : Promo :=
    match promo with
    | 0 => none
    | 1 => some .pawn
    | 2 => some .knight
    | 3 => some .bishop
    | 4 => some .rook
    | 5 => some .queen
    | 6 => some .king
    | _ => none
  { fromSq := sqVal frm, toSq := sqVal dst, promo := p,
    isCapture := capture, isCastling := castling, isEnPassant := ep }

def findLegal (state : State) (frm dst promo : Nat) : Option ChessMove :=
  (legalMoves state).find? (fun m =>
    m.fromSq.val == frm && m.toSq.val == dst &&
      (match m.promo with
       | none => promo == 0
       | some k => k.toByte.toNat == promo))

structure ApplyCase where
  name : String
  fen : String
  fromSq : Nat
  toSq : Nat
  promo : Nat
  capture : Bool
  castling : Bool
  enPassant : Bool

def applyCases : List ApplyCase :=
  let initial := testFen
  [{ name := "empty_source", fen := initial, fromSq := 20, toSq := 28, promo := 0,
     capture := false, castling := false, enPassant := false },
   { name := "wrong_turn", fen := initial, fromSq := 48, toSq := 40, promo := 0,
     capture := false, castling := false, enPassant := false },
   { name := "blocked_rook", fen := initial, fromSq := 0, toSq := 24, promo := 0,
     capture := false, castling := false, enPassant := false },
   { name := "illegal_pawn_diag", fen := initial, fromSq := 12, toSq := 19, promo := 0,
     capture := false, castling := false, enPassant := false },
   { name := "pinned_knight", fen := "4r2k/8/8/8/8/8/4N3/4K3 w - - 0 1",
     fromSq := 12, toSq := 29, promo := 0, capture := false, castling := false,
     enPassant := false },
   { name := "king_into_attack", fen := "3r3k/8/8/8/8/8/8/4K3 w - - 0 1",
     fromSq := 4, toSq := 3, promo := 0, capture := false, castling := false,
     enPassant := false },
   { name := "castling_missing_rights", fen := "4k3/8/8/8/8/8/8/4K2R w - - 0 1",
     fromSq := 4, toSq := 6, promo := 0, capture := false, castling := true,
     enPassant := false },
   { name := "castling_through_check", fen := "k4r2/8/8/8/8/8/8/4K2R w K - 0 1",
     fromSq := 4, toSq := 6, promo := 0, capture := false, castling := true,
     enPassant := false },
   { name := "wrong_promo", fen := "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1",
     fromSq := 48, toSq := 56, promo := 0, capture := false, castling := false,
     enPassant := false },
   { name := "ep_not_available", fen := "4k3/8/8/3pP3/8/8/8/4K3 w - - 0 1",
     fromSq := 36, toSq := 43, promo := 0, capture := true, castling := false,
     enPassant := true },
   { name := "flag_quirk_castling_false",
     fen := "r3k2r/8/8/8/8/8/8/R3K2R w KQkq - 0 1",
     fromSq := 4, toSq := 6, promo := 0, capture := false, castling := false,
     enPassant := false }]

def buildReport : List String :=
  let newState := State.new
  let newMoves := legalMoves newState
  let hdr := ["ldlt-chess conformance report v1"]
  let newLine :=
    [s!"new state={stateKey newState} legal={newMoves.length} moves={moveListKey newMoves}"]
  let listingLines := fixtureDefs.flatMap (fun (name, fen) =>
    let parsed := parseFen fen
    let moves := legalMoves parsed
    let updated := updateStatus parsed
    [s!"listing name={name} parsed={stateKey parsed} updated={stateKey updated} legal={moves.length} moves={moveListKey moves}"])
  let perftSpecs : List (String × String × List Nat) :=
    [("initial", fixtureFen "initial", [1, 2, 3, 4]),
     ("kiwipete", fixtureFen "kiwipete", [1, 2, 3]),
     ("endgame_ep", fixtureFen "endgame_ep", [1, 2, 3, 4]),
     ("promo_pos4", fixtureFen "promo_pos4", [1, 2, 3]),
     ("promo_pos5", fixtureFen "promo_pos5", [1, 2, 3]),
     ("ep_ready", fixtureFen "ep_ready", [1, 2, 3, 4]),
     ("castle_both_white", fixtureFen "castle_both_white", [1, 2]),
     ("promotion_ready", fixtureFen "promotion_ready", [1, 2, 3]),
     ("stalemate", fixtureFen "stalemate", [1]),
     ("checkmate", fixtureFen "checkmate", [1])]
  let perftLines := perftSpecs.flatMap (fun (name, fen, depths) =>
    let state := parseFen fen
    depths.map (fun depth =>
      let nodes := perft state depth
      s!"perft fixture={name} depth={depth} nodes={nodes}"))
  let scriptLines := scriptedGames.flatMap (fun (name, fen, movesSpec) =>
    let state0 := parseFen fen
    let legal0 := legalMoves state0
    let startLine :=
      s!"script game={name} initial state={stateKey state0} legal={legal0.length} moves={moveListKey legal0}"
    let rec run (idx : Nat) (state : State) (specs : List (Nat × Nat × Nat)) :
        List String × State :=
      match specs with
      | [] => ([], state)
      | (frm, dst, promo) :: rest =>
          let found := findLegal state frm dst promo
          let (applied, usedKey, next) :=
            match found with
            | some m =>
                let (ok, nxt) := applyMove state m
                (ok, moveKey m, nxt)
            | none =>
                let m := mkRawMove frm dst promo false false false
                (false, moveKey m, state)
          let legal := legalMoves next
          let line :=
            s!"script game={name} step={idx + 1} found={boolStr found.isSome} applied={boolStr applied} req={frm}->{dst}/p{promo} move={usedKey} state={stateKey next} legal={legal.length}"
          let (restLines, finalState) := run (idx + 1) next rest
          (line :: restLines, finalState)
    let (stepLines, finalState) := run 0 state0 movesSpec
    let finalLegal := legalMoves finalState
    let finalLine :=
      s!"script game={name} final state={stateKey finalState} legal={finalLegal.length} moves={moveListKey finalLegal}"
    startLine :: (stepLines ++ [finalLine]))
  let applyLines := applyCases.map (fun c =>
    let state := parseFen c.fen
    let m := mkRawMove c.fromSq c.toSq c.promo c.capture c.castling c.enPassant
    let before := stateKey state
    let (accepted, next) := applyMove state m
    let after := stateKey next
    s!"apply case={c.name} requested={moveKey m} accepted={boolStr accepted} unchanged={boolStr (before == after)} state={after}")
  let treeSpecs : List (String × String × Nat) :=
    [("initial", fixtureFen "initial", 3),
     ("kiwipete", fixtureFen "kiwipete", 2),
     ("ep_ready", fixtureFen "ep_ready", 2)]
  let treeLines := treeSpecs.map (fun (name, fen, depth) =>
    let state := parseFen fen
    let (nodes, digest) := treeDigest state depth
    s!"tree_digest fixture={name} depth={depth} nodes={nodes} digest={hexU64 digest}")
  hdr ++ newLine ++ listingLines ++ perftLines ++ scriptLines ++ applyLines ++ treeLines

end ChessConformance

def main : IO Unit := do
  for line in ChessConformance.buildReport do
    IO.println line
