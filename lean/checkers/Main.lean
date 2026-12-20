import Std
import LdltCheckers

/-!
# Rust/Lean conformance oracle for `ldlt-checkers`

Emits a deterministic report covering constants, coordinate geometry, the
initial position, difficulty metadata, terminal-status fixtures, evaluation,
scripted state fixtures with complete legal-move lists, every legal hop
applied to each fixture, an exhaustive 32×32 hop matrix digest per fixture,
scripted traces (openings, mandatory multi-jumps, crowning, draw rule,
terminal rejection), raw out-of-range lookups, and perft counts/digests from
the initial position.

`rust_conformance/src/main.rs` emits the exact same report directly from the
Rust crate; `check_conformance.sh` diffs the two outputs byte for byte.
-/

open LdltCheckers

namespace CheckersConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def optFinStr : Option (Fin 32) → String
  | none => "-"
  | some sq => toString sq.val

def sq (n : Nat) : Fin 32 :=
  ⟨n % 32, Nat.mod_lt n (by decide)⟩

def boardStr (b : Board) : String :=
  String.ofList ((List.finRange 32).map (fun s => (b s).symbol))

def stateKey (s : State) : String :=
  s!"board={boardStr s.board}|turn={Player.symbol s.turn}|cont={optFinStr s.mustContinueFrom}|hm={s.halfMovesNoProgress}|mc={s.moveCount}|winner={Winner.symbol s.winner}"

def resultStr (r : ApplyResult) : String :=
  s!"valid={boolStr r.valid}|jump={boolStr r.isJump}|crowned={boolStr r.crowned}|cont={boolStr r.canContinueJump}|complete={boolStr r.turnComplete}"

def legalToken (ms : List Move) : String :=
  if ms.isEmpty then "-" else String.intercalate "," (ms.map Move.label)

def countsStr (s : State) : String :=
  let (r, b) := s.pieceCounts
  s!"{r},{b}"

def kingsStr (s : State) : String :=
  let (r, b) := s.kingCounts
  s!"{r},{b}"

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexFixed (digits : Nat) (n : Nat) : String :=
  let rec go (m : Nat) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => go (m / 16) k (hexDigit (m % 16) :: acc)
  String.ofList (go n digits [])

def hexU32 (x : UInt32) : String := "0x" ++ hexFixed 8 x.toNat

def hexU64 (x : UInt64) : String := "0x" ++ hexFixed 16 x.toNat

def hashHex (s : State) : String := hexU32 (stateHash s)

/-! ## FNV-1a 64-bit digest used for matrices and perft leaves -/

def fnv64Init : UInt64 := 0xcbf29ce484222325

def fnv64Step (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * 0x100000001b3

def fnv64String (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl fnv64Step h

def fnv64Line (h : UInt64) (s : String) : UInt64 :=
  fnv64String (fnv64String h s) "\n"

/-! ## Board and state construction helpers -/

def boardWith (entries : List (Nat × Piece)) : Board :=
  entries.foldl (fun b (n, p) => Board.set b (sq n) p) Board.empty

def emptyBoard : Board := Board.empty

def mkState (board : Board) (turn : Player) (cont : Option (Fin 32))
    (hm mc : Nat) (winner : Winner) : State :=
  { board := board, turn := turn, mustContinueFrom := cont,
    halfMovesNoProgress := hm, moveCount := mc, winner := winner }

def mandatoryState : State :=
  mkState (boardWith [(22, .redMan), (27, .redMan), (17, .blackMan), (9, .blackMan)])
    .red none 0 0 .ongoing

def crowningJumpState : State :=
  mkState (boardWith [(10, .redMan), (6, .blackMan), (5, .blackMan)])
    .red none 0 0 .ongoing

def crowningStepState : State :=
  mkState (boardWith [(5, .redMan), (31, .blackKing)])
    .red none 50 7 .ongoing

def kingJumpsState : State :=
  mkState (boardWith [(14, .redKing), (9, .blackMan), (10, .blackMan),
                       (17, .blackMan), (18, .blackMan)])
    .red none 0 0 .ongoing

def requiredLockState : State :=
  mkState (boardWith [(22, .redMan), (27, .redMan), (17, .blackMan), (23, .blackMan)])
    .red (some (sq 27)) 0 0 .ongoing

def terminalRejectState : State :=
  mkState (boardWith [(20, .redMan), (0, .blackMan)])
    .red none 0 5 .redWins

def drawReadyState : State :=
  mkState (boardWith [(30, .redKing), (0, .blackKing)])
    .red none 79 42 .ongoing

def manResetState : State :=
  mkState (boardWith [(20, .redMan), (0, .blackMan)])
    .red none 50 3 .ongoing

def counterBoundaryState : State :=
  mkState (boardWith [(30, .redKing), (0, .blackKing)])
    .red none 65535 4294967295 .ongoing

def blockedBoard : Board :=
  boardWith [(4, .redMan), (5, .redMan), (0, .blackMan), (1, .blackMan)]

def redOnlyBoard : Board :=
  boardWith [(20, .redMan)]

def blackOnlyBoard : Board :=
  boardWith [(0, .blackMan)]

def stateFixtures : List (String × State) :=
  [ ("initial", State.new)
  , ("mandatory_capture", mandatoryState)
  , ("crowning_jump", crowningJumpState)
  , ("crowning_step", crowningStepState)
  , ("king_jumps", kingJumpsState)
  , ("required_lock", requiredLockState)
  , ("terminal_reject", terminalRejectState)
  , ("draw_ready", drawReadyState)
  , ("man_reset", manResetState)
  , ("counter_boundary", counterBoundaryState) ]

/-! ## Report sections -/

def constantLines : List String :=
  [ s!"constants empty=0 red_man=1 red_king=2 black_man=-1 black_king=-2 player_red=1 player_black=-1 draw_half_moves={DRAW_RULE_HALF_MOVES} max_legal_moves={MAX_LEGAL_MOVES}"
  , s!"weights man={WEIGHT_MAN} king={WEIGHT_KING} back={BONUS_BACK_RANK} center={BONUS_CENTER} advanced={BONUS_ADVANCED_RANK} edge={PENALTY_EDGE}" ]

def geometryLines : List String :=
  (List.range 32).map (fun i =>
    let s := sq i
    let (r, c) := indexToCoord i
    let idx := match coordToIndex r c with | some q => toString q.val | none => "none"
    let dark := boolStr (isDarkSquare r c)
    let nn := match notationToIndex (indexToNotation i) with
      | some q => toString q.val | none => "none"
    s!"coord i={i} row={r} col={c} dark={dark} idx={idx} not={i + 1}->{nn} center={boolStr (isCenterSquare s)} edge={boolStr (isEdgeSquare s)}")
  ++
  [ "coord_invalid row=0 col=0 dark=false idx=none"
  , "coord_invalid row=8 col=1 dark=false idx=none"
  , "coord_invalid row=1 col=7 dark=false idx=none"
  , "notation notation=0 -> none"
  , "notation notation=33 -> none" ]

def initialLines : List String :=
  let s := State.new
  let legal := s.legalMoves
  [ s!"initial state={stateKey s}|hash={hashHex s}|counts={countsStr s}|kings={kingsStr s}|legal_len={legal.length}|legal={legalToken legal}" ]
  ++ legal.zipIdx.map (fun (mv, idx) =>
      s!"initial legal idx={idx} move={mv.label}")

def difficultyName : Difficulty → String
  | .easy => "easy" | .medium => "medium" | .hard => "hard"

def difficultyLines : List String :=
  let ds : List Difficulty := [.easy, .medium, .hard]
  ds.map (fun d =>
    s!"difficulty name={difficultyName d} depth={Difficulty.depth d} quiescence={boolStr (Difficulty.quiescence d)} max_q={Difficulty.maxQPly d} label={Difficulty.label d} next={difficultyName (Difficulty.next d)}")
  ++
  [ (-5 : Int), 0, 1, 2, 3, 255 ].map (fun v =>
    let d := Difficulty.fromI32 v
    s!"difficulty_from value={v} -> {difficultyName d}")

def gameOverFixtures : List (String × Board × Player × Nat) :=
  [ ("initial_red_0", initialBoard, .red, 0)
  , ("initial_red_79", initialBoard, .red, 79)
  , ("initial_red_80", initialBoard, .red, 80)
  , ("initial_black_80", initialBoard, .black, 80)
  , ("empty_red_0", emptyBoard, .red, 0)
  , ("empty_black_0", emptyBoard, .black, 0)
  , ("empty_red_80", emptyBoard, .red, 80)
  , ("red_only_red_0", redOnlyBoard, .red, 0)
  , ("black_only_red_0", blackOnlyBoard, .red, 0)
  , ("blocked_red_0", blockedBoard, .red, 0)
  , ("blocked_black_0", blockedBoard, .black, 0)
  , ("black_only_red_80", blackOnlyBoard, .red, 80) ]

def gameOverLines : List String :=
  gameOverFixtures.map (fun (name, board, p, h) =>
    let w := checkGameOver board p h
    s!"gameover name={name} board={boardStr board} player={Player.symbol p} half={h} -> winner={Winner.symbol w}")

def evalFixtures : List (String × Board) :=
  [ ("initial", initialBoard)
  , ("mandatory", mandatoryState.board)
  , ("crowning_jump", crowningJumpState.board)
  , ("crowning_step", crowningStepState.board)
  , ("king_jumps", kingJumpsState.board)
  , ("empty", emptyBoard)
  , ("blocked_red", blockedBoard) ]

def evalLines : List String :=
  evalFixtures.map (fun (name, b) =>
    let r := evaluateBoard b .red
    let bl := evaluateBoard b .black
    s!"eval name={name} red={r} black={bl} neg_ok={boolStr (bl == -r)}")

def fixtureSummaryLines : List String :=
  stateFixtures.flatMap (fun (name, s) =>
    let legal := s.legalMoves
    let head :=
      s!"fixture {name} state={stateKey s}|hash={hashHex s}|counts={countsStr s}|kings={kingsStr s}|legal_len={legal.length}|legal={legalToken legal}"
    let applies :=
      legal.zipIdx.map (fun (mv, idx) =>
        let (ns, res) := applyHop s mv.fromSq mv.toSq
        s!"fixture {name} apply idx={idx} move={mv.label} -> {resultStr res}|next={stateKey ns}|next_hash={hashHex ns}")
    head :: applies)

structure MatrixAcc where
  h : UInt64
  valid : Nat
  invalid : Nat

def matrixStep (s : State) (acc : MatrixAcc) (f t : Nat) : MatrixAcc :=
  let (ns, res) := applyHop s (sq f) (sq t)
  let h' := fnv64String acc.h s!"{f}>{t}|{resultStr res}|{stateKey ns}|{hashHex ns}\n"
  if res.valid then
    { h := h', valid := acc.valid + 1, invalid := acc.invalid }
  else
    { h := h', valid := acc.valid, invalid := acc.invalid + 1 }

def matrixLines : List String :=
  stateFixtures.map (fun (name, s) =>
    let acc := (List.range 32).foldl (fun acc f =>
      (List.range 32).foldl (fun acc t => matrixStep s acc f t) acc)
      { h := fnv64Init, valid := 0, invalid := 0 }
    s!"matrix {name} cases=1024 valid={acc.valid} invalid={acc.invalid} fnv={hexU64 acc.h}")

def traceStartLine (name : String) (s : State) : String :=
  let legal := s.legalMoves
  s!"trace {name} start state={stateKey s}|hash={hashHex s}|counts={countsStr s}|kings={kingsStr s}|legal_len={legal.length}|legal={legalToken legal}"

def traceLines (name : String) (initial : State) (actions : List (Nat × Nat)) : List String :=
  let rec go (s : State) (steps : List (Nat × Nat)) (idx : Nat) : List String :=
    match steps with
    | [] => []
    | (f, t) :: rest =>
        let (ns, res) := applyHopNat s f t
        let legal := ns.legalMoves
        let line :=
          s!"trace {name} step={idx} hop={f}->{t} -> {resultStr res}|next={stateKey ns}|next_hash={hashHex ns}|legal_len={legal.length}|legal={legalToken legal}"
        line :: go ns rest (idx + 1)
  traceStartLine name initial :: go initial actions 0

def scriptedTraces : List String :=
  traceLines "opening" State.new
    [ (20, 16), (8, 12), (21, 17), (12, 21), (17, 13), (25, 16) ]
  ++ traceLines "mandatory_multi_jump" mandatoryState
    [ (27, 23), (22, 13), (27, 23), (13, 6), (6, 1) ]
  ++ traceLines "crowning_jump_terminates" crowningJumpState
    [ (10, 1), (5, 9), (1, 5) ]
  ++ traceLines "crowning_step" crowningStepState
    [ (5, 1), (31, 27) ]
  ++ traceLines "draw_rule" drawReadyState
    [ (30, 25), (0, 4) ]
  ++ traceLines "man_reset" manResetState
    [ (20, 16), (0, 4) ]
  ++ traceLines "terminal_reject" terminalRejectState
    [ (20, 16) ]
  ++ traceLines "required_lock" requiredLockState
    [ (22, 13), (27, 18), (17, 26) ]

def rawApplyPairs : List (Nat × Nat) :=
  [ (0, 0), (7, 7), (20, 16), (32, 32), (255, 255), (32, 0), (0, 32) ]

def rawApplyLines : List String :=
  rawApplyPairs.map (fun (f, t) =>
    let (ns, res) := applyHopNat State.new f t
    s!"raw_apply hop={f}->{t} -> {resultStr res}|next={stateKey ns}|next_hash={hashHex ns}")

def pieceLookupIndices : List Nat :=
  (List.range 36) ++ [255]

def pieceLookupLines : List String :=
  pieceLookupIndices.map (fun i =>
    let jumps := getPieceJumpsNat initialBoard i .red
    let steps := getPieceStepsNat initialBoard i .red
    s!"piece_lookup from={i} jumps={jumps.length}:{legalToken jumps} steps={steps.length}:{legalToken steps}")

/-! ## Perft from the initial position -/

def perftCount (s : State) (depth : Nat) : Nat :=
  match depth with
  | 0 => 1
  | d + 1 =>
      s.legalMoves.foldl (fun acc mv =>
        acc + perftCount (applyChosen s mv).1 d) 0

def perftLines : List String :=
  (List.range 5).map (fun k =>
    let d := k + 1
    let n := perftCount State.new d
    s!"perft depth={d} count={n}")

def perftDigestFrom (s : State) (depth : Nat) (h : UInt64) : UInt64 × Nat :=
  match depth with
  | 0 => (fnv64Line h (stateKey s), 1)
  | d + 1 =>
      s.legalMoves.foldl (fun (acc : UInt64 × Nat) mv =>
        let (h', c') := perftDigestFrom (applyChosen s mv).1 d acc.1
        (h', acc.2 + c')) (h, 0)

def perftDigestLines : List String :=
  let (h, c) := perftDigestFrom State.new 4 fnv64Init
  [ s!"perft_digest depth=4 count={c} fnv={hexU64 h}" ]

def main : IO Unit := do
  let progress := (← IO.getEnv "CHECKERS_PROGRESS").isSome
  let emit (name : String) (f : Unit → List String) : IO Unit := do
    if progress then
      IO.eprintln name
      (← IO.getStderr).flush
    for line in f () do
      IO.println line
  IO.println "checkers_conformance v1"
  emit "constants" (fun _ => constantLines)
  emit "geometry" (fun _ => geometryLines)
  emit "initial" (fun _ => initialLines)
  emit "difficulty" (fun _ => difficultyLines)
  emit "gameover" (fun _ => gameOverLines)
  emit "eval" (fun _ => evalLines)
  emit "fixtures" (fun _ => fixtureSummaryLines)
  emit "matrices" (fun _ => matrixLines)
  emit "traces" (fun _ => scriptedTraces)
  emit "raw_apply" (fun _ => rawApplyLines)
  emit "piece_lookup" (fun _ => pieceLookupLines)
  emit "perft" (fun _ => perftLines)
  emit "perft_digest" (fun _ => perftDigestLines)

end CheckersConformance

def main : IO Unit := CheckersConformance.main
