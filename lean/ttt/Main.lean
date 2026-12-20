import Std
import LdltTtt

/-!
# Rust/Lean conformance oracle for `ldlt-ttt`

This executable emits a deterministic report over:

1. the exhaustive reachable single-round state/transition graph (both X-first
   and O-first rounds), and
2. a set of scripted best-of-N match transcripts covering clinches, draws,
   alternation, rejects, reset, and round configuration.

`rust_conformance` in `lean/ttt/rust_conformance` produces the same report directly
from the Rust crate; `check_conformance.sh` diffs the two outputs.
-/

open LdltTtt

namespace Conformance

def markChar : Mark → Char
  | .X => 'X'
  | .O => 'O'

def roundStatusChar : RoundStatus → Char
  | .inProgress => '?'
  | .xWins => 'X'
  | .oWins => 'O'
  | .draw => 'D'

def matchStatusString : MatchStatus → String
  | .inProgress => "in_progress"
  | .xWins => "x_wins"
  | .oWins => "o_wins"
  | .draw => "draw"

def roundRejectString : RoundReject → String
  | .roundOver => "round_over"
  | .outOfRange => "out_of_range"
  | .occupied => "occupied"

def rejectString : Reject → String
  | .matchOver => "match_over"
  | .roundOver => "round_over"
  | .roundInProgress => "round_in_progress"
  | .outOfRange => "out_of_range"
  | .occupied => "occupied"

def winLineString : Option WinLine → String
  | none => "-"
  | some l => s!"{l.a.val},{l.b.val},{l.c.val}"

def roundKey (r : Round) : String :=
  s!"{r.boardString}|turn|{markChar r.turn}|status|{r.status.asString}|ply|{r.ply}|win|{winLineString r.winningLine}|legal|{Round.legalMask r}|hash|{hex16 r.stateHash}"

def resultChar : Option RoundStatus → String
  | none => "-"
  | some s => s!"{roundStatusChar s}"

def gameKey (g : Game) : String :=
  let s := g.score
  let rs := g.results.foldl (fun acc r => acc ++ resultChar r) ""
  s!"rounds={g.rounds}|status={matchStatusString g.status}|completed={g.completedRounds}|score={s.x}:{s.o}:{s.draws}|results={rs}|round_number={g.roundNumber}|remaining={g.remainingRounds}|win_target={g.winTarget}|round={roundKey g.round}|hash|{hex16 g.stateHash}"

def actionString : Action → String
  | .place sq => s!"place {sq}"
  | .nextRound => "next_round"
  | .reset => "reset"

def actionOutcome (g : Game) (a : Action) : String :=
  match g.apply a with
  | .ok g' => s!"ok {gameKey g'}"
  | .error e => s!"err {rejectString e}"

def roundTransition (r : Round) (sq : Nat) : String :=
  match r.place sq with
  | .ok r' => s!"ok {roundKey r'}"
  | .error e => s!"err {roundRejectString e}"

def roundLine (r : Round) : String :=
  let outcomes := (List.range 9).map (fun sq => s!"{sq}:{roundTransition r sq}")
  s!"{roundKey r}||{String.intercalate ";" outcomes}"

def successors (r : Round) : List Round :=
  (List.range 9).filterMap (fun sq =>
    match r.place sq with
    | .ok r' => some r'
    | .error _ => none)

/-- Breadth-first walk of all reachable round states, preserving a canonical
serialized line for every unique state. -/
partial def collectRoundLines
    (queue : List Round) (seen : Std.HashSet String) (lines : List String) :
    List String :=
  match queue with
  | [] => lines
  | r :: rest =>
    let key := roundKey r
    let line := roundLine r
    let seen1 := seen.insert key
    let step := successors r |>.foldl
      (fun (q, s) r' =>
        let k := roundKey r'
        if s.contains k then (q, s)
        else (q ++ [r'], s.insert k))
      (rest, seen1)
    collectRoundLines step.1 step.2 (line :: lines)

def bfCollect (start : Round) : List String :=
  collectRoundLines [start] ∅ []

def fnvLines (lines : List String) : Nat :=
  lines.foldl (fun h line => fnv1a64StringFrom h (line ++ "\n")) fnvOffsetBasis

/-! ## Scripted match traces -/

def drawRoundActions : List Action :=
  [0, 1, 2, 4, 3, 5, 7, 6, 8].map Action.place

def xRoundActions (opener : Mark) : List Action :=
  if opener = .X then
    [0, 3, 1, 4, 2].map Action.place
  else
    [3, 0, 4, 1, 8, 2].map Action.place

def xRoundFromCurrent (g : Game) : List Action :=
  xRoundActions g.round.turn

def runTrace (name : String) (initial : Game) :
    List Action → List String → List String
  | [], acc => acc.reverse
  | a :: rest, acc =>
    let outcome := actionOutcome initial a
    let step := s!"trace {name} {actionString a} -> {outcome}"
    match initial.apply a with
    | .ok g' => runTrace name g' rest (step :: acc)
    | .error _ => runTrace name initial rest (step :: acc)

def trace (name : String) (rounds : Nat) (actions : List Action) : List String :=
  match Game.new? rounds with
  | .error _ => [s!"trace {name}: new_error"]
  | .ok initial =>
    s!"trace {name} start {gameKey initial}" :: runTrace name initial actions []

def scriptedTraces : List String :=
  -- X clinches a best-of-3 match in two rounds.
  trace "best_of_3_x_clinch" 3
    (xRoundActions .X ++ [.nextRound] ++ xRoundActions .O)
  -- Three drawn rounds produce a match draw.
  ++ trace "best_of_3_draw" 3
    (drawRoundActions ++ [.nextRound] ++
     drawRoundActions ++ [.nextRound] ++ drawRoundActions)
  -- One win plus two draws is a majority win for X.
  ++ trace "best_of_3_win_and_draws" 3
    (xRoundActions .X ++ [.nextRound] ++
     drawRoundActions ++ [.nextRound] ++ drawRoundActions)
  -- Rejections: occupied, out of range, place after round, next round early,
  -- actions after match over, and reset returning to a fresh match.
  ++ trace "rejections_and_reset" 1
    ( [.place 4, .place 4, .place 9, .nextRound]
      ++ xRoundActions .X
      ++ [.place 8, .nextRound]
      ++ [.reset, .place 0] )
  -- A ten-round format shows early clinch with unplayed remainder.
  ++ trace "best_of_10_clinch" 10
    ( (xRoundActions .X ++ [.nextRound]) ++
      (xRoundActions .O ++ [.nextRound]) ++
      (xRoundActions .X ++ [.nextRound]) ++
      (xRoundActions .O ++ [.nextRound]) ++
      (xRoundActions .X ++ [.nextRound]) ++
      xRoundActions .O )

def apiReport : List String :=
  let newResults := [0, 1, 3, 10, 11].map (fun rounds =>
    match Game.new? rounds with
    | .ok g => s!"new {rounds} ok {gameKey g}"
    | .error _ => s!"new {rounds} err rounds_out_of_range")
  let base := match Game.new? 3 with
    | .ok g => g
    | .error _ => Game.fromRounds 3
  let resetResults := [0, 1, 3, 10, 11].map (fun rounds =>
    match base.resetWithRounds rounds with
    | .ok g => s!"reset_with_rounds {rounds} ok {gameKey g}"
    | .error _ => s!"reset_with_rounds {rounds} err rounds_out_of_range")
  newResults ++ resetResults

def singleRoundLines : List String :=
  let a := bfCollect Round.new
  let b := bfCollect (Round.newWithFirst .O)
  let sorted := List.mergeSort (a ++ b)
  sorted

def report : String :=
  let lines := singleRoundLines
  let digest := fnvLines lines
  let header :=
    [ s!"contract_fingerprint {hex16 contractFingerprint}",
      s!"single_round_states {lines.length}",
      s!"single_round_fnv {digest}" ]
  let traces := scriptedTraces ++ apiReport
  String.intercalate "\n" (header ++ traces ++ [""])

end Conformance

def main : IO Unit := do
  let verbose ← IO.getEnv "TTT_CONFORMANCE_VERBOSE"
  match verbose with
  | some _ =>
    for line in Conformance.singleRoundLines do
      IO.println line
    IO.println Conformance.report
  | none =>
    IO.println Conformance.report
