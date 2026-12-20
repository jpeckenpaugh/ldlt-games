import Std
import Theseus

/-!
# Lean conformance oracle for `ldlt-theseus`

Produces a deterministic report from the Lean model:
- direction/cell/maze configuration vectors (including reconfigured walls),
- exhaustive one-step `apply` and `autopilotStep` transitions over canonical
  states (4/5 mazes x memory patterns x 25 positions x modes x turns),
- post-entry states (just-entered/entry-lock), generated entry-lock matrix,
  timeout-threshold matrix, and solved-state absorption matrix,
- deterministic SplitMix64 vectors, random-policy action vectors,
- scripted action/autopilot/mode/reset/random/policy transcripts,
- an independent determinism check.

`lean/theseus/rust_conformance` emits the same report directly from the
`ldlt-theseus` crate; `check_conformance.sh` diffs the two byte for byte.
-/

open LdltTheseus

namespace TheseusConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def bitStr (b : Bool) : String := if b then "1" else "0"

def dirLetter : Direction → String
  | .north => "N"
  | .east => "E"
  | .south => "S"
  | .west => "W"

def modeStr : Mode → String
  | .explore => "explore"
  | .goal => "goal"

def statusStr : Status → String
  | .running => "running"
  | .solved => "solved"

def turnStr : TurnDirection → String
  | .clockwise => "cw"
  | .counterClockwise => "ccw"

def optDirStr : Option Direction → String
  | some d => dirLetter d
  | none => "-"

def cellOf (n : Nat) : Cell :=
  match Cell.fromIndex? n with
  | some c => c
  | none => (0 : Cell)

def optCellStr : Option Cell → String
  | some c => toString c.val
  | none => "-"

def resultString (r : StepResult) : String :=
  s!"valid={boolStr r.valid}|moved={boolStr r.moved}|bumped={boolStr r.bumped}|reached={boolStr r.reachedGoal}|timedout={boolStr r.timedOut}|from={r.fromCell.val}|to={r.toCell.val}|dir={dirLetter r.direction}|mode={modeStr r.mode}|status={statusStr r.status}|adv={boolStr r.advanced}"

def memoryString (t : Theseus) : String :=
  String.intercalate "" ((List.finRange N_CELLS).map (fun c => dirLetter (t.memory c)))

def boolMaskString (xs : List Bool) : String :=
  String.intercalate "" (xs.map bitStr)

def obsString (t : Theseus) : String :=
  String.intercalate "," t.observationTokens

def compactStateString (t : Theseus) : String :=
  s!"maze={t.maze.horizontalMask}:{t.maze.verticalMask}|mem={memoryString t}|pos={t.pos.val}|head={dirLetter t.heading}|goal={t.goal.val}|mode={modeStr t.mode}|entry={optDirStr t.entry}|lock={bitStr t.entryLock}|just={bitStr t.justEntered}|gm={t.goalMoves}|rm={t.runMoves}|status={statusStr t.status}|turn={turnStr t.turn}|key={t.stateKey}|am={boolMaskString t.actionMask}|om={boolMaskString t.openMask}"

def fullStateString (t : Theseus) : String :=
  compactStateString t ++ "|obs=" ++ obsString t

def summaryOptionString : Option RunSummary → String
  | none => "none"
  | some s =>
      s!"some(steps={s.steps},moves={s.moves},bumps={s.bumps},timeouts={s.timeouts})"

def optionNatString : Option Nat → String
  | none => "none"
  | some n => s!"some({n})"

def autoField (t : Theseus) : String :=
  match t.autopilotStep with
  | none => "auto=none|next=" ++ compactStateString t
  | some (t', r) =>
      "auto=some(" ++ resultString r ++ ")|next=" ++ compactStateString t'

/-! ## FNV-1a 64-bit line digest -/

def fnvInit : UInt64 := 0xcbf29ce484222325

def fnvStep (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * 0x100000001b3

def fnvString (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl fnvStep h

def fnvLine (h : UInt64) (s : String) : UInt64 :=
  fnvString (fnvString h s) "\n"

def digestLines (lines : List String) : UInt64 :=
  lines.foldl fnvLine fnvInit

/-! ## Named mazes and canonical state construction -/

def reconfiguredMaze : Maze :=
  let m1 := Maze.openMaze.setWall (cellOf 0) .north false
  let m2 := m1.setWall (cellOf 0) .west false
  let m3 := m2.setWall (cellOf 6) .east true
  let m4 := m3.toggleWall (cellOf 12) .south
  let m5 := m4.toggleWall (cellOf 18) .north
  let m6 := m5.setWall (cellOf 4) .south true
  let m7 := m6.setWall (cellOf 20) .east false
  let m8 := m7.toggleWall (cellOf 24) .south
  let m9 := m8.setWall (cellOf 7) .west true
  m9.toggleWall (cellOf 18) .east

def namedMazes : List (String × Maze) :=
  [ ("open", Maze.openMaze)
  , ("boundary", Maze.boundary)
  , ("zero_masks", Maze.fromMasks 0 0)
  , ("custom", Maze.fromMasks 0x12345678 0x0abcdef1)
  , ("video1", Maze.fromMasks 0x3fa514df 0x21cfdd61)
  , ("getty", Maze.fromMasks 0x3ec5491f 0x23d6bbf1)
  , ("all_bits", Maze.fromMasks 0xffffffff 0xffffffff)
  , ("reconfigured", reconfiguredMaze) ]

def exhaustiveMazes : List (String × Maze) :=
  [ ("open", Maze.openMaze)
  , ("custom", Maze.fromMasks 0x12345678 0x0abcdef1)
  , ("video1", Maze.fromMasks 0x3fa514df 0x21cfdd61)
  , ("reconfigured", reconfiguredMaze)
  , ("all_bits", Maze.fromMasks 0xffffffff 0xffffffff) ]

def goalFixed : Cell := cellOf 12

def applyPattern (t : Theseus) (pat : Nat) : Theseus :=
  if pat = 0 then t
  else
    (List.finRange N_CELLS).foldl
      (fun t c => t.setMemory c (Direction.ofIndex (c.val % 4))) t

def canonical (maze : Maze) (pat : Nat) (pos : Cell) (mode : Mode)
    (turn : TurnDirection) : Theseus :=
  let t0 := Theseus.withTurn maze pos goalFixed turn
  let t1 :=
    match mode with
    | .explore => t0.startExplore pos
    | .goal => t0.startGoalRun pos
  applyPattern t1 pat

/-! ## Primitive vectors -/

def directionLines : List String :=
  Direction.all.map (fun d =>
    s!"direction {dirLetter d}|idx={d.index}|opp={dirLetter d.opposite}|cw={dirLetter (d.turn .clockwise)}|ccw={dirLetter (d.turn .counterClockwise)}|dr={d.deltaRow}|dc={d.deltaCol}")

def cellLines : List String :=
  (List.finRange N_CELLS).map (fun c =>
    s!"cell {c.val}|row={Cell.row c}|col={Cell.col c}|n={optCellStr (Cell.neighbor c .north)}|e={optCellStr (Cell.neighbor c .east)}|s={optCellStr (Cell.neighbor c .south)}|w={optCellStr (Cell.neighbor c .west)}")

def mazeLines : List String :=
  namedMazes.map (fun (name, m) =>
    let walls :=
      (List.finRange N_CELLS).flatMap (fun c =>
        Direction.all.map (fun d => bitStr (m.hasWall c d)))
    s!"maze {name}|h={m.horizontalMask}|v={m.verticalMask}|walls={String.intercalate "" walls}")

/-! ## Exhaustive transition families -/

def baseStates :
    List (String × Nat × Cell × Mode × TurnDirection × Theseus) :=
  exhaustiveMazes.flatMap (fun (mname, maze) =>
    [0, 1].flatMap (fun pat =>
      (List.finRange N_CELLS).flatMap (fun pos =>
        [Mode.explore, Mode.goal].flatMap (fun mode =>
          [TurnDirection.clockwise, TurnDirection.counterClockwise].map (fun turn =>
            (mname, pat, pos, mode, turn, canonical maze pat pos mode turn))))))

def applyExLines : List String :=
  baseStates.flatMap (fun (mname, pat, pos, mode, turn, st) =>
    Direction.all.map (fun d =>
      let (st', r) := st.apply (.move d)
      s!"apply_ex m={mname}|pat={pat}|pos={pos.val}|mode={modeStr mode}|turn={turnStr turn}|pre={compactStateString st}|a={dirLetter d}|r={resultString r}|next={compactStateString st'}"))

def autoExLines : List String :=
  baseStates.map (fun (mname, pat, pos, mode, turn, st) =>
    s!"auto_ex m={mname}|pat={pat}|pos={pos.val}|mode={modeStr mode}|turn={turnStr turn}|pre={compactStateString st}|{autoField st}")

def postEntryLines : List String :=
  exhaustiveMazes.flatMap (fun (mname, maze) =>
    (List.finRange N_CELLS).flatMap (fun pos =>
      Direction.all.flatMap (fun dir =>
        if maze.hasWall pos dir then []
        else
          [Mode.explore, Mode.goal].flatMap (fun mode =>
            [TurnDirection.clockwise, TurnDirection.counterClockwise].map (fun turn =>
              let base := canonical maze 1 pos mode turn
              let (mid, ar) := base.apply (.move dir)
              s!"post_entry m={mname}|pos={pos.val}|mode={modeStr mode}|turn={turnStr turn}|dir={dirLetter dir}|pre={compactStateString base}|ar={resultString ar}|mid={compactStateString mid}|{autoField mid}")))))

def entryMatrixLines : List String :=
  let center : Cell := cellOf 12
  Direction.all.flatMap (fun dir =>
    match center.neighbor dir with
    | none => []
    | some target =>
        [TurnDirection.clockwise, TurnDirection.counterClockwise].flatMap (fun turn =>
          [Mode.explore, Mode.goal].flatMap (fun mode =>
            Direction.all.map (fun stored =>
              let base0 := Theseus.withTurn Maze.openMaze center (cellOf 24) turn
              let base1 := base0.setMemory target stored
              let base2 :=
                match mode with
                | .explore => base1.startExplore center
                | .goal => base1.startGoalRun center
              let (mid, ar) := base2.apply (.move dir)
              s!"entry_matrix dir={dirLetter dir}|target={target.val}|turn={turnStr turn}|mode={modeStr mode}|stored={dirLetter stored}|pre={compactStateString base2}|ar={resultString ar}|mid={compactStateString mid}|{autoField mid}"))))

def bounceGoalState (turn : TurnDirection) (n : Nat) : Theseus :=
  let t0 := Theseus.withTurn Maze.openMaze (cellOf 0) (cellOf 24) turn
  let t1 := t0.startGoalRun (cellOf 0)
  (List.range n).foldl (fun t i =>
    let dir : Direction := if i % 2 = 0 then .east else .west
    let (t', _) := t.apply (.move dir)
    t') t1

def timeoutExLines : List String :=
  [TurnDirection.clockwise, TurnDirection.counterClockwise].flatMap (fun turn =>
    [0, 1, 24, 25, 26].map (fun n =>
      let st := bounceGoalState turn n
      s!"timeout_ex n={n}|turn={turnStr turn}|pre={compactStateString st}|{autoField st}"))

def firstOpenEdgeDirs (m : Maze) (c : Cell) :
    List Direction → Option (Cell × Direction × Cell)
  | [] => none
  | d :: rest =>
      if !m.hasWall c d then
        match c.neighbor d with
        | some to => some (c, d, to)
        | none => firstOpenEdgeDirs m c rest
      else firstOpenEdgeDirs m c rest

def firstOpenEdgeCells (m : Maze) :
    List Cell → Option (Cell × Direction × Cell)
  | [] => none
  | c :: rest =>
      match firstOpenEdgeDirs m c Direction.all with
      | some e => some e
      | none => firstOpenEdgeCells m rest

def firstOpenEdge (m : Maze) : Option (Cell × Direction × Cell) :=
  firstOpenEdgeCells m (List.finRange N_CELLS)

def solvedExLines : List String :=
  exhaustiveMazes.flatMap (fun (mname, maze) =>
    match firstOpenEdge maze with
    | none => []
    | some (src, sdir, dst) =>
        [Mode.explore, Mode.goal].flatMap (fun mode =>
          [TurnDirection.clockwise, TurnDirection.counterClockwise].flatMap (fun turn =>
            let t0 := Theseus.withTurn maze src dst turn
            let t1 :=
              match mode with
              | .explore => t0.startExplore src
              | .goal => t0.startGoalRun src
            let (solved, solveR) := t1.apply (.move sdir)
            let applyLines :=
              Direction.all.map (fun a =>
                let (t', r) := solved.apply (.move a)
                s!"solved_apply m={mname}|mode={modeStr mode}|turn={turnStr turn}|solve_dir={dirLetter sdir}|solve_r={resultString solveR}|a={dirLetter a}|r={resultString r}|next={compactStateString t'}")
            let autoLine :=
              s!"solved_auto m={mname}|mode={modeStr mode}|turn={turnStr turn}|solve_dir={dirLetter sdir}|solve_r={resultString solveR}|pre={compactStateString solved}|{autoField solved}"
            applyLines ++ [autoLine])))

/-! ## SplitMix64 and random-policy vectors -/

def splitmixSeeds : List UInt64 :=
  [0, 1, 42, 0xDEADBEEFCAFEBABE, 0xFFFFFFFFFFFFFFFF]

def splitmixLinesFor (seed : UInt64) : List String :=
  let rec go (state : UInt64) (i : Nat) (remaining : Nat) : List String :=
    match remaining with
    | 0 => []
    | r + 1 =>
        let (s, out) := Theseus.splitMixNext state
        let line := s!"rng seed={seed.toNat}|i={i}|out={out.toNat}"
        line :: go s (i + 1) r
  go seed 0 5

def splitmixLines : List String :=
  splitmixSeeds.flatMap splitmixLinesFor

def randomMazes : List (String × Maze) :=
  [("open", Maze.openMaze), ("video1", Maze.fromMasks 0x3fa514df 0x21cfdd61)]

def randomActionLines : List String :=
  randomMazes.flatMap (fun (mname, maze) =>
    (List.finRange N_CELLS).flatMap (fun pos =>
      [0, 1, 42].map (fun seed =>
        let machine := Theseus.new maze pos (cellOf 24)
        let p0 := Theseus.RandomPolicy.new (UInt64.ofNat seed)
        let (a1, p1) := p0.nextAction machine
        let (a2, _) := p1.nextAction machine
        s!"random_action m={mname}|pos={pos.val}|seed={seed}|a1={dirLetter a1.direction}|a2={dirLetter a2.direction}")))

/-! ## Scripted operations and traces -/

inductive Op where
  | apply (dir : Direction)
  | autopilot
  | startExplore (cell : Cell)
  | startGoalRun (cell : Cell)
  | placeMouse (cell : Cell)
  | resetMemory (dir : Direction)
  | setMemory (cell : Cell) (dir : Direction)
  | setWall (cell : Cell) (dir : Direction) (present : Bool)
  | toggleWall (cell : Cell) (dir : Direction)
  | setGoal (cell : Cell)
  | setTurn (turn : TurnDirection)
  | runAutoSummary (maxSteps : Nat)
  | runAutoPlain (maxSteps : Nat)
  | runPolicyCycle (maxSteps : Nat)
  | runRandom (seed : UInt64) (maxSteps : Nat)

def opString : Op → String
  | .apply d => s!"apply {dirLetter d}"
  | .autopilot => "autopilot"
  | .startExplore c => s!"start_explore {c.val}"
  | .startGoalRun c => s!"start_goal_run {c.val}"
  | .placeMouse c => s!"place_mouse {c.val}"
  | .resetMemory d => s!"reset_memory {dirLetter d}"
  | .setMemory c d => s!"set_memory {c.val} {dirLetter d}"
  | .setWall c d p => s!"set_wall {c.val} {dirLetter d} {boolStr p}"
  | .toggleWall c d => s!"toggle_wall {c.val} {dirLetter d}"
  | .setGoal c => s!"set_goal {c.val}"
  | .setTurn t => s!"set_turn {turnStr t}"
  | .runAutoSummary n => s!"run_auto_summary {n}"
  | .runAutoPlain n => s!"run_auto_plain {n}"
  | .runPolicyCycle n => s!"run_policy_cycle {n}"
  | .runRandom seed n => s!"run_random {seed.toNat} {n}"

def cycleNext (counter : Nat) (_ : Theseus) : Action × Nat :=
  (Action.move (Direction.ofIndex (counter + 1)), counter + 1)

def runOp (t : Theseus) : Op → Theseus × String
  | .apply d =>
      let (t', r) := t.apply (.move d)
      (t', resultString r)
  | .autopilot =>
      match t.autopilotStep with
      | none => (t, "none")
      | some (t', r) => (t', "some(" ++ resultString r ++ ")")
  | .startExplore c => (t.startExplore c, "ok")
  | .startGoalRun c => (t.startGoalRun c, "ok")
  | .placeMouse c => (t.placeMouse c, "ok")
  | .resetMemory d => (t.resetMemory d, "ok")
  | .setMemory c d => (t.setMemory c d, "ok")
  | .setWall c d p => (t.setWall c d p, "ok")
  | .toggleWall c d => (t.toggleWall c d, "ok")
  | .setGoal c => (t.setGoal c, "ok")
  | .setTurn turn => (t.setTurnDirection turn, "ok")
  | .runAutoSummary n =>
      let out := t.runAutopilotSummary n
      (out.2, summaryOptionString out.1)
  | .runAutoPlain n =>
      let out := t.runAutopilot n
      (out.2, optionNatString out.1)
  | .runPolicyCycle n =>
      let out := t.runPolicyWith cycleNext n 0
      (out.2.1, summaryOptionString out.1 ++ s!"|calls={out.2.2}")
  | .runRandom seed n =>
      let out := t.runRandom seed n
      (out.2, summaryOptionString out.1)

def runOps (name : String) (initial : Theseus) (ops : List Op) : List String :=
  let start := s!"trace {name} start state={fullStateString initial}"
  let rec go (idx : Nat) (t : Theseus) (rest : List Op) : List String :=
    match rest with
    | [] => []
    | op :: more =>
        let (t', out) := runOp t op
        let line :=
          s!"trace {name} {idx} {opString op} -> {out}|state={fullStateString t'}"
        line :: go (idx + 1) t' more
  start :: go 0 initial ops

def oApply (d : Direction) : Op := .apply d
def oAuto : Op := .autopilot
def oStartExplore (n : Nat) : Op := .startExplore (cellOf n)
def oStartGoal (n : Nat) : Op := .startGoalRun (cellOf n)
def oPlace (n : Nat) : Op := .placeMouse (cellOf n)
def oResetMem (d : Direction) : Op := .resetMemory d
def oSetMem (n : Nat) (d : Direction) : Op := .setMemory (cellOf n) d
def oSetWall (n : Nat) (d : Direction) (p : Bool) : Op := .setWall (cellOf n) d p
def oToggle (n : Nat) (d : Direction) : Op := .toggleWall (cellOf n) d
def oSetGoal (n : Nat) : Op := .setGoal (cellOf n)
def oSetTurn (t : TurnDirection) : Op := .setTurn t
def oRunAutoSummary (n : Nat) : Op := .runAutoSummary n
def oRunAutoPlain (n : Nat) : Op := .runAutoPlain n
def oRunPolicy (n : Nat) : Op := .runPolicyCycle n
def oRunRandom (seed : UInt64) (n : Nat) : Op := .runRandom seed n

def customMaze : Maze := Maze.fromMasks 0x12345678 0x0abcdef1
def video1Maze : Maze := Maze.fromMasks 0x3fa514df 0x21cfdd61
def gettyMaze : Maze := Maze.fromMasks 0x3ec5491f 0x23d6bbf1

def scriptedTraces : List (String × Theseus × List Op) :=
  [ ("open_action_walls",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oApply .west, oApply .north, oApply .east, oApply .east,
        oApply .north, oApply .south, oApply .west, oApply .east, oApply .south ])
  , ("turn_both_directions",
      Theseus.withTurn Maze.openMaze (cellOf 0) (cellOf 24) .counterClockwise,
      [ oApply .north, oApply .west, oApply .east, oSetTurn .clockwise,
        oApply .west, oApply .east, oAuto, oAuto, oAuto, oAuto ])
  , ("turn_cw_autopilot",
      Theseus.withTurn Maze.openMaze (cellOf 0) (cellOf 24) .clockwise,
      List.replicate 12 oAuto)
  , ("turn_ccw_autopilot",
      Theseus.withTurn Maze.openMaze (cellOf 0) (cellOf 24) .counterClockwise,
      List.replicate 12 oAuto)
  , ("goal_timeout_cycle",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oSetMem 0 .east, oSetMem 1 .south, oSetMem 6 .west, oSetMem 5 .north,
        oStartGoal 0 ] ++ List.replicate 27 oAuto)
  , ("goal_learned_video1",
      Theseus.new video1Maze (cellOf 0) (cellOf 24),
      [ oRunAutoPlain 100000, oStartGoal 0, oRunAutoSummary 1000,
        oRunAutoPlain 1000, oRunAutoSummary 0 ])
  , ("summary_quirk_running_zero",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oRunAutoSummary 0, oRunAutoSummary 1, oRunAutoPlain 0 ])
  , ("summary_quirk_solve_last",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 1),
      [ oRunAutoSummary 1, oRunAutoSummary 0, oRunAutoPlain 0, oRunAutoPlain 5 ])
  , ("policy_cycle_solve",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 1),
      [ oRunPolicy 1, oRunPolicy 0, oRunPolicy 5 ])
  , ("policy_cycle_running",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oRunPolicy 0, oRunPolicy 20 ])
  , ("random_open_seed42",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oRunRandom 42 10000, oRunRandom 42 0, oRunRandom 7 0 ])
  , ("random_small_custom",
      Theseus.new customMaze (cellOf 0) (cellOf 24),
      [ oRunRandom 42 0, oRunRandom 42 20, oRunRandom 43 20,
        oRunRandom 0xFFFFFFFFFFFFFFFF 20 ])
  , ("reset_and_mode_ops",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oApply .east, oApply .south, oSetMem 0 .west, oStartExplore 0,
        oApply .east, oStartGoal 1, oSetMem 2 .west, oPlace 2, oApply .east,
        oSetGoal 3, oApply .east, oSetMem 3 .west, oPlace 3, oSetGoal 8,
        oApply .south, oSetGoal 5, oStartExplore 8, oResetMem .north,
        oApply .north, oApply .north ])
  , ("maze_reconfigure_ops",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oSetWall 0 .north false, oApply .north, oToggle 1 .east, oApply .east,
        oApply .east, oToggle 1 .east, oApply .east, oSetWall 2 .south true,
        oApply .south, oToggle 2 .south, oApply .south, oToggle 24 .south,
        oSetTurn .counterClockwise, oResetMem .south, oApply .north ])
  , ("entry_lock_explore_match",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oSetMem 1 .south, oApply .east, oAuto, oAuto, oAuto ])
  , ("entry_lock_explore_mismatch",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oApply .east, oAuto, oAuto ])
  , ("entry_lock_goal_match",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oSetMem 1 .west, oStartGoal 0, oApply .east, oAuto, oAuto ])
  , ("entry_lock_goal_mismatch",
      Theseus.new Maze.openMaze (cellOf 0) (cellOf 24),
      [ oStartGoal 0, oApply .south, oAuto ])
  , ("timeout_boundary_24",
      bounceGoalState .clockwise 24,
      [ oAuto, oAuto, oAuto ])
  , ("timeout_boundary_25",
      bounceGoalState .clockwise 25,
      [ oAuto, oAuto ])
  , ("timeout_boundary_26",
      bounceGoalState .clockwise 26,
      [ oAuto ])
  , ("getty_maze_actions",
      Theseus.new gettyMaze (cellOf 0) (cellOf 24),
      [ oApply .east, oApply .south, oApply .south, oApply .west,
        oApply .east, oApply .north ]) ]

def scriptedLines : List String :=
  scriptedTraces.flatMap (fun (name, initial, ops) => runOps name initial ops)

def determinismLines : List String :=
  let a := (Theseus.new Maze.openMaze (cellOf 0) (cellOf 24)).runRandom 42 10000
  let b := (Theseus.new Maze.openMaze (cellOf 0) (cellOf 24)).runRandom 42 10000
  let same :=
    (summaryOptionString a.1 == summaryOptionString b.1) &&
      (fullStateString a.2 == fullStateString b.2)
  [ s!"random_determinism equal={boolStr same}|summary={summaryOptionString a.1}|state={fullStateString a.2}" ]

/-! ## Report -/

def digestSection (label : String) (lines : List String) : List String :=
  [ s!"{label} {lines.length}"
  , s!"{label}_fnv {digestLines lines}" ]

def reportLines : List String :=
  [ "theseus_conformance v1" ] ++
  digestSection "directions" directionLines ++
  digestSection "cells" cellLines ++
  digestSection "mazes" mazeLines ++
  digestSection "apply_ex" applyExLines ++
  digestSection "auto_ex" autoExLines ++
  digestSection "post_entry" postEntryLines ++
  digestSection "entry_matrix" entryMatrixLines ++
  digestSection "timeout_ex" timeoutExLines ++
  digestSection "solved_ex" solvedExLines ++
  digestSection "random_action" randomActionLines ++
  digestSection "splitmix" splitmixLines ++
  digestSection "scripted_traces" scriptedLines ++
  determinismLines ++
  splitmixLines ++
  scriptedLines

def reportString : String :=
  String.intercalate "\n" reportLines ++ "\n"

end TheseusConformance

def main : IO Unit := do
  IO.print TheseusConformance.reportString
