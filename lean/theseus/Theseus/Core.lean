import Init.Omega

/-!
# Formal model of the `ldlt-theseus` state machine

This module mirrors the public, deterministic core of
`crates/ldlt-theseus/src/lib.rs`:

* the 5x5 `Cell` grid and cardinal `Direction`s,
* the 30-bit horizontal/vertical wall masks of `Maze` and boundary enforcement,
* the stored `Theseus` fields (relay memory, position, heading, goal, mode,
  entry latch, counters, status, turn direction),
* the action-driven `apply` transition and the historical `autopilotStep`
  explore/goal strategy,
* run helpers (`runAutopilot`, `runAutopilotSummary`, generic policy runs and
  `runRandom`), `RunSummary`, deterministic SplitMix64 / `RandomPolicy`,
* canonical observation tokens, action/open masks, and `state_key`.

`runMoves` and `goalMoves` are unbounded `Nat` values in the model (Rust stores
`u32` and `u16` respectively). They never affect rules except `goalMoves` being
compared with `GOAL_TIMEOUT`, and conformance stays well below the integer
boundaries. ASCII parsing (`Maze::from_ascii` / `Theseus::from_ascii`) and
`Display` formatting are deliberately outside this Lean model.
-/

namespace LdltTheseus

/-- Side length of the maze. -/
abbrev GRID : Nat := 5

/-- Number of cells in the maze. -/
abbrev N_CELLS : Nat := 25

/-- Number of movement actions (one per direction). -/
abbrev N_ACTIONS : Nat := 4

/-- Number of goal-mode cell entries before falling back to exploration. -/
abbrev GOAL_TIMEOUT : Nat := 24

/-- Canonical observation length. -/
abbrev N_OBS : Nat := 168

/-! ## Directions and turns -/

/-- Which way the strategy rotates. -/
inductive TurnDirection where
  | clockwise
  | counterClockwise
  deriving DecidableEq, Repr, Inhabited

/-- A cardinal direction, in observation/mask order N, E, S, W. -/
inductive Direction where
  | north
  | east
  | south
  | west
  deriving DecidableEq, Repr, Inhabited

namespace Direction

def index : Direction → Nat
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

def all : List Direction := [.north, .east, .south, .west]

def ofIndex (n : Nat) : Direction :=
  match n % 4 with
  | 0 => .north
  | 1 => .east
  | 2 => .south
  | _ => .west

def opposite : Direction → Direction
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

def turn (d : Direction) : TurnDirection → Direction
  | .clockwise =>
      match d with
      | .north => .east
      | .east => .south
      | .south => .west
      | .west => .north
  | .counterClockwise =>
      match d with
      | .north => .west
      | .west => .south
      | .south => .east
      | .east => .north

def deltaRow : Direction → Int
  | .north => -1
  | .east => 0
  | .south => 1
  | .west => 0

def deltaCol : Direction → Int
  | .north => 0
  | .east => 1
  | .south => 0
  | .west => -1

end Direction

/-! ## Cells -/

/-- A cell index validated into `0..24`; `row`/`col` are derived by division/mod. -/
abbrev Cell := Fin N_CELLS

instance : Inhabited Cell := ⟨(0 : Fin N_CELLS)⟩

namespace Cell

def index (c : Cell) : Nat := c.val

def row (c : Cell) : Nat := c.val / GRID

def col (c : Cell) : Nat := c.val % GRID

def fromIndex? (n : Nat) : Option Cell :=
  if h : n < N_CELLS then some ⟨n, h⟩ else none

def ofRowCol? (row col : Nat) : Option Cell :=
  if h : row < GRID ∧ col < GRID then
    some ⟨row * GRID + col, by simp only [GRID, N_CELLS] at h ⊢; omega⟩
  else
    none

def new? (row col : Nat) : Option Cell := ofRowCol? row col

private theorem east_bound (n : Nat) (hn : n < N_CELLS) (hm : (n + 1) % GRID ≠ 0) :
    n + 1 < N_CELLS := by
  by_cases hlt : n + 1 < N_CELLS
  · exact hlt
  · exfalso
    have h24 : n = 24 := by simp only [N_CELLS] at hn hlt; omega
    rw [h24] at hm
    simp [GRID] at hm

/-- The neighboring cell in `dir`, or `none` off the board. -/
def neighbor (c : Cell) (d : Direction) : Option Cell :=
  match d with
  | .north =>
      if c.val < GRID then none
      else some ⟨c.val - GRID, by simp only [GRID, N_CELLS] at *; omega⟩
  | .south =>
      if 20 ≤ c.val then none
      else some ⟨(c.val + GRID) % N_CELLS, Nat.mod_lt _ (by decide)⟩
  | .west =>
      if c.val % GRID = 0 then none
      else some ⟨c.val - 1, by simp only [N_CELLS] at *; omega⟩
  | .east =>
      if (c.val + 1) % GRID = 0 then none
      else some ⟨(c.val + 1) % N_CELLS, Nat.mod_lt _ (by decide)⟩

/-- Whether the cell side is on the outer boundary of the board. -/
def isBoundarySide (c : Cell) (d : Direction) : Bool :=
  match d with
  | .north => decide (c.row = 0)
  | .south => decide (c.row = 4)
  | .west => decide (c.col = 0)
  | .east => decide (c.col = 4)

end Cell

/-! ## 30-bit wall masks and the maze -/

/-- Low 30 bits set. -/
def MASK30 : Nat := 2 ^ 30 - 1

def H_MASK : Nat := MASK30

def V_MASK : Nat := MASK30

/-- Boundary horizontal bits: top row (0..4) and bottom row (25..29). -/
def BOUNDARY_H : Nat := 0x3e00001f

/-- Boundary vertical bits: left/right edge of each row in the 5x6 layout. -/
def BOUNDARY_V : Nat := 0x21861861

/-- Bit `i` as a natural number. -/
def bit (i : Nat) : Nat := 2 ^ i

/-- Set or clear one bit inside a 30-bit mask. -/
def setBit30 (mask : Nat) (index : Nat) (present : Bool) : Nat :=
  if present then
    mask ||| bit index
  else
    mask &&& (MASK30 ^^^ bit index)

/-- The reconfigurable 5x5 maze, stored as raw horizontal/vertical wall masks. -/
structure Maze where
  horizontal : Nat
  vertical : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Maze

/-- A maze with boundary walls and no interior partitions. -/
def openMaze : Maze := { horizontal := BOUNDARY_H, vertical := BOUNDARY_V }

/-- Alias for `openMaze`. -/
def boundary : Maze := openMaze

/-- Build from raw masks; low 30 bits are kept and boundary bits forced on. -/
def fromMasks (horizontal vertical : Nat) : Maze :=
  { horizontal := (horizontal &&& H_MASK) ||| BOUNDARY_H
    vertical := (vertical &&& V_MASK) ||| BOUNDARY_V }

def horizontalMask (m : Maze) : Nat := m.horizontal

def verticalMask (m : Maze) : Nat := m.vertical

def hasWall (m : Maze) (cell : Cell) (dir : Direction) : Bool :=
  match dir with
  | .north => m.horizontal.testBit (cell.row * GRID + cell.col)
  | .south => m.horizontal.testBit ((cell.row + 1) * GRID + cell.col)
  | .west => m.vertical.testBit (cell.row * (GRID + 1) + cell.col)
  | .east => m.vertical.testBit (cell.row * (GRID + 1) + cell.col + 1)

/-- Set or clear the wall on one side of a cell; boundary sides are immutable. -/
def setWall (m : Maze) (cell : Cell) (dir : Direction) (present : Bool) : Maze :=
  match dir with
  | .north =>
      if cell.row > 0 then
        { m with horizontal :=
            setBit30 m.horizontal (cell.row * GRID + cell.col) present }
      else m
  | .south =>
      if cell.row + 1 < GRID then
        { m with horizontal :=
            setBit30 m.horizontal ((cell.row + 1) * GRID + cell.col) present }
      else m
  | .west =>
      if cell.col > 0 then
        { m with vertical :=
            setBit30 m.vertical (cell.row * (GRID + 1) + cell.col) present }
      else m
  | .east =>
      if cell.col + 1 < GRID then
        { m with vertical :=
            setBit30 m.vertical (cell.row * (GRID + 1) + cell.col + 1) present }
      else m

def toggleWall (m : Maze) (cell : Cell) (dir : Direction) : Maze :=
  setWall m cell dir (!m.hasWall cell dir)

/-- Structural invariant: 30-bit masks with every boundary side walled. -/
def Inv (m : Maze) : Prop :=
  m.horizontal < 2 ^ 30 ∧ m.vertical < 2 ^ 30 ∧
  ∀ (cell : Cell) (dir : Direction),
    cell.isBoundarySide dir = true → m.hasWall cell dir = true

end Maze

/-! ## Modes, status, actions, results -/

inductive Mode where
  | explore
  | goal
  deriving DecidableEq, Repr, Inhabited

inductive Status where
  | running
  | solved
  deriving DecidableEq, Repr, Inhabited

inductive Action where
  | move (direction : Direction)
  deriving DecidableEq, Repr, Inhabited

namespace Action

def direction : Action → Direction
  | .move dir => dir

end Action

/-- Observable outcome of `apply` or `autopilotStep`. -/
structure StepResult where
  valid : Bool
  moved : Bool
  bumped : Bool
  reachedGoal : Bool
  timedOut : Bool
  fromCell : Cell
  toCell : Cell
  direction : Direction
  mode : Mode
  status : Status
  deriving DecidableEq, Repr, Inhabited

def StepResult.advanced (r : StepResult) : Bool := r.moved || r.bumped

/-- Counters for one policy run. -/
structure RunSummary where
  steps : Nat
  moves : Nat
  bumps : Nat
  timeouts : Nat
  deriving DecidableEq, Repr, Inhabited

namespace RunSummary

def default : RunSummary := { steps := 0, moves := 0, bumps := 0, timeouts := 0 }

def record (s : RunSummary) (r : StepResult) : RunSummary :=
  { steps := s.steps + 1
    moves := s.moves + (if r.moved then 1 else 0)
    bumps := s.bumps + (if r.bumped then 1 else 0)
    timeouts := s.timeouts + (if r.timedOut then 1 else 0) }

end RunSummary

/-! ## Machine state -/

/-- The Theseus machine. Field names mirror Rust's stored fields. -/
structure Theseus where
  maze : Maze
  memory : Cell → Direction
  pos : Cell
  heading : Direction
  goal : Cell
  mode : Mode
  entry : Option Direction
  entryLock : Bool
  justEntered : Bool
  goalMoves : Nat
  runMoves : Nat
  status : Status
  turn : TurnDirection

/-- Replace one cell's relay memory. -/
def setMemoryValue (mem : Cell → Direction) (cell : Cell) (dir : Direction) :
    Cell → Direction :=
  fun i => if i = cell then dir else mem i

namespace Theseus

/-- Create a machine with explicit turn direction, memory East, mode Explore. -/
def withTurn (maze : Maze) (start goal : Cell) (turn : TurnDirection) : Theseus :=
  { maze := maze
    memory := fun _ => .east
    pos := start
    heading := .east
    goal := goal
    mode := .explore
    entry := none
    entryLock := false
    justEntered := false
    goalMoves := 0
    runMoves := 0
    status := .running
    turn := turn }

/-- Create an exploring machine with default clockwise turn. -/
def new (maze : Maze) (start goal : Cell) : Theseus :=
  withTurn maze start goal .clockwise

/-- Reset position and counters for a run in the given mode; memory is preserved. -/
def startRun (t : Theseus) (start : Cell) (mode : Mode) : Theseus :=
  { t with
      pos := start
      heading := .east
      mode := mode
      entry := none
      entryLock := false
      justEntered := false
      goalMoves := 0
      runMoves := 0
      status := .running }

def startExplore (t : Theseus) (start : Cell) : Theseus :=
  t.startRun start .explore

def startGoalRun (t : Theseus) (start : Cell) : Theseus :=
  t.startRun start .goal

/-- Manual placement: heading follows cell memory, mode is preserved. -/
def placeMouse (t : Theseus) (cell : Cell) : Theseus :=
  { t with
      pos := cell
      heading := t.memory cell
      entry := none
      entryLock := false
      justEntered := false
      goalMoves := 0
      runMoves := 0
      status := .running }

def resetMemory (t : Theseus) (direction : Direction) : Theseus :=
  { t with memory := fun _ => direction }

def mazeOf (t : Theseus) : Maze := t.maze

def setWall (t : Theseus) (cell : Cell) (dir : Direction) (present : Bool) : Theseus :=
  { t with maze := t.maze.setWall cell dir present }

def toggleWall (t : Theseus) (cell : Cell) (dir : Direction) : Theseus :=
  { t with maze := t.maze.toggleWall cell dir }

def position (t : Theseus) : Cell := t.pos

def headingOf (t : Theseus) : Direction := t.heading

def goalOf (t : Theseus) : Cell := t.goal

/-- Change goal; a solved run becomes running again. -/
def setGoal (t : Theseus) (goal : Cell) : Theseus :=
  { t with goal := goal, status := .running }

def isOpen (t : Theseus) (dir : Direction) : Bool :=
  !t.maze.hasWall t.pos dir

def modeOf (t : Theseus) : Mode := t.mode

def statusOf (t : Theseus) : Status := t.status

def turnDirection (t : Theseus) : TurnDirection := t.turn

def setTurnDirection (t : Theseus) (turn : TurnDirection) : Theseus :=
  { t with turn := turn }

def memoryAt (t : Theseus) (cell : Cell) : Direction := t.memory cell

def setMemory (t : Theseus) (cell : Cell) (direction : Direction) : Theseus :=
  { t with memory := setMemoryValue t.memory cell direction }

def runMovesOf (t : Theseus) : Nat := t.runMoves

def goalMovesOf (t : Theseus) : Nat := t.goalMoves

/-- One movement attempt. -/
def apply (t : Theseus) (a : Action) : Theseus × StepResult :=
  let src := t.pos
  let dir := a.direction
  if t.status = .solved then
    (t,
      { valid := false
        moved := false
        bumped := false
        reachedGoal := false
        timedOut := false
        fromCell := src
        toCell := src
        direction := dir
        mode := t.mode
        status := t.status })
  else if t.maze.hasWall src dir then
    let t' :=
      { t with
          heading := dir
          memory := setMemoryValue t.memory src (dir.turn t.turn)
          justEntered := false }
    (t',
      { valid := true
        moved := false
        bumped := true
        reachedGoal := false
        timedOut := false
        fromCell := src
        toCell := src
        direction := dir
        mode := t'.mode
        status := t'.status })
  else
    let to : Cell := (src.neighbor dir).getD src
    let reached : Bool := decide (to = t.goal)
    let t1 : Theseus :=
      { t with
          pos := to
          heading := dir
          memory := setMemoryValue t.memory src dir
          entry := some dir.opposite
          entryLock := true
          justEntered := true
          runMoves := t.runMoves + 1
          goalMoves := if t.mode = .goal then t.goalMoves + 1 else t.goalMoves }
    let t' : Theseus := if reached then { t1 with status := .solved } else t1
    (t',
      { valid := true
        moved := true
        bumped := false
        reachedGoal := reached
        timedOut := false
        fromCell := src
        toCell := to
        direction := dir
        mode := t'.mode
        status := t'.status })

/-- The stored direction adjusted by the first-entry explore turn. -/
def autopilotBase (t : Theseus) : Direction :=
  let stored := t.memory t.pos
  if t.mode = .explore ∧ t.justEntered = true then stored.turn t.turn else stored

/-- The chosen output direction paired with the next entry-lock bit. -/
def autopilotOutAndLock (t : Theseus) : Direction × Bool :=
  let base := t.autopilotBase
  if t.entryLock then
    match t.entry with
    | some entry =>
        if base = entry then (base.turn t.turn, false)
        else (base, t.entryLock)
    | none => (base, t.entryLock)
  else (base, t.entryLock)

def autopilotOutdir (t : Theseus) : Direction :=
  (t.autopilotOutAndLock).1

def autopilotNextEntryLock (t : Theseus) : Bool :=
  (t.autopilotOutAndLock).2

/-- One decision of the historical explore/goal strategy. -/
def autopilotStep (t : Theseus) : Option (Theseus × StepResult) :=
  if t.status = .solved then none
  else if t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT then
    let t' := { t with mode := .explore, goalMoves := 0, justEntered := false }
    some (t',
      { valid := true
        moved := false
        bumped := false
        reachedGoal := false
        timedOut := true
        fromCell := t.pos
        toCell := t.pos
        direction := t.heading
        mode := t'.mode
        status := t'.status })
  else
    let t1 := { t with entryLock := t.autopilotNextEntryLock, justEntered := false }
    some (t1.apply (.move t.autopilotOutdir))

/-- Result of the bounded autopilot loop, including the discarded summary on `none`. -/
structure AutopilotLoopResult where
  stopped : Bool
  summary : RunSummary
  machine : Theseus

/-- Bounded loop underlying `runAutopilotSummary` (fuel = remaining strategy calls). -/
def runAutopilotLoop : Nat → Theseus → RunSummary → AutopilotLoopResult
  | 0, t, summary => { stopped := false, summary := summary, machine := t }
  | n + 1, t, summary =>
      match t.autopilotStep with
      | none => { stopped := true, summary := summary, machine := t }
      | some (t', r) =>
          runAutopilotLoop n t' (summary.record r)

/-- Run the historical strategy and return a run summary, mutating state. -/
def runAutopilotSummary (t : Theseus) (maxSteps : Nat) : Option RunSummary × Theseus :=
  if t.status = .solved then
    (some RunSummary.default, t)
  else
    let res := runAutopilotLoop maxSteps t RunSummary.default
    if res.stopped then (some res.summary, res.machine)
    else (none, res.machine)

/-- Run the historical strategy; returns the number of strategy calls. -/
def runAutopilot (t : Theseus) (maxSteps : Nat) : Option Nat × Theseus :=
  let out := t.runAutopilotSummary maxSteps
  (out.1.map (fun s => s.steps), out.2)

/-- Result of a bounded stateful-policy loop. -/
structure PolicyLoopResult (P : Type) where
  finished : Bool
  summary : RunSummary
  machine : Theseus
  policy : P

/-- Bounded loop underlying `runPolicyWith`; `nextAction` mirrors `Policy::next_action`. -/
def runPolicyLoop {P : Type} (nextAction : P → Theseus → Action × P) :
    Nat → Theseus → P → RunSummary → PolicyLoopResult P
  | 0, t, p, summary =>
      { finished := false, summary := summary, machine := t, policy := p }
  | n + 1, t, p, summary =>
      let (a, p') := nextAction p t
      let (t', r) := t.apply a
      let summary' := summary.record r
      if t'.status = .solved then
        { finished := true, summary := summary', machine := t', policy := p' }
      else
        runPolicyLoop nextAction n t' p' summary'

/-- Run a stateful action-selecting policy. -/
def runPolicyWith {P : Type} (nextAction : P → Theseus → Action × P)
    (maxSteps : Nat) (t : Theseus) (initialPolicy : P) :
    Option RunSummary × Theseus × P :=
  if t.status = .solved then
    (some RunSummary.default, t, initialPolicy)
  else
    let res := runPolicyLoop nextAction maxSteps t initialPolicy RunSummary.default
    if res.finished then (some res.summary, res.machine, res.policy)
    else (none, res.machine, res.policy)

/-! ## Deterministic SplitMix64 and random open-exit policy -/

/-- One SplitMix64 step: `(newState, output)`. -/
def splitMixNext (state : UInt64) : UInt64 × UInt64 :=
  let s1 := state + 0x9E3779B97F4A7C15
  let z1 := (s1 ^^^ (s1 >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  (s1, z2 ^^^ (z2 >>> 31))

/-- The `RandomPolicy` rng state mirrors the private `SplitMix64` struct. -/
structure RandomPolicy where
  rng : UInt64
  deriving Repr

namespace RandomPolicy

def new (seed : UInt64) : RandomPolicy := { rng := seed }

def openDirections (t : Theseus) : List Direction :=
  Direction.all.filter (fun d => !t.maze.hasWall t.pos d)

def nextAction (p : RandomPolicy) (t : Theseus) : Action × RandomPolicy :=
  let (rng', out) := splitMixNext p.rng
  let openDirs := openDirections t
  if openDirs.isEmpty then
    (Action.move (Direction.ofIndex (out % 4).toNat), { rng := rng' })
  else
    let pick := (out % UInt64.ofNat openDirs.length).toNat
    let dir := openDirs.getD pick .north
    (Action.move dir, { rng := rng' })

end RandomPolicy

def runRandom (t : Theseus) (seed : UInt64) (maxSteps : Nat) :
    Option RunSummary × Theseus :=
  let res := t.runPolicyWith RandomPolicy.nextAction maxSteps (RandomPolicy.new seed)
  (res.1, res.2.1)

/-! ## Canonical observation, masks, and state key -/

/-- 168 observation tokens in the crate's documented layout. Slot 165 is the raw
goal-entry count token `g<goalMoves>`; the Rust conformance oracle likewise
derives it from the state counter and checks the scaled float slot. -/
def observationTokens (t : Theseus) : List String :=
  let mem :=
    (List.finRange N_CELLS).flatMap (fun cell =>
      Direction.all.map (fun d =>
        if t.memory cell = d then "1" else "0"))
  let walls :=
    Direction.all.map (fun d => if t.maze.hasWall t.pos d then "1" else "0")
  let goal :=
    (List.finRange N_CELLS).map (fun c => if c = t.goal then "1" else "0")
  let pos :=
    (List.finRange N_CELLS).map (fun c => if c = t.pos then "1" else "0")
  let heading :=
    Direction.all.map (fun d => if t.heading = d then "1" else "0")
  let mode :=
    [if t.mode = .explore then "1" else "0",
     if t.mode = .goal then "1" else "0"]
  let entry :=
    Direction.all.map (fun d =>
      match t.entry with
      | some e => if e = d then "1" else "0"
      | none => "0")
  let tail :=
    [if t.entryLock then "1" else "0",
     s!"g{t.goalMoves}",
     if t.status = .solved then "1" else "0",
     if t.justEntered then "1" else "0"]
  mem ++ walls ++ goal ++ pos ++ heading ++ mode ++ entry ++ tail

def observationString (t : Theseus) : String :=
  String.intercalate "," (t.observationTokens)

def actionMask (t : Theseus) : List Bool :=
  [t.status = .running, t.status = .running,
   t.status = .running, t.status = .running]

def openMask (t : Theseus) : List Bool :=
  Direction.all.map (fun d => t.status = .running && !t.maze.hasWall t.pos d)

/-- Pack one field into a little-endian bit key. -/
def pushKey (key shift value bits : Nat) : Nat × Nat :=
  (key ||| ((value % 2 ^ bits) <<< shift), shift + bits)

/-- Pack the policy-relevant state into a 128-bit natural key, mirroring Rust's
`state_key` (`runMoves`, `goalMoves`, and `status` are intentionally excluded). -/
def stateKey (t : Theseus) : Nat :=
  let step1 := pushKey 0 0 t.maze.horizontal 30
  let step2 := pushKey step1.1 step1.2 t.maze.vertical 30
  let memStep :=
    (List.finRange N_CELLS).foldl
      (fun acc cell =>
        pushKey acc.1 acc.2 (t.memory cell).index 2)
      step2
  let step3 := pushKey memStep.1 memStep.2 t.pos.val 5
  let step4 := pushKey step3.1 step3.2 t.heading.index 2
  let step5 := pushKey step4.1 step4.2 t.goal.val 5
  let step6 := pushKey step5.1 step5.2 (if t.mode = .goal then 1 else 0) 1
  let step7 := pushKey step6.1 step6.2
    (match t.entry with | some d => d.index | none => 7) 3
  let step8 := pushKey step7.1 step7.2 (if t.entryLock then 1 else 0) 1
  let step9 := pushKey step8.1 step8.2 (if t.justEntered then 1 else 0) 1
  step9.1

end Theseus

end LdltTheseus
