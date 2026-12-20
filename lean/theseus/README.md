# Lean 4 model and proofs for `ldlt-theseus`

This directory formalizes the deterministic core of `crates/ldlt-theseus`
(the 5x5 relay-memory maze mouse): maze/wall configuration, cell geometry,
relay-memory directions, position/heading/goal, explore/goal modes, turn
direction, entry/entry-lock/just-entered latches, timeout behavior, the
action-driven `apply` surface, the historical `autopilotStep` strategy, run
summaries, a deterministic SplitMix64/open-exit random policy, observation
tokens, masks, and the 128-bit state key. It proves reachability invariants,
exact transition equations, and transition properties, and includes a
Rust/Lean differential conformance bridge.


See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).
## Scope and model

| File | Contents |
| --- | --- |
| `Theseus/Core.lean` | Constants, `Direction`/`TurnDirection`, `Cell` (`Fin 25`), 30-bit `Maze` masks and boundary enforcement, `Mode`/`Status`/`Action`/`StepResult`, stored `Theseus` fields, `apply`, `autopilotStep`, run helpers, `RunSummary`, SplitMix64/`RandomPolicy`, observation tokens, masks, `stateKey` |
| `Theseus/Proofs.lean` | Kernel-checked cell/maze lemmas, `Maze.Inv` and `Theseus.Inv`, mutator equations, exact `apply`/`autopilotStep` transitions, timeout/mode/memory/turn properties, run-summary/loop proofs, policy/random-policy determinism/range properties, observation-mask/state-key theorems |
| `Main.lean` | Lean conformance oracle emitting the canonical transition/vector/trace report |
| `rust_conformance/` | Standalone Rust oracle (own `[workspace]`) driving `ldlt-theseus` directly through its public API |
| `check_conformance.sh` | Builds both sides and diffs their reports byte for byte |

## Proved guarantees

All proofs are ordinary kernel-checked Lean proofs: no `sorry`, no
`native_decide`, no added axioms. Concrete 30-bit boundary-bit facts are
checked by kernel reduction/`decide` on small fixed constants only.

- **Turn algebra**: `Direction.opposite_opposite`, `turn_turn` (two quarter
  turns = opposite), `turn_clockwise_ccw`/`turn_ccw_clockwise` inverses,
  four-turn identity, `opposite_turn` commutation, and distinct
  clockwise/counterclockwise turns.
- **Grid bounds and geometry**: `Cell` is `Fin 25`, so positions, goals, and
  memory indices are in range by construction; `Cell.row_lt`, `col_lt`,
  `val_eq_row_mul_add_col`; `neighbor_none_iff_boundary`,
  `neighbor_some_of_not_boundary`, `neighbor_opposite_of_some`, and exact
  neighbor value/row/col equations for all four directions.
- **Maze configuration**: `Maze.Inv` states 30-bit mask bounds and that every
  boundary side is walled. `openMaze_inv` and `fromMasks_inv` establish it for
  constructors; `setWall_inv`/`toggleWall_inv` preserve it; boundary walls are
  immutable (`boundary_wall_stays`, `toggleWall_boundary_stays`,
  `setWall_boundary_noop`); `setWall_interior_hasWall` gives the exact
  interior-side update; `hasWall_neighbor_symm` proves both cells sharing an
  interior edge see the same wall; `hasWall_false_neighbor` shows `apply`'s
  neighbor lookup cannot fail in a well-formed maze.
- **Reachability invariant (`Theseus.Inv`)**:
  - maze is well formed;
  - `entryLock = true → ∃ d, entry = some d`;
  - `justEntered = true → entryLock = true`;
  - `status = solved → pos = goal`;
  - `mode = explore → goalMoves = 0`.
  It is preserved by `withTurn`/`new`, `startRun`/`startExplore`/
  `startGoalRun`, `placeMouse`, `resetMemory`, `setWall`, `toggleWall`,
  `setGoal`, `setTurnDirection`, `setMemory`, `apply`, `autopilotStep`,
  `runAutopilotLoop`/`runAutopilotSummary`, `runPolicyWith`, and `runRandom`.
- **Exact action transitions**:
  - `apply_solved`/`apply_solved_absorb`: solved machines ignore every action,
    state unchanged, all result flags false (`valid = false`).
  - `apply_bump`: wall hit sets heading, rotates the chosen direction into
    `memory[from] = dir.turn turn`, clears `justEntered`, leaves position,
    counters, entry/lock, mode, status, goal, maze, turn unchanged; result is
    `valid`, `bumped`, not moved/reached/timedout.
  - `apply_move`: successful exit stores `memory[from] = dir`, moves to the
    neighbor, sets `entry = some dir.opposite`, `entryLock = true`,
    `justEntered = true`, increments `runMoves`, increments `goalMoves` only
    in Goal mode, and solves iff `to = goal`.
  - `apply_bump_memory`/`apply_move_memory` isolate the wall-hit vs
    successful-exit memory equations; `apply_mode`/`apply_goal`/`apply_maze`/
    `apply_turn` show those fields are untouched; `apply_running_goalMoves`
    gives goal-counter progression; `apply_result_kind` classifies every
    running result as exactly one of moved/bumped (never timed out).
- **Historical autopilot**:
  - `autopilot_solved` returns `none`; `autopilot_none_solved` proves the
    converse.
  - `autopilot_timeout`/`autopilot_timedOut_iff`: timeout fires exactly on a
    running Goal state with `goalMoves > 24`; it switches to Explore, resets
    the counter to zero, clears `justEntered`, and returns `timedOut = true`
    without moving.
  - `autopilot_normal` unfolds the exact explore/goal selection: first entry
    in Explore turns the stored direction once; Goal follows stored memory;
    entry-lock match skips the entry direction once and unlocks; mismatch
    keeps the lock. Selection lemmas (`autopilot_selection_match`/`mismatch`/
    `locked_none`/`unlocked`, `autopilotBase_explore_entered`) capture the
    turn/lock branches.
  - `autopilot_goal_progress` gives timeout reset vs goal-move increment/bump
    preservation; `autopilot_step_mode` gives mode transitions;
    `autopilot_justEntered_eq_moved`; `autopilot_step_goalMoves_le_25` and
    loop/summary versions prove `goalMoves ≤ 25` under autopilot (next call
    times out), so goal-mode exploration cannot drift past 25 entries.
- **Run summaries and loops**:
  - `RunSummary.record_accounting` proves
    `steps = moves + bumps + timeouts` when one result kind is recorded.
  - `runAutopilotLoop` proofs: invariant preservation, summary accounting,
    early stop implies solved, recorded steps `≤ n`, fuel exhaustion records
    exactly `n` steps, and `goalMoves ≤ 25`.
  - `runAutopilotSummary_some_props`: a `Some` summary reports solved status,
    accounting, and `steps ≤ maxSteps`. `runAutopilotSummary_none_loop`/`none`
    behavior captures the exact quirk that returning `None` means the loop ran
    all `maxSteps` calls (even if the final call solved the maze).
    `runAutopilotSummary_solved`, `runAutopilot_solved`, `runRandom_solved`,
    and `runPolicyWith_solved` cover terminal absorption (zero summary, state
    unchanged).
  - `runPolicyLoop_spec`: invariant/accounting preservation, finished implies
    solved, unfinished implies running, step bound; `runPolicyWith_some_props`/
    `none_props` prove `Some ⇒ solved ∧ accounting ∧ steps ≤ maxSteps` and
    `None ⇒ running` with hidden loop stopped after exactly `maxSteps` calls.
- **Random policy and determinism**:
  - `RandomPolicy.nextAction_rng` consumes exactly one SplitMix64 step;
    `nextAction_isMove`; `mem_openDirections`; `nextAction_open` proves that
    when at least one exit is open, the chosen direction is open (the no-open
    fallback still consumes one RNG step and returns a cardinal attempt).
  - `runRandom_eq`, `runRandom_inv`, `runRandom_some_props`,
    `runRandom_none_props`, `runRandom_solved`, and
    `runRandom_deterministic` carry the generic policy-loop guarantees to
    `runRandom`.
- **Observations, masks, state key**:
  - `observationTokens_length = 168`; full token layout is compared against
    `write_observation` in conformance.
  - `actionMask_eq_replicate`/`actionMask_getD`/`actionMask_all_eq`:
    every direction is allowed iff status is Running; solved mask is all zero.
  - `openMask_getD`/`openMask_iff`: open mask is true iff running and the
    current cell side has no wall.
  - `stateKey_ignores_counters`: the packed 128-bit key excludes
    `runMoves`, `goalMoves`, and `status`.

## Conformance coverage

`check_conformance.sh` diffs the 235-line report (about 125 KB) emitted
independently by the Lean model and the `ldlt-theseus` crate. It covers:

- **Primitive vectors**: all 4 directions (index, opposite, both turns,
  deltas), all 25 cells (row/col and N/E/S/W neighbors), and 8 maze
  configurations (open, boundary alias, zero masks, custom masks, both fixture
  masks `video1`/`getty`, all-30-bit walls, and a maze reconfigured through
  boundary no-ops/shared-edge/toggle operations).
- **Exhaustive bounded one-step transitions** over 5 mazes (`open`, `custom`,
  `video1`, `reconfigured`, `all_bits`) × 2 memory patterns (uniform East and
  4-cycle) × all 25 positions × 2 modes × 2 turn directions:
  - 1,000 canonical states × 4 commanded directions = **4,000 `apply`
    transitions** (exact result plus full next state including key/masks),
  - **1,000 `autopilotStep` transitions** from the same family,
  - **952 post-successful-entry states** (all open directed exits in those
    mazes × modes × turns) exercising `justEntered`/entry-lock state,
  - **64 entry-lock matrix cases** (center cell, 4 directions × 2 turns × 2
    modes × 4 stored directions) covering explore/goal match/mismatch and
    unlocked paths,
  - **10 timeout-threshold cases** (`goalMoves` = 0, 1, 24, 25, 26 × both
    turns) covering the strict `> 24` boundary,
  - **80 solved-state cases** (first open edge in each solvable maze × modes ×
    turns: 4 actions each plus autopilot) covering terminal absorption and
    mode reporting.
- **Random policy / SplitMix64**: 25 raw SplitMix64 output vectors over seeds
  `0, 1, 42, 0xDEADBEEFCAFEBABE, u64::MAX`; 150 two-action `RandomPolicy`
  vectors over open/video1 mazes, all 25 positions, seeds `0,1,42`.
- **Scripted traces** (22 traces, 184 trace lines): default/custom/fixture
  mazes, wall collisions and memory rotation, both turn directions, autopilot
  selection/entry-lock matching/mismatching in Explore and Goal, goal-mode
  timeout cycle (25 entries then timeout), video1 explore (70 calls) and
  learned goal run (10 calls), `run_autopilot`/`run_autopilot_summary` zero and
  solve-on-last-step quirks, generic cyclic `run_policy`, `run_random`
  determinism and small-step runs (including custom maze and `u64::MAX` seed),
  reset/place/start-explore/start-goal/set-goal/set-memory/reset-memory mode
  operations, maze wall reconfiguration (boundary no-ops, toggle, set/clear),
  entry-lock corner cases, timeout boundary 24/25/26, and getty actions.
- **Determinism check**: repeated `run_random(42, 10000)` on fresh open mazes
  compares summary and full state/observation/mask/key strings.
- The report also prints every SplitMix64 vector and every scripted trace line;
  the exhaustive family sections are compared through count + FNV-1a 64
  digests of their full canonical transition lines (matching the pattern used
  by `lean/mines` and `lean/umpire`).

## Trust boundaries and non-goals

- This is differential conformance (**L2**), not a machine-checked refinement
  theorem tying Lean definitions to Rust source.
- **In scope**: the whole deterministic state machine (types, wall masks,
  apply/autopilot, modes/timeouts/counters, run helpers, generic policy loop,
  random policy, observation layout tokens, action/open masks, state key).
- **Out of scope (stated boundary)**: ASCII maze parsing
  (`Maze::from_ascii`/`Theseus::from_ascii` and `MazeParseError`), `Display`
  formatting, `Policy` trait object/API details, `no_std`/allocation-free
  attributes, Cargo packaging, and raw `f32` bit-level arithmetic beyond the
  observation layout. Observations are modeled as 168 tokens: 0/1 one-hot
  slots plus raw `g<goalMoves>` at slot 165; the Rust oracle also asserts
  `obs[165] == goalMoves as f32 / 24.0` and reads entry/entry-lock/just-entered
  back from `write_observation` slots for state serialization.
- `runMoves` and `goalMoves` are unbounded `Nat` in Lean (Rust stores `u32`
  and `u16`); conformance traces stay far below those wraparound/overflow
  boundaries. `Cell` is `Fin 25` in Lean (Rust validates private `u8`), so
  position/goal/memory bounds hold by type; Maze masks are `Nat` bounded to 30
  bits by `Maze.Inv`.
- `Theseus.apply` uses `Option.getD` on the neighbor lookup as a total
  fallback for malformed Lean `Maze` values; `Maze.Inv` proves the fallback is
  unreachable for every well-formed maze (all Rust-constructed mazes satisfy
  it), and conformance constructs mazes only through `open`/`from_masks`/
  `set_wall`/`toggle_wall`.
- The crate's private `SplitMix64` is mirrored in Lean and reimplemented
  locally in the Rust oracle for raw output vectors; the actual crate
  `RandomPolicy` is exercised directly for the 150 action vectors and scripted
  random runs.
- The exhaustive family enumerates canonical configurations built from public
  constructors (not the entire 13-field state space, which is huge); deeper
  multi-step behavior is covered by scripted traces and the L1 proofs.
- The cyclic policy used in scripted traces is a local deterministic policy
  defined identically on both sides to test generic `run_policy` semantics.

## Commands

From this directory (`~/elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./check_conformance.sh
```

The script prints `conformance: Lean and Rust agree` when the Lean and Rust
reports match byte for byte. Requirements: Lean 4 via `elan` pinned to
`leanprover/lean4:v4.37.1` (core, no Mathlib), and stable Rust for
`rust_conformance`. The Rust package has its own `[workspace]` marker so it
stays outside the repository Cargo workspace; `.lake/`,
`rust_conformance/target/`, and `rust_conformance/Cargo.lock` are ignored.

## Source crate

- crates/ldlt-theseus (`src/lib.rs`); docs: `crates/ldlt-theseus/README.md`
