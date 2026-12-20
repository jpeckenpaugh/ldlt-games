# Lean 4 model and proofs for `ldlt-checkers`

This directory formalizes the deterministic `no_std` English Draughts core in
`crates/ldlt-checkers/src/lib.rs` (32-square board, piece/player encodings,
move enumeration, mandatory captures, multi-jump continuations, crowning,
turn/counter/status transitions, rejection behavior, evaluation, and difficulty
metadata) and includes a Rust/Lean differential conformance bridge.


See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).
## Scope and model

| File | Contents |
| --- | --- |
| `LdltCheckers/Types.lean` | `Piece`, `Player`, `Winner`, `Board`, 32-square coordinate geometry, `Dir`/`stepCoord`/`jumpCoord`, `Move`, `Difficulty` metadata, and material evaluation `evaluateBoard` |
| `LdltCheckers/Rules.lean` | Board counts, `getPieceSteps`/`getPieceJumps`/`getLegalMoves`, `checkGameOver`, `State`, `applyMoveInPlace`, `undoMoveInPlace`, continuation/complete state helpers, `applyHop`, `applyHopNat`, 32-bit FNV-1a `stateHash` |
| `LdltCheckers/MoveProofs.lean` | Coordinate/step/jump geometry lemmas, declarative `IsStep`/`IsJump`/`IsLegalMove`/`NoJumps` predicates, exact membership characterizations for piece and legal move lists |
| `LdltCheckers/Invariant.lean` | Board-count update lemmas, promotion/crowning facts, continuation facts, exact transition/rejection theorems, terminal-status characterization, reachability invariant `Inv`, preservation proofs, evaluation/difficulty/hash lemmas |
| `LdltCheckers.lean` | Library root importing all Lean modules |
| `Main.lean` | Executable Lean conformance oracle emitting the canonical report |
| `rust_conformance/` | Standalone Rust oracle (own `[workspace]`) driving `ldlt-checkers` directly |
| `check_conformance.sh` | Builds both sides and diffs their reports byte for byte |
| `lakefile.toml`, `lean-toolchain`, `.gitignore` | Lake library/executable setup, pinned Lean toolchain, ignored build artifacts |

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core only. There
is no `sorry`, no added axiom, and no `native_decide`. Finite structural facts
(coordinate round-trips, direction tables, initial counts/legal-move length,
`List.finRange 32` nodup, promotion cases) use kernel `decide`.

### Board and coordinate model

- The board is a total function `Fin 32 → Piece` over five constructors
  (`empty`, `redMan`, `redKing`, `blackMan`, `blackKing`), so every cell is a
  valid piece and every square is in bounds by construction.
- `coordToIndex_squareCoord` and `squareCoord_of_coordToIndex` prove the exact
  round-trip between 32-square indices and in-grid dark-square coordinates.
- `stepCoord_spec`, `jumpCoord_spec`, `redMan_step_row`, `blackMan_step_row`,
  `redMan_jump_rows`, and `blackMan_jump_rows` pin down one-step and two-step
  geometry and direction ordering (`ul`, `ur`, `dl`, `dr`).
- `State.new_pieceCounts`, `State.new_kingCounts`, and
  `State.new_legalMoves_length` record the initial `(12, 12)` material, zero
  kings, and seven opening legal steps. `Board.redCount_le_32` and
  `Board.blackCount_le_32` bound individual colour counts by 32.

### Legal move generation (soundness and completeness)

- `mem_getPieceSteps_iff` and `mem_getPieceJumps_iff` characterize every entry
  of `getPieceSteps`/`getPieceJumps` exactly by `IsStep`/`IsJump`:
  - the moved square holds a piece owned by the active player;
  - men only move upward (Red) or downward (Black), kings both ways
    (`allowedDir`, `IsStep.redMan_row`, `IsStep.blackMan_row`,
    `IsJump.redMan_rows`, `IsJump.blackMan_rows`);
  - steps land on an empty adjacent dark square;
  - jumps have an enemy piece exactly on the intermediate square, an empty
    landing square two diagonal files away, and distinct `from`/`captured`/`to`
    squares.
- `mem_getLegalMoves_some_iff` proves continuation-lock exactness: with
  `mustContinueFrom = some sq`, the legal list is exactly the jumps from `sq`
  for the current player (even when other pieces could move or jump).
- `mem_getLegalMoves_none_iff` (under `playerCount ≤ 12`, which every reachable
  state satisfies) proves the exact legal-move set membership equivalence:
  jumps are mandatory whenever any jump exists; otherwise all legal moves are
  non-capturing steps.
- `getLegalMoves_none_jump_when_hasJump` and
  `getLegalMoves_none_nonjump_implies_noJumps` state mandatory-capture
  enforcement directly. `getLegalMoves_some_empty_iff_noJumps` covers an empty
  continuation list.
- `jumps_length_le_48`, `steps_length_le_48`, and the capacity-aware membership
  proofs show Rust's 48-entry `MoveList` truncation cannot drop a move on
  invariant states (each own piece contributes at most 4 moves and there are at
  most 12 own pieces). Soundness of listed moves holds even without the count
  bound; completeness is stated conditional on `playerCount ≤ 12`.

### Move application, crowning, multi-jump, counters, and status

- `finalPiece_crowned_iff`, `finalPiece_eq_redMan_iff`,
  `finalPiece_eq_blackMan_iff`, `finalPiece_redMan_low`, and
  `finalPiece_blackMan_high` mirror exact promotion: a Red man becomes a Red
  king on indices `0..3`, a Black man becomes a Black king on indices `28..31`,
  and crowning is reported by the `crowned` flag.
- Board update facts (`applyMoveInPlace_step_*`, `applyMoveInPlace_jump_*`)
  prove the moving piece leaves `from`, a jumped piece is cleared from
  `captured`, the promoted/unpromoted piece lands on `to`, and all other
  squares are unchanged. `totalPieces_step` preserves total material while
  `totalPieces_jump` reduces it by exactly one.
- `canContinue_iff` proves continuation happens iff the move was a jump, did
  not crown, and the same player has at least one further jump from the landing
  square. `applyChosen_continuation_props` proves the turn, move counter,
  half-move counter, and winner stay unchanged while `mustContinueFrom` becomes
  the landing square. `applyChosen_crowned_terminates` proves crowning
  immediately completes the turn even when further jumps would be available.
- `continuation_captures_enemy_count` proves every continuation hop decreases
  the opponent's piece count by one while leaving the mover's count unchanged,
  giving the multi-jump chain a strictly decreasing natural-number measure.
- Turn completion (`applyChosen_terminal_complete_props`) switches the turn,
  clears `mustContinueFrom`, increments `moveCount` with exact `u32` wrapping
  (`wrapAddU32`), updates `halfMovesNoProgress` by the exact rule (reset to 0 on
  jumps or man moves, otherwise saturating `u16` increment `satAddU16`), and
  sets `winner = checkGameOver` on the new board/player/counters.
- `checkGameOver_draw_iff`, `checkGameOver_ongoing_iff`,
  `checkGameOver_eq_blackWins_of_red_zero`,
  `checkGameOver_eq_redWins_of_black_zero`, and
  `checkGameOver_eq_blackWins_of_stuck_red` prove exact status precedence:
  half-move draw threshold first, then missing Red, then missing Black, then no
  legal moves for the player to move.
- `applyHop_terminal`, `applyHop_reject_of_no_match`,
  `applyHop_rejected_unchanged`, and `applyHopNat_out_of_range` prove exact
  rejection behavior: terminal states reject every hop, non-matching hops
  reject unchanged with the all-false `invalidResult`, raw indices outside
  `0..31` reject unchanged, and a rejected hop leaves `stateHash` fixed
  (`stateHash_rejected_unchanged`).
- `applyChosen_valid`, `applyChosen_isJump`, `applyChosen_crowned`,
  `applyChosen_turnComplete`, and the continuation/complete state field lemmas
  tie `ApplyResult` and next-state fields to the Rust computation.

### Reachability invariant

`Inv` bundles:

- Red and Black board counts each `≤ 12`;
- no Red man on row 0 and no Black man on row 7;
- `halfMovesNoProgress ≤ 65535` and `moveCount ≤ 2^32 - 1`;
- `winner = checkGameOver board turn halfMovesNoProgress`;
- a pending continuation contains the active player's piece at that square and
  at least one further jump;
- `winner = ongoing` implies `halfMovesNoProgress < 80`.

`State.new_inv` proves the initial state satisfies `Inv`; `applyChosen_inv` and
`applyHop_inv` prove every hop preserves it; and `Reachable.inv` lifts this to
every state reachable by any finite sequence of hops. `Reachable.mem_legalMoves_iff`
combines reachability with the legal-move membership equivalence.

### Evaluation, difficulty, and hash facts

- `evaluateBoard_black` and `evaluateBoard_opponent` prove evaluation
  perspective negation (`evaluateBoard b p.opponent = -evaluateBoard b p`).
- `Difficulty.next_cycle` proves the Easy → Medium → Hard → Easy cycle;
  `evaluateBoard` and all `Difficulty` metadata are compared in conformance.
- `stateHash_eq_of_fields` shows the hash depends only on board, turn,
  continuation square, and winner; `stateHash_update_counters` shows counter
  changes do not affect it; `initial_stateHash` pins the initial `0x08f16feb`.

## Conformance coverage

`./check_conformance.sh` builds both oracles and diffs a **200-line, 22,471-byte**
report byte for byte. It covers:

- **Constants and metadata**: piece/player codes, draw threshold 80, move-list
  capacity 48, material weights, and all three difficulty presets plus six
  `Difficulty::from_i32` inputs.
- **Geometry**: all 32 square mappings (row, col, dark-square check, coordinate
  round-trip, notation round-trip, centre/edge flags) plus 3 invalid coordinate
  cases and 2 invalid notation cases.
- **Initial position**: full state key, hash, counts, kings, legal list of 7
  opening steps, and one line per legal move.
- **Terminal status**: 12 `check_game_over` fixtures covering ongoing, draw
  threshold 80, draw precedence over material/emptiness, empty board with
  Black-wins precedence, single-colour boards, and blocked-possession cases.
- **Evaluation**: 7 boards evaluated from both perspectives with negation
  assertion.
- **State fixtures**: 10 constructed states (`initial`, `mandatory_capture`,
  `crowning_jump`, `crowning_step`, `king_jumps`, `required_lock`,
  `terminal_reject`, `draw_ready`, `man_reset`, `counter_boundary`) with full
  state key/hash/counts/kings/legal list and all 22 legal hops applied, checking
  exact result fields and next state/hash.
- **Exhaustive hop matrices**: for each of the 10 state fixtures, all
  `32 × 32 = 1,024` ordered `(from, to)` pairs are applied — **10,240
  transitions** in total (21 valid, 10,219 rejected-and-unchanged) — with an
  FNV-1a 64 digest over each result/state line. `counter_boundary` additionally
  checks `half_moves_no_progress = 65535` saturation and
  `move_count = 4294967295` wrapping to 0.
- **Scripted traces**: 8 traces / 24 hop actions covering an alternating
  opening sequence, mandatory multi-jump with rejected non-captures and
  continuation-lock rejection, crowning jump terminating the turn despite a
  further jump existing, crowning step, draw rule at 80 half-moves followed by
  terminal rejection, man-move counter reset, terminal rejection, and
  continuation-lock exactness.
- **Raw API boundaries**: 7 raw `apply_hop` calls including `from`/`to` values
  `32` and `255` (rejected unchanged), plus 37 `get_piece_jumps`/
  `get_piece_steps` lookups over `from = 0..35` and `255` (out-of-range returns
  empty).
- **Bounded perft from `initial`**: hop-sequence counts for depths `1..5`:
  `7, 49, 302, 1,469, 7,361`; plus an FNV-1a 64 digest of leaf state keys at
  depth 4 (`count = 1,469`, `fnv = 0x2d5d0125d2059910`). Perft counts hops
  (multi-jump continuations count as separate hops), matching `apply_hop`.

## Trust boundaries and non-goals

- **Conformance is differential testing (L2), not a machine-checked refinement
  theorem.** Lean definitions are compared against the Rust crate over the
  report corpus; Rust source is not proved equivalent to Lean.
- **Search/minimax is out of scope.** `quiescence_search`, `minimax`,
  `select_best_move`, and `select_full_ai_turn` are not modeled or checked; no
  optimality or AI-selection claim is made. `Difficulty` metadata and
  `evaluate_board` (with perspective-negation proof) are modeled.
- **Bounded stored-field domains.** Lean stores `must_continue_from : Option
  (Fin 32)`, `winner : Winner` (4 constructors), and `Piece` (5 constructors),
  while Rust exposes `Option<u8>`, `i8`, and `i8` fields that could be mutated
  to other values. The model and conformance target well-formed states; raw
  out-of-range *function arguments* (`apply_hop` indices and lookup indices)
  are checked, but corrupted stored piece/winner/continuation codes are outside
  the Lean type boundary.
- **`CheckersMove` shape.** The model stores `captured : Option (Fin 32)`
  (Rust uses `0xFF` as the non-jump sentinel). State-machine conformance drives
  moves produced by `legal_moves`; it does not directly feed malformed
  `CheckersMove` values to the public `apply_move_in_place`/`undo_move_in_place`
  helpers. Proofs of move application assume moves satisfy `IsStep`/`IsJump`.
- **Fixed move-list capacity.** `getLegalMoves` mirrors Rust's 48-entry cap by
  truncating after the generated order. Soundness holds unconditionally;
  completeness of `mem_getLegalMoves_none_iff` assumes `playerCount ≤ 12`
  (guaranteed by `Inv` for reachable states). Raw boards with more than 12
  pieces of one colour could truncate similarly on both sides but are outside
  the proved completeness condition.
- **Counter bounds.** `halfMovesNoProgress` and `moveCount` are `Nat` in Lean
  with exact saturation/wrapping helpers and `Inv` bounds matching `u16`/`u32`;
  the `counter_boundary` fixture checks both maxima explicitly.
- **Perft depth is bounded by Lean oracle runtime.** Depth 5 counts and the
  depth-4 leaf digest are included; depths beyond that are not part of the
  checked report. No solved-game or full state-space reachability count is
  claimed.
- **Integer domains.** Material evaluation uses Lean `Int` to mirror Rust `i32`;
  with the fixed weights and a 32-square board, scores are far inside `i32`
  range. No floating-point or rendering/host presentation code is in scope.

## Commands

From this directory (Lean via `elan` pinned to `leanprover/lean4:v4.37.1` is
required, plus Rust stable for `rust_conformance`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./check_conformance.sh
```

The Rust package has its own `[workspace]` marker so it stays outside the
repository Cargo workspace. Set `CHECKERS_PROGRESS=1` on either oracle to print
section names to stderr while debugging; the conformance script does not use
it. Generated `.lake/`, `rust_conformance/target/`, and
`rust_conformance/Cargo.lock` artifacts are ignored.

## Source crate

- crates/ldlt-checkers (`src/lib.rs`); docs: `crates/ldlt-checkers/README.md`, `crates/ldlt-checkers/docs/ENGINE.md`
