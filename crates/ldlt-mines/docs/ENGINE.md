# Engine & rules

`ldlt-mines` is the **engine**, not the whole product. It models one 8×8 board with
`Reveal`/`Flag` actions and returns the agent-facing `[f32; 64]` observation and
action mask. It is deliberately dependency-free and `no_std` (no heap, no I/O),
so the surrounding pieces live where they belong:

| Piece | Where it lives |
| --- | --- |
| Policy training, optimisers, RL algorithms | Consumer crates / notebooks, not this engine |
| ONNX inference and policy evaluation | Separate model/demo projects |
| Rendering, input, match play | Separate browser/demo projects |
| WebAssembly adapter | Separate consumer crate |
| Policy weights | Model artifacts, never part of this crate |
| 6-sided and 3D variants | Separate projects |

A minimal caller that renders the board and plays greedily lives in
[`examples/quickstart.rs`](../examples/quickstart.rs).

## Coordinate system

Cells are indexed row-major: `cell = row * 8 + col`, with `row, col` in `0..8`.

## Observation encoding

`BoardState::get_observation` fills `out[cell]` with:

| Value | Meaning |
| --- | --- |
| `-1.0` | Hidden (unrevealed) cell |
| `-0.5` | Flagged cell |
| `-2.0` | Detonated bomb |
| `0.0 ..= 0.8` | Revealed safe cell's adjacent-bomb count, `count / 10.0` |

This is the human-readable inspection encoding. The ONNX policies use a
different, frozen 8-channel tensor in the consumer policy project.

## Rules modeled

- **Safe first click** — if the very first *reveal* would hit a bomb, that bomb
  is relocated to the lowest-index free cell before the reveal resolves. Flags
  do not count as reveals, so flagging first does not disable the guarantee.
  The exception is a full-mine `from_mine_mask` fixture: it has no free cell to
  relocate into, so the first reveal detonates and the board is unwinnable.
- **Cascade** — revealing a zero-adjacency cell flood-fills (BFS) through
  connected zero cells, revealing their numbered borders. Flagged cells are
  never opened by a cascade.
- **Strikes** — each detonated bomb increments `strikes`; the game ends when
  `strikes >= rules.max_strikes`.
- **Win** — all non-mine cells revealed.
- **Invalid moves** — revealing an opened/flagged cell, flagging an opened cell,
  acting after terminal, or using a cell `>= 64` all return `valid_move = false`
  and do not advance the board.

## Determinism

Bomb placement uses a hand-rolled SplitMix64 PRNG plus rejection sampling over
the 64-cell bitboard. There are no floating-point or platform-dependent
operations in game logic, so a seed fully determines the board across targets
(including Wasm).

## Engine-specific properties

- **Single-board, deterministic.** One 8×8 board per instance; the same
  `(seed, actions)` always produce the same game.
- **Bomb count is clamped to 63** so a seeded board always has at least one safe
  cell. `from_mine_mask` accepts arbitrary masks, including the unwinnable
  full-mine fixture.
- **Observation/action-mask only.** The crate emits the tensors a policy
  consumes; it does not link an inference runtime. See
  [`mines-livive-net`](https://github.com/jpeckenpaugh/mines-livive-net) for a
  reference consumer.
- **Tiered verification.** The default suite covers all 1- and 2-bomb boards,
  samples 3–10, and CI enumerates 4/5/6-bomb families in full. See
  [Testing](TESTING.md).

## Formal model and conformance

The repository contains a Lean 4 project for this engine under `lean/mines/`:

- `lean/mines/LdltMines/Core.lean` mirrors the bitboard state, SplitMix64
  construction, `from_mine_mask`, safe-first relocation, cascade, `step`,
  observation encoding, and action mask.
- `lean/mines/LdltMines/Invariant.lean` proves `BoardInvariant`, transition
  preservation, exact rejection/acceptance behavior, terminal absorption,
  action-mask and observation theorems, and reachable-state corollaries.
- `lean/mines/Main.lean` and `lean/mines/rust_conformance/` independently
  generate and compare exhaustive small-mask transitions, seeded boards, and
  scripted traces via `make lean-check-mines`.

The conformance check is differential (L2), not a machine-checked Rust
refinement theorem; see `lean/mines/README.md` for scope and trust boundaries.
