# ldlt-mines

A deterministic, `no_std` 8×8 Minesweeper state machine for reinforcement
learning and solver research.

The engine is the published `ldlt-mines` crate. Browser harnesses, ONNX policy
checkpoints, and showcase assets are intentionally separate.

## What it is

- **One 8×8 board.** Seeded bomb placement, reveal/flag actions, safe first
  reveal, cascade, strikes, and win/loss.
- **`no_std`, allocation-free.** A flat 64-cell `u64` bitboard, no heap, no OS.
- **Deterministic.** The same `(seed, actions)` sequence produces the same board
  on native and Wasm targets.
- **Agent-shaped.** `[f32; 64]` observation and action-mask tensors.
- **Verifiable fixtures.** `from_mine_mask` pins exact boards without hunting
  for seeds.
- **Tiered tests.** Fast default suites, golden fixtures, property tests, and
  exhaustive `#[ignore]` families for larger bomb counts.

## Install

```toml
[dependencies]
ldlt-mines = "0.1"
```

The library name is `ldlt_mines`.

## Quick start

```rust
use ldlt_mines::{Action, ActionType, BoardState, Rules};

let mut board = BoardState::new(42, 10, Rules::default());

let result = board.step(Action {
    action_type: ActionType::Reveal,
    cell: 27,
});
assert!(result.valid_move);
assert!(!result.hit_bomb); // the first reveal is safe

board.step(Action {
    action_type: ActionType::Flag,
    cell: 0,
});

let mut observation = [0f32; 64];
let mut mask = [0f32; 64];
board.get_observation(&mut observation);
board.get_action_mask(&mut mask);

assert_eq!(observation.len(), 64);
assert_eq!(mask.len(), 64);
```

Run the examples:

```sh
cargo run --example quickstart
cargo run --example replay
```

## Public surface

```text
BoardState::new(seed, num_bombs, rules)
BoardState::from_mine_mask(mask, rules)
BoardState::step(action) -> StepResult
BoardState::get_observation(&mut [f32; 64])
BoardState::get_action_mask(&mut [f32; 64])
Action { action_type: Reveal | Flag, cell: 0..63 }
Rules { max_strikes }
```

## Formal verification

The repository includes a self-contained Lean 4 model and proof suite for this
crate under `lean/mines/`:

- `BoardInvariant` and transition preservation for construction, safe-first
  relocation, cascade closure, strikes, terminal states, and wins
- exact rejection/acceptance behavior, terminal absorption, action-mask
  correctness, and observation consistency
- Rust/Lean differential conformance across 456 seeded boards, all 2,081
  0/1/2-bomb mask boards, 274,692 one-step transitions, and 13 scripted traces

From the repository root:

```sh
make lean-check-mines
```

See `lean/mines/README.md` for layout, trust boundaries, and details. The Lean
project is repository verification tooling and is not part of the published
crate package.

## Testing

```sh
cargo test
cargo test --release
cargo test --release -- --ignored   # exhaustive families
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo build --target wasm32-unknown-unknown
```

## License

Licensed under either of:

- MIT
- Apache-2.0

at your option. See [LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE).
