# API

## Installation

Add it from crates.io:

```toml
[dependencies]
ldlt-mines = "0.1"
```

The library imports as `ldlt_mines`.

## Surface

| Item | Description |
| --- | --- |
| `BoardState::new(seed: u64, num_bombs: u8, rules: Rules) -> BoardState` | Build a deterministically seeded 8×8 board. `num_bombs` is clamped to 63. |
| `BoardState::from_mine_mask(mine_mask: u64, rules: Rules) -> BoardState` | Build a board with bombs at exactly the set bits of `mine_mask` (no seed; `seed` is `0`). Useful for pinned fixtures, replays, and benchmarks. A full mask has no safe cells and can never be won. |
| `BoardState::step(&mut self, action: Action) -> StepResult` | Apply an action and return its outcome. |
| `BoardState::get_observation(&self, out: &mut [f32; 64])` | Encode the *visible* board for a model. |
| `BoardState::get_action_mask(&self, out: &mut [f32; 64])` | 1.0 for legal reveal targets, 0.0 otherwise. All zeros once the game is terminal. |
| `Action { action_type: ActionType, cell: u8 }` | A move on a cell in `0..64`. |
| `ActionType::{Reveal, Flag}` | The two move kinds. |
| `Rules { max_strikes: u8 }` | `1` = classic sudden death, `3` = shielded, etc. |
| `StepResult { valid_move, newly_revealed, hit_bomb, terminal, won }` | Per-move feedback. |

Cells are indexed row-major: `cell = row * 8 + col`, with `row, col` in `0..8`.
See [Engine & rules](ENGINE.md) for the encodings and semantics.

## Quickstart

```rust
use ldlt_mines::{Action, ActionType, BoardState, Rules};

// Deterministic board: seed 42, 10 bombs, classic sudden-death rules.
let mut board = BoardState::new(42, 10, Rules::default());

// The very first reveal is guaranteed safe.
let result = board.step(Action {
    action_type: ActionType::Reveal,
    cell: 27,
});
assert!(result.valid_move);
assert!(!result.hit_bomb);

// Flag a cell; revealing it afterwards is rejected.
board.step(Action { action_type: ActionType::Flag, cell: 0 });
let rejected = board.step(Action { action_type: ActionType::Reveal, cell: 0 });
assert!(!rejected.valid_move);

// Read the agent-facing tensors.
let mut observation = [0f32; 64];
let mut action_mask = [0f32; 64];
board.get_observation(&mut observation);
board.get_action_mask(&mut action_mask);
```

A full, runnable demo (renders the board and plays greedily until the game ends)
lives in [`examples/quickstart.rs`](../examples/quickstart.rs):

```sh
cargo run --example quickstart
```

For ONNX policy inference, see [`examples/onnx_policy.rs`](../examples/onnx_policy.rs)
and [Models](MODELS.md).
