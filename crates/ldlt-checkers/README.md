# ldlt-checkers

A deterministic, `no_std` English Draughts state machine and alpha-beta minimax
engine.

Extracted from the `wasm-fb` appliance. The framebuffer application stays in
that project; this crate owns the rules and search only.

## What it is

- **English Draughts rules.** 8×8 board, 32 playable squares, mandatory jumps,
  multi-jump chains, crowning, and the 80-half-move draw rule.
- **Deterministic.** Same position plus move sequence produces the same state
  and 32-bit state hash.
- **`no_std`, zero allocation, zero dependencies.**
- **`#![forbid(unsafe_code)]`.**
- **Search included.** Fixed-capacity move lists, alpha-beta minimax, and a
  deterministic AI turn helper with difficulty presets.

## Install

```toml
[dependencies]
ldlt-checkers = "0.1"
```

The library name is `ldlt_checkers`.

## Quick start

```rust
use ldlt_checkers::{CheckersState, PLAYER_RED};

let state = CheckersState::new();
assert_eq!(state.turn, PLAYER_RED);
assert!(!state.legal_moves().is_empty());
```

## Formal verification

The repository includes a self-contained Lean 4 model and proof suite under
`lean/checkers/`, with kernel-checked proofs and no added axioms:

- geometry/coordinate bounds, piece counts, board-count updates, mandatory
  captures, multi-jump continuation locks, crowning, counters, terminal/status
  consistency, hash, and evaluation perspective
- legal move soundness and completeness (completeness conditional on the
  reachable `playerCount ≤ 12` bound), exact transition/rejection behavior,
  and reachability invariant preservation
- Rust/Lean differential conformance over 10,240 ordered `(from,to)`
  transitions, terminal/eval/geometry fixtures, scripted traces, and perft
  from initial through depth 5 (`7, 49, 302, 1,469, 7,361`)

Search/minimax/AI selection are outside the Lean model scope. From the
repository root:

```sh
make lean-check-checkers
```

See `lean/checkers/README.md` for layout, coverage, and trust boundaries. The
Lean project is repository verification tooling and is not part of the
published crate package.

## Testing

```sh
cargo test
cargo test --release
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo build --target wasm32-unknown-unknown
```

## License

MIT — see [LICENSE](LICENSE).
