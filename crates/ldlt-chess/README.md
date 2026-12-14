# ldlt-chess

A deterministic, `no_std` chess state machine, legal move generator, and
alpha-beta minimax search.

Extracted from the `wasm-fb` appliance. The framebuffer application stays in
that project; this crate owns the rules and search only.

## What it is

- **Full 8×8 chess rules.** Castling, en passant, promotion, check, checkmate,
  stalemate, and the 50-move draw.
- **Deterministic.** Same position plus move sequence produces the same state
  and 32-bit state hash.
- **`no_std`, zero allocation, zero dependencies.**
- **`#![forbid(unsafe_code)]`.**
- **Search included.** Fixed-capacity legal move buffers and alpha-beta minimax.

## Install

```toml
[dependencies]
ldlt-chess = "0.1"
```

The library name is `ldlt_chess`.

## Quick start

```rust
use ldlt_chess::{ChessMove, ChessState, MoveBuffer};

let mut state = ChessState::new();
assert!(state.apply_move(ChessMove::new(12, 28))); // e4

let mut legal = MoveBuffer::new();
state.legal_moves(&mut legal);
assert!(legal.count > 0);
```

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
