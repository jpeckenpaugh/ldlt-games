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

## Formal verification

The repository includes a self-contained Lean 4 model and proof suite under
`lean/chess/`, with kernel-checked proofs and no added axioms:

- board/piece bounds, unique kings, `StateInv`, en-passant and history bounds,
  and preservation by legal moves
- legal move generator structural membership, own-king safety after every
  legal move, no king captures/targets, and castling path/rights/attack rules
- promotion, capture/halfmove resets, en-passant characterization, normal/
  castling/en-passant board updates, turn switching, exact rejection, and
  status characterizations
- Rust/Lean differential conformance over FEN/default listings, 28 perft lines
  across 10 fixtures (initial depth 4 = 197,281; Kiwipete depth 3 = 97,862),
  scripted games, apply/rejection cases, and exhaustive tree digests

Search/evaluation/AI move selection and threefold/insufficient-material rules
are outside scope (matching the crate's implemented rule set). From the
repository root:

```sh
make lean-check-chess
```

See `lean/chess/README.md` for layout, coverage, and trust boundaries. The Lean
project is repository verification tooling and is not part of the published
crate package.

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
