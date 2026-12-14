# ldlt-games

A collection of deterministic `no_std` rule engines for classic games and
puzzles. Most are allocation-free; `ldlt-bym` requires `alloc`. Each crate owns
the rules and state transitions for one game — no I/O, no wall clock, and no
ambient randomness — so a given action transcript always produces the same
state and hash on every host. The
engines are intended to be embedded in firmware, browsers, and reinforcement
learning harnesses, with presentation and solvers kept in separate crates.

| Crate | Game | Package |
| --- | --- | --- |
| `ldlt-chess` | Chess: full rules, legal move generation, alpha-beta minimax | `ldlt-chess` |
| `ldlt-checkers` | English Draughts: mandatory jumps, multi-jumps, crowning, minimax | `ldlt-checkers` |
| `ldlt-mines` | 8×8 Minesweeper for reinforcement learning and solver research | `ldlt-mines` |
| `ldlt-color-cube` | 3×3×3 colour cube: cubie model, 54 facelets, 18 face turns | `ldlt-color-cube` |
| `ldlt-bym` | Byte-Y-Mice tick-driven maze-chase engine | `ldlt-bym` |
| `ldlt-theseus` | Theseus, Shannon's maze-solving mouse, on a reconfigurable 5×5 maze | `ldlt-theseus` |
| `ldlt-umpire` | UMPIRE RPS-0: rules, AI, replay, and canonical events | `ldlt-umpire` |
| `ldlt-ttt` | Best-of-N tic-tac-toe with a self-describing contract and manual | `ldlt-ttt` |
| `ldlt-ttt-cli` | Terminal reference harness for `ldlt-ttt` (bin `ttt`, not published) | `ldlt-ttt-cli` |

## Licenses

Licenses vary per crate. Each crate keeps its own license files, and its
`Cargo.toml` `license` field is authoritative: `ldlt-chess`, `ldlt-checkers`,
`ldlt-bym`, `ldlt-umpire`, `ldlt-ttt`, and `ldlt-ttt-cli` are MIT, while
`ldlt-mines`, `ldlt-color-cube`, and `ldlt-theseus` are MIT OR Apache-2.0.

## Build and test

The workspace targets Rust stable. Library crates are `no_std`; the CLI is a
normal binary.

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
cargo build --workspace --target wasm32-unknown-unknown
```

Some suites are exhaustive or property-based and can take noticeably longer
than the rest; run them directly when iterating:

```sh
cargo test --workspace --release
cargo test -p ldlt-mines --release -- --ignored
```

## Package verification

Only the eight library crates are publishable; `ldlt-ttt-cli` sets
`publish = false`. Verify a crate's published file set with:

```sh
for c in ldlt-chess ldlt-checkers ldlt-mines ldlt-color-cube \
         ldlt-bym ldlt-theseus ldlt-umpire ldlt-ttt; do
  cargo package -p "$c" --list
done
```

The `Makefile` wraps the same commands CI runs:

```sh
make check
make test
make lint
make wasm
make package-check
```
