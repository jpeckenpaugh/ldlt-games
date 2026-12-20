# ldlt-ttt

A deterministic, `no_std` Rust state machine for **best-of-N tic-tac-toe**,
with a self-describing contract and generated manual. N is selectable from
**1 to 10 rounds**, and each round is a fixed 3×3 board.

The core is published as `ldlt-ttt`; the terminal harness lives in the same
repository as the unpublished `ldlt-ttt-cli` package.

## What it is

- **A match owns rounds.** `Game` owns the format, the current `Round`, the
  round-result history, and the match status. `Game::apply` is the only mutator.
- **`no_std`, zero dependencies, allocation-free.** No heap, no OS, no clock,
  no randomness.
- **Deterministic.** The same configured round count plus action transcript
  produces the same board, score, status, and FNV-1a state hash on every host.
- **Best-of-N, early clinch.** A player wins as soon as the opponent cannot
  catch up. Otherwise the higher round-win count after the scheduled rounds
  wins, and equal round wins are a match draw.
- **Alternating opener.** Round 1 starts with X; the opening player alternates
  each round. Drawn rounds still advance the alternation.
- **Self-describing.** The contract declares the action vocabulary, manifest,
  help, and full manual. The manual is generated from the same declarations
  used for dispatch.

## Install

```toml
[dependencies]
ldlt-ttt = "0.1"
```

The library name is `ldlt_ttt`.

## Quick start

```rust
use ldlt_ttt::{Action, Game, MatchStatus};

let mut game = Game::new(3).unwrap(); // best of 3
game.apply(Action::Place(4)).unwrap(); // X takes the center
assert_eq!(game.round().turn(), ldlt_ttt::Mark::O);
assert_eq!(game.status(), MatchStatus::InProgress);

let mut report = String::new();
game.write_report(&mut report).unwrap();
print!("{report}");
```

Run the examples:

```sh
cargo run -p ldlt-ttt --example quickstart
cargo run -p ldlt-ttt --example replay
```

## Contract and manual

The machine can describe itself without external documentation:

```rust
use ldlt_ttt::contract;

let mut manifest = String::new();
contract::write_manifest(&mut manifest).unwrap();
assert!(manifest.contains("game|lodolite-ttt"));
```

The contract declares:

```text
rounds_min|1
rounds_max|10
rounds_default|3
opening|X_first_then_alternate
clinch|opponent_cannot_catch_up
draw|equal_wins_after_all_rounds
tiebreak|none
actions|place,next_round,reset
```

## Formal verification

The repository includes a Lean 4 formal model and proof suite for this crate
under `lean/ttt/` at the repository root. It proves:

- round reachability invariants, exact rejection behavior, and transition
  preservation
- match invariants for best-of-N history, scoring, early clinch/draw,
  alternating openers, reset, format validation, and bounds
- optimal play from an empty single-round board is a draw (neither player can
  force a win; the finite minimax check uses Lean's `native_decide`)
- FNV-1a, contract fingerprint, and `Round`/`Game` state-hash parity with the
  Rust implementation
- Rust/Lean conformance over all 10,956 reachable single-round states (both
  openers), state hashes, contract fingerprint, plus scripted match traces

From the repository root:

```sh
make lean-check
```

See `lean/ttt/README.md` for module layout and proof details,
`lean/README.md` for the verification index, and `lean/LESSONS.md` for the
retrospective and rollout plan. The Lean project is repository verification
tooling and is not part of the published crate package.

## Test

```sh
cargo test
cargo test --release
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo build --target wasm32-unknown-unknown
```

## License

MIT — see [LICENSE](LICENSE).
