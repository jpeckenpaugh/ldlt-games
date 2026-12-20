# Architecture

`ldlt-ttt` is a small deterministic state machine with three layers:

```text
src/round.rs      one 3×3 round
src/game.rs       best-of-N match over rounds
src/contract.rs   manifest, help, manual, fingerprint
src/hash.rs       FNV-1a 64
```

## Round

A `Round` owns:

- nine cells
- the active mark
- the round status
- the ply count
- the winning line

`Round::place` is the only mutator. Rejections do not change the round.

## Match

A `Game` owns:

- the configured round count, 1..=10
- the current or last-played `Round`
- a fixed `Option<RoundStatus>` result history
- the match status

The match ends when one player cannot be caught:

```text
X wins if x_wins > o_wins + remaining_rounds
O wins if o_wins > x_wins + remaining_rounds
otherwise, after the last round:
  higher round-win count wins
  equal round-win count is a draw
```

Round 1 opens with X. Later rounds derive their opener from completed-round
parity: round 2 opens with O, round 3 with X, and so on. Drawn rounds advance the
alternation.

## Contract

The contract is generated from the same declarations used by dispatch:

- canonical line-oriented manifest
- short help
- full manual
- action/argument declarations
- FNV-1a contract fingerprint

The manifest declares the configurable format, opener rule, clinch rule, draw
rule, actions, and rejections.

## Determinism

`Game::state_hash` covers:

- contract fingerprint
- configured round count
- match status
- round-result history
- current round hash

The same configured round count plus ordered action transcript produces the
same board, score, status, and hash on every host.

## Formal model (`lean/`)

The repository carries a Lean 4 model of this architecture alongside the Rust
crate:

| Lean file | Mirrors | Main results |
| --- | --- | --- |
| `lean/ttt/LdltTtt/Round.lean` | `Round` / `src/round.rs` | Reachability invariant (`RoundInvariantFrom`) preserved by `place`; legal-move characterization; exact rejection reasons |
| `lean/ttt/LdltTtt/Game.lean` | `Game` / `src/game.rs` | `GameInvariant` preserved by `apply`; completed-prefix history, score totals, early clinch/draw semantics, alternating opener, reset/format, and bounds |
| `lean/ttt/LdltTtt/Hash.lean` | `hash.rs` / contract / state hashes | FNV-1a structural laws and vectors; contract fingerprint golden value; `Round`/`Game` hash serialization congruence, determinism, winning-line irrelevance, and field sensitivity |
| `lean/ttt/LdltTtt/GameTheory.lean` | single-round game tree | Bitboard minimax evaluator; optimal play from an empty board is a draw and neither player can force a win |
| `lean/Main.lean` | canonical state/transition oracle | Serializes every reachable single-round state/transition and scripted match traces |
| `lean/ttt/rust_conformance/` | actual Rust crate | Produces the same oracle directly from `ldlt-ttt` |

`lean/ttt/check_conformance.sh` (wrapped by `make lean-check-ttt`) compares the Lean
and Rust oracles over the exhaustive single-round transition graph for both
openers (10,956 states), contract fingerprint, state hashes, and scripted
best-of-N traces covering rejects, reset, format validation, and derived
getters. CI runs all Lean checks via `make lean-check` on pushes and pull
requests.
The game-theoretic minimax computation uses Lean's `native_decide`; all
state-machine and match invariants are checked by the Lean kernel.

See `lean/ttt/README.md` for commands and proof details, `lean/README.md` for
the verification index, `lean/TRUST.md` for the cross-engine trust-boundary
registry, and `lean/LESSONS.md` for the retrospective and roadmap.
