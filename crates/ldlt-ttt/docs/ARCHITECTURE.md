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
