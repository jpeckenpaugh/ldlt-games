# Lean 4 model and proofs for `ldlt-ttt`

This project formalizes the best-of-N tic-tac-toe state machine from
`crates/ldlt-ttt` in Lean 4, proves its rule and match invariants, checks the
optimal-play result for single-round tic-tac-toe, and includes a Rust/Lean
conformance bridge including hash and contract-fingerprint parity.

Return to the [verification index](../README.md), [trust boundaries](../TRUST.md),
or the [retrospective and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltTtt/Round.lean` | Model of `Round`: board, marks, win lines, rejection order, `place`, `isLegal`, `legalMask`; reachability invariant and preservation proof; exact rejection theorems |
| `LdltTtt/Game.lean` | Model of `Game`: best-of-N history, early clinch/draw, alternating openers, `apply`, `reset`, `resetWithRounds`; `GameInvariant` preservation and high-level guarantees |
| `LdltTtt/Hash.lean` | FNV-1a 64 model, contract manifest/actions/fingerprint, `Round`/`Game` state-hash serialization with golden vectors, congruence/determinism and sensitivity witnesses |
| `LdltTtt/GameTheory.lean` | Bitboard minimax evaluator and the proof that optimal play from the empty board is a draw (so neither player can force a win) |
| `Main.lean` | Executable conformance oracle emitting exhaustive single-round state/transition data, hashes/contract fingerprint, and scripted match/API traces |
| `rust_conformance/` | Standalone Rust program producing the same oracle directly from `ldlt-ttt` |
| `check_conformance.sh` | Builds both sides and diffs their outputs |

## Proved guarantees

- **Round invariants** (`RoundInvariantFrom`): ply bounds, X/O count parity
  relative to the opening mark, turn alternation, and stored status/winning-line
  consistency with the board and `findWin`.
- **Round transitions**: every accepted `place` preserves the invariant;
  accepted moves require an in-progress round, an in-range square, and an empty
  cell; each rejection returns the exact `RoundReject` value.
- **Match invariants** (`GameInvariant`): round count in `1..=10`, result list
  length and completed-prefix shape, terminal-only stored results, completed
  round bound, active-round slot, decided status, and current-round invariant
  using the parity-derived opener.
- **Match guarantees**: `apply` preserves `GameInvariant`; score totals equal
  completed rounds; X/O wins enforce the early-clinch inequality; a draw means
  equal wins after all scheduled rounds; `NextRound` preserves format/history
  and applies the alternating opener; bounds hold for `remainingRounds` and
  `roundNumber`; reset preserves the configured round count.
- **Hashes and contract**: FNV-1a 64 structural laws and golden vectors;
  contract fingerprint equals the Rust golden `0x3eaa_ab20_2591_e6a5`;
  `Round`/`Game` state-hash serialization matches Rust, with congruence,
  determinism, winning-line irrelevance, and field-sensitivity results.
- **Game theory**: `GameTheory.optimal_play_is_draw` and
  `neither_player_can_force_win` for optimal play from an empty board.

## Conformance coverage

`check_conformance.sh` compares two independently implemented oracles (Lean vs
`ldlt-ttt` Rust crate) byte-for-byte:

- exhaustive single-round state/transition graph for both openers
  (10,956 reachable states),
- contract fingerprint and `Round`/`Game` state hashes,
- results, score/status, legality masks, and derived getters,
- scripted best-of-N traces covering clinches, draws, rejects, reset, format
  validation, and API probes.

## Trust boundaries and non-goals

- Differential conformance is L2 evidence, not a machine-checked refinement
  theorem from the Rust source to Lean.
- The finite minimax draw computation and finite golden hash/fingerprint
  witnesses use `native_decide` (Lean's compiled evaluator). FNV structural
  laws and state-machine/rule invariants are kernel-checked.
- Match-level behavior is covered by scripted transcripts and API probes, not
  an exhaustive match-state enumeration.
- Contract/docs formatting beyond the modeled manifest/actions/fingerprint is
  outside the proof scope.

See [`../TRUST.md`](../TRUST.md) for the cross-engine registry.

## Commands

From the repository root:

```sh
make lean-check-ttt
```

Or directly in this directory:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./check_conformance.sh
```

Requirements:

- Lean 4 via `elan`; `lean-toolchain` pins `leanprover/lean4:v4.37.1`.
- Rust stable (for the `rust_conformance` program).

Generated `.lake/` and `target/` directories are ignored.

## Source crate

- `crates/ldlt-ttt` (`src/round.rs`, `src/game.rs`, `src/hash.rs`,
  `src/contract.rs`)
- Crate docs: `crates/ldlt-ttt/README.md`,
  `crates/ldlt-ttt/docs/ARCHITECTURE.md`
