# Lean 4 verification projects for `ldlt-games`

This directory is the Lean 4 verification tree for the workspace. Every game
engine and tabletop primitive crate has a self-contained project under
`lean/<engine>/`, pinned to the same Lean toolchain and using Lean core without
Mathlib.

## Engine index

| Engine | Lean project | Source crate docs | Verification level |
| --- | --- | --- | --- |
| `ldlt-ttt` | [`ttt/`](ttt/README.md) | `crates/ldlt-ttt` | L2 + game theory |
| `ldlt-mines` | [`mines/`](mines/README.md) | `crates/ldlt-mines` | L2 |
| `ldlt-umpire` | [`umpire/`](umpire/README.md) | `crates/ldlt-umpire` | L2 |
| `ldlt-theseus` | [`theseus/`](theseus/README.md) | `crates/ldlt-theseus` | L2 |
| `ldlt-bym` | [`bym/`](bym/README.md) | `crates/ldlt-bym` | L2 |
| `ldlt-color-cube` | [`color-cube/`](color-cube/README.md) | `crates/ldlt-color-cube` | L2 |
| `ldlt-checkers` | [`checkers/`](checkers/README.md) | `crates/ldlt-checkers` | L2 |
| `ldlt-chess` | [`chess/`](chess/README.md) | `crates/ldlt-chess` | L2 |
| `ldlt-rng` | [`rng/`](rng/README.md) | `crates/ldlt-rng` | L2 |
| `ldlt-cards` | [`cards/`](cards/README.md) | `crates/ldlt-cards` | L2 |
| `ldlt-dice` | [`dice/`](dice/README.md) | `crates/ldlt-dice` | L2 |
| `ldlt-solitaire` | [`solitaire/`](solitaire/README.md) | `crates/ldlt-solitaire` | L2 |
| `ldlt-blackjack` | [`blackjack/`](blackjack/README.md) | `crates/ldlt-blackjack` | L2 |
| `ldlt-euchre` | [`euchre/`](euchre/README.md) | `crates/ldlt-euchre` | L2 |
| `ldlt-poker` | [`poker/`](poker/README.md) | `crates/ldlt-poker` | L2 |
| `ldlt-hearts` | [`hearts/`](hearts/README.md) | `crates/ldlt-hearts` | L2 |
| `ldlt-spades` | [`spades/`](spades/README.md) | `crates/ldlt-spades` | L2 |
| `ldlt-cribbage` | [`cribbage/`](cribbage/README.md) | `crates/ldlt-cribbage` | L2 |

Each project directory contains:

- `lean-toolchain` — pinned to `leanprover/lean4:v4.37.1`
- `lakefile.toml` — Lean library and conformance executable
- Lean modules — mirror of the Rust state machine/rules plus proofs
- `rust_conformance/` — standalone Rust oracle (own `[workspace]`) driving the
  actual crate
- `check_conformance.sh` — builds both sides and byte-diffs their reports
- `README.md` — scope, proved guarantees, conformance coverage, trust
  boundaries, commands, and source crate references

## Verification levels

- **L1:** Lean rule/state model, invariants, and transition proofs.
- **L2:** L1 plus exhaustive/differential Rust/Lean conformance.
- **L3:** L2 plus a machine-checked refinement/bridge to Rust source or a
  generated implementation.

All eighteen projects currently target L1 + L2 (plus `ldlt-ttt`'s minimax draw
theorem). No project currently claims L3. Differential conformance is strong
evidence but is not a refinement theorem.

See [`TRUST.md`](TRUST.md) for the central trust-boundary and non-goal matrix,
and [`LESSONS.md`](LESSONS.md) for the retrospective and roadmap.

## Common commands

From the repository root:

```sh
make lean-check                 # metadata checks + all eighteen proof/conformance projects
make lean-check-ttt
make lean-check-mines
make lean-check-umpire
make lean-check-theseus
make lean-check-bym
make lean-check-color-cube
make lean-check-checkers
make lean-check-chess
make lean-check-rng
make lean-check-cards
make lean-check-dice
make lean-check-solitaire
make lean-check-blackjack
make lean-check-euchre
make lean-check-poker
make lean-check-hearts
make lean-check-spades
make lean-check-cribbage
make lean-conformance-lint      # fmt + clippy on all standalone Rust conformance packages
make lean-meta-check            # toolchain consistency + no sorry/admit guard + native_decide report
make lean-report                # write target/lean-report/ summary + Lean source archive
```

`make check` includes the Rust tests/lints, all Lean checks, and the standalone
conformance lint. CI runs the same targets on pushes and pull requests.

Directly in an engine directory:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./check_conformance.sh
```

Requirements:

- Lean 4 via `elan` (each project's `lean-toolchain` pins the version).
- Rust stable (for the `rust_conformance` packages).

## Changing a verified engine

1. Change the Rust engine and Lean model deliberately together; do not update
   only one side to make conformance pass.
2. Update proofs/invariants affected by new state or transitions; do not add
   `sorry`/`admit` (the metadata guard rejects them).
3. Update conformance corpora/transcripts when observable behavior changes.
4. Run `make lean-check-<engine>`, then the full `make lean-check`.
5. If a new approximation, bounded fuel, trusted finite check, or omitted rule
   is introduced, document it in the engine README and update
   [`TRUST.md`](TRUST.md).
6. Keep crate README/architecture verification sections pointing to the
   repository docs; avoid relative links that break in published crate
   packages.

## CI and release workflow

- `.github/workflows/ci.yml` installs/caches Lean/`elan` and runs
  `make lean-check` plus `make lean-conformance-lint` on pushes to `main` and
  pull requests. This is the build verification gate.
- The proof projects are repository tooling and are not included in published
  crate packages; crate `cargo package` output covers only `crates/<engine>`.
- The release graph-index workflow does not publish Lean outputs. A separate
  optional `.github/workflows/lean-verification-report.yml` workflow
  (`workflow_dispatch` or on `release: published`) reruns verification and
  uploads `target/lean-report/` (summary + Lean source archive) as an artifact
  without coupling it to crate publishing.
