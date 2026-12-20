# Lessons learned and next steps: Lean verification for `ldlt-games`

This note captures the retrospective from the first end-to-end Lean 4
integration, targeting `ldlt-ttt`, and the rollout path for extending formal
coverage to the other game engines. It has been updated with the first rollout
through the third rollout wave (`ldlt-mines`, `ldlt-umpire`, `ldlt-theseus`,
`ldlt-bym`, `ldlt-color-cube`, `ldlt-checkers`, `ldlt-chess`) and the
`ldlt-ttt` hash/contract strengthening. All eight game engines are now covered.

See [`README.md`](README.md) for the verification index, commands, and CI
setup; see [`TRUST.md`](TRUST.md) for the central trust-boundary registry.

## Scope of the first integration

The first integration covered the whole `ldlt-ttt` behavioral core:

- `Round`: stored state, winning-line detection, rejection order, legality,
  and mask behavior.
- `Game`: best-of-N result history, early clinch/draw, alternating openers,
  reset, and format validation.
- Game theory: finite minimax evaluation of single-round tic-tac-toe from the
  empty board (optimal play is a draw).
- Rust correspondence: an exhaustive single-round conformance walk over both
  openers (10,956 reachable states) plus scripted match and API traces.

## Rollout status

| Engine | Lean project | Current level | Highlights |
| --- | --- | --- | --- |
| `ldlt-ttt` | `lean/ttt/` | L1 + L2 + game theory + hash/contract parity | Round/Game invariants and rejects; FNV-1a, contract fingerprint, `Round`/`Game` state hashes; minimax optimal-play draw theorem; 10,956-state exhaustive round conformance plus match traces |
| `ldlt-mines` | `lean/mines/` | L1 + L2 | Board invariant and transition preservation for construction, relocation, cascade, strikes, terminal/win, action mask, observation; 456 seeded boards, 2,081 mask boards, 274,692 one-step transitions, 13 traces |
| `ldlt-umpire` | `lean/umpire/` | L1 + L2 | Authority/state/phase/scoring/rejection invariants, journal ring proofs, AI range/determinism, contract/parser parity; bounded exhaustive walk 174 states / 3,306 transitions, 80 parse cases, 11 transcripts |
| `ldlt-theseus` | `lean/theseus/` | L1 + L2 | Maze/wall/relay-memory invariants, entry-lock/explore/goal/timeout transitions, autopilot/policy/random determinism, observations; exhaustive one-step families, 150 random-policy vectors, 22 traces |
| `ldlt-bym` | `lean/bym/` | L1 + L2 | Grid/ASCII, pickups/timers, all six creature AIs, friendly/hostile rules, lives/win/lose invariants; 23 full-state traces, bounded depth-3 exhaustive walk 4,389 transitions |
| `ldlt-color-cube` | `lean/color-cube/` | L1 + L2 | Cubie/facelet validity, colour conservation, inverse/order-four move laws, coordinates, notation, SplitMix/slice/scramble laws; exhaustive move sequences lengths 1–3 (6,174 lines), lots of fixtures |
| `ldlt-checkers` | `lean/checkers/` | L1 + L2 | Geometry, mandatory jumps, multi-jump continuation/crowning/counters, status/hash, legal move soundness/completeness; 10,240 ordered transitions, 8 traces, perft initial depth 5 = 7,361 |
| `ldlt-chess` | `lean/chess/` | L1 + L2 | Board/unique-king `StateInv`, legal move king-safety, castling/en-passant/promotion/status, exact rejects; 19 FEN listings, perft initial depth 4 = 197,281, 28 perft lines, 7 games, 3 exhaustive tree digests |

All eight game-engine crates now have Lean projects under
`lean/<engine>/`. The remaining work is depth/optional L3 refinement and
search/game-theoretic results, not additional crate coverage.

## Lessons learned

1. **Deterministic `no_std` state machines are excellent proof targets.**
   Purity, small state, explicit rejects, and no I/O or wall clock make the
   Lean model close to the Rust code. The hard part is usually choosing
   invariants and defining the correspondence boundary, not restating the
   rules.

2. **Separate the rule engine from the peripheral surface.**
   In `ldlt-ttt`, proof effort concentrated on `Round` and `Game`. Contract
   text, manuals, ABI declarations, and formatting are much larger than the
   rules. Formalizing the behavioral core first keeps the proof tractable and
   meaningful.

3. **Mirror observable behavior, including rejection order.**
   Modeling the exact check order (`round_over` → `out_of_range` → `occupied`)
   and the exact result types made the Lean model directly comparable to Rust.
   Rejection theorems and “state unchanged on error” properties were cheap and
   exposed real behavioral edges.

4. **Hidden context may need an explicit ghost parameter.**
   Rust `Round` does not store which player opened it, but alternation and
   parity invariants need that fact. Passing the opener as a ghost parameter to
   `RoundInvariantFrom` kept the Lean state faithful while making the proof
   direct.

5. **Invariants should relate stored fields, not only describe a board.**
   The useful invariant covered board counts, turn parity, stored status,
   winning line, completed-prefix history, derived score, and slot bounds.
   This surfaced important specification edges such as completed results
   forming a prefix and a finished round still occupying its slot before
   `next_round`.

6. **Exhaustive differential conformance is a high-value bridge.**
   Proving that Rust source refines Lean directly is expensive. Separate Lean
   and Rust oracles over all reachable single-round states plus scripted match
   traces gave strong practical confidence cheaply. This is a conformance
   check, not a machine-checked refinement theorem, and should always be
   described as such.

7. **Kernel proof and executable computation have different sweet spots.**
   Structural recursion with explicit fuel made the minimax evaluator
   executable and fast, but kernel reduction over the full game tree was too
   slow; `native_decide` solved it in seconds. That is a real trust boundary to
   document. Rule and invariant proofs remained ordinary kernel-checked Lean
   proofs.

8. **Lean core is enough to start, but representation choices matter.**
   Avoiding Mathlib kept setup tiny. A function `Fin 9 → Option Mark` matched
   Rust nicely, but count and parity proofs became verbose without `Finset`
   conveniences. Explicit finite expansion worked here; larger engines need a
   shared representation strategy or Mathlib.

9. **Keep the conformance package outside the Cargo workspace.**
   Giving each `lean/<engine>/rust_conformance` its own `[workspace]` prevented interference
   with root workspace commands and crate packaging. Pinning
   `lean-toolchain` and wrapping PATH setup in the Makefile kept local and CI
   runs reproducible.

10. **CI integration should be a small verification gate, not a release
    coupling.**
    One `make lean-check` target plus a CI step is enough to keep proofs
    honest. The proof project is repository tooling and does not belong in
    published crate contents or the release graph-index workflow.

11. **Parallel delegation works when ownership boundaries are strict.**
    Splitting engine work into self-contained directories (`lean/mines/`,
    `lean/umpire/`) while keeping shared Makefile/CI/docs manager-owned let
    three streams proceed without edit conflicts. Each project pins its own
    toolchain and owns its conformance oracle/script; integration then only
    adds targets and documentation. Review each result by rebuilding and
    rerunning its conformance script before merging shared wiring.

12. **The pattern generalized cleanly to larger and algebraic engines.**
    Wave 2 proved the same workflow scales: `ldlt-theseus` and `ldlt-bym`
    yielded state-invariant/transition suites (with explicit abstraction
    boundaries), while `ldlt-color-cube` used structural/algebraic laws plus
    finite kernel `decide` table facts. Larger engines benefit from splitting
    finite computational facts (`decide`) from differential corpus conformance
    and documenting unbounded/fueled loops.

13. **Final wave: prioritize rule/move invariants over search proofs.**
    For `ldlt-checkers` and `ldlt-chess`, formalizing move-generation
    soundness/completeness, board/king invariants, special rules, and perft
    conformance delivered high-value assurance without attempting minimax
    optimality or full game-tree proofs. Bounded conformance digests and
    targeted transition semantics exposed and documented edge cases such as
    caller-supplied move flags and counter boundaries.

## Completed in the first rollout wave

- **`ldlt-ttt` hash/contract parity** — added FNV-1a, contract manifest/actions
  fingerprint, and `Round`/`Game` state-hash models/proofs, and extended the
  conformance oracle to compare hashes and the contract fingerprint.
- **`ldlt-mines`** — delivered self-contained Lean model, kernel-checked rule
  invariants, and exhaustive small-mask/seeded conformance.
- **`ldlt-umpire`** — delivered self-contained authority, AI, journal, wire,
  contract, and parser models/proofs with exhaustive bounded conformance.
- **Shared workflow integration** — `make lean-check` ran all three first-wave
  projects; per-engine targets exist; CI installs/caches Lean and runs
  `make lean-check`.

## Completed in the second rollout wave

- **`ldlt-theseus`** — self-contained Lean project with maze/memory/mode/timeout
  invariants, autopilot/policy/random proofs, observation consistency, and
  exhaustive one-step + trace conformance.
- **`ldlt-bym`** — self-contained Lean project with grid/ASCII, pickup/timer,
  creature AI, friendly-rule, life/terminal invariants and full-state
  conformance; explicit assumptions/abstractions documented.
- **`ldlt-color-cube`** — self-contained Lean project with cubie/facelet
  validity, colour conservation, move inverse/order-four laws, coordinate,
  notation, and seeded scramble proofs plus a large differential corpus.
- **Workflow integration after Wave 2** — `make lean-check` ran all six
  projects via per-engine targets and CI cached/ran all six; later extended to
  all eight in Wave 3.

## Completed in the third rollout wave

- **`ldlt-checkers`** — self-contained Lean project with geometry/bounds,
  legal-move soundness/completeness, mandatory capture and multi-jump/crowning
  proofs, counter/terminal/hash invariants, and perft/transition conformance.
- **`ldlt-chess`** — self-contained Lean project with board/unique-king
  invariants, legal-move king safety, castling/en-passant/promotion/status
  proofs, exact rejection, and perft/game-tree conformance.
- **Eight-engine workflow integration** — `make lean-check` runs all eight
  projects via per-engine targets; CI caches and runs all eight.

## Post-rollout documentation and workflow hardening

- Moved `ldlt-ttt` to `lean/ttt/` so every engine uses the same
  `lean/<engine>/` layout.
- Turned `lean/README.md` into the neutral verification index and added
  [`TRUST.md`](TRUST.md) as the cross-engine trust-boundary matrix.
- Normalized all eight engine READMEs to the same sections: scope/model,
  proved guarantees, conformance coverage, trust boundaries/non-goals,
  commands (all with `make` targets), and source crate.
- Added `make lean-meta-check` (toolchain consistency, no-`sorry`/`admit`
  guard, `native_decide` report) and `make lean-conformance-lint` (fmt +
  clippy for all eight standalone Rust conformance packages), both wired into
  CI and `make check`.
- Added `make lean-report` and the optional
  `.github/workflows/lean-verification-report.yml` workflow to upload a
  verification summary + Lean source archive on manual dispatch or release.

## Recommended next steps

### 1. Formalize a reusable verification checklist

The eight existing projects establish the pattern; capture a short template
(possibly alongside the per-engine READMEs) covering:

- rule/state model with exact rejection order and observable fields
- reachability invariant relative to any ghost context
- transition-preservation and exact rejection/bounds theorems
- canonical conformance serialization and standalone Rust oracle
- explicit trust boundaries (`native_decide`, bounded abstractions, L2 limits)
- Makefile target, CI coverage, and crate README references

### 2. Further deepen `ldlt-ttt` if higher assurance is needed

Already completed: state hash and contract fingerprint parity. Remaining
optional work:

- generated/bounded match-level traces beyond the scripted transcripts
- a kernel-checked certificate for the minimax draw result if the
  `native_decide` trust boundary is not acceptable
- eventual L3 refinement bridge if source-level Rust equivalence is required

### 3. All engines are covered; focus future work on depth

No crate remains without a Lean project. Optional deeper work by engine:

1. **`ldlt-checkers`** — model search/evaluation if AI optimality matters; add
   more exhaustive perft depths/custom positions; refine MoveBuffer/search
   proof boundaries.
2. **`ldlt-chess`** — prove castling-rights bit-clearing transitions explicitly,
   add more FEN/special-rule transition theorems and deeper perft hashes;
   search/evaluation optimality remains out of scope.
3. **`ldlt-theseus`** — deeper temporal/termination proofs for policy/random
   loops and longer autopilot runs.
4. **`ldlt-bym`** — tighten reachable spawn-map assumptions, pathfinding/AI
   behavioral properties, and larger bounded exhaustive conformance.
5. **`ldlt-color-cube`** — optional group-theoretic laws (e.g. opposite-face
   commutation/sexy-move order) as kernel proofs; solver completeness remains
   out of scope.
6. **All engines** — optional L3 refinement bridge where source-level Rust
   equivalence is justified; otherwise maintain L1 + L2 conformance evidence.

### 4. Label verification depth explicitly

Use consistent levels in documentation and CI:

- **L1:** Lean rule model + invariants + transition proofs
- **L2:** L1 plus exhaustive/differential Rust conformance
- **L3:** L2 plus a machine-checked refinement/bridge to Rust or generated
  implementation

Most engines should target L1 + L2. Reserve L3 for a small core where the
bridge cost is justified, rather than attempting source-level equivalence for
every Rust crate.

### 5. Reuse infrastructure, not proofs

Standardize Lean project layout, toolchain pinning, CI cache/install steps, and
conformance script patterns across engines. Keep each engine's model and
invariants separate, but share tooling conventions and common reporting.
The `ldlt-ttt` project has been moved to `lean/ttt/` for symmetry with the
other seven `lean/<engine>/` directories. A shared conformance-runner utility
could still reduce repeated shell/JSON-line plumbing across the eight
projects.

## Workflow placement

- **Local/build:** `make lean-check` runs metadata checks plus all eight
  engine projects (included in `make check`); `make lean-conformance-lint`
  checks formatting/clippy for all standalone conformance crates;
  per-engine targets exist for every project.
- **CI:** `.github/workflows/ci.yml` on push to `main` and pull requests runs
  `make lean-conformance-lint` and `make lean-check`.
- **Release/deploy:** proof projects remain outside published crate packages
  and the release graph-index workflow. `.github/workflows/lean-verification-report.yml`
  provides an optional `workflow_dispatch`/release-published job that reruns
  verification and uploads `target/lean-report/` (summary + Lean source
  archive) as an artifact without coupling to crate publishing.
