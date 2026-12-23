# ldlt-games

A collection of deterministic `no_std` rule engines for classic games, card
games, and puzzles. Most are allocation-free; `ldlt-bym` requires `alloc`. Each
crate owns the rules and state transitions for one game — no I/O, no wall
clock, and no ambient randomness — so a given action transcript always produces
the same state and hash on every host. The engines are intended to be embedded
in firmware, browsers, and reinforcement learning harnesses, with presentation
and solvers kept in separate crates.

The original eight game engines have Lean 4 formal models and proof suites
under [`lean/`](lean/README.md): `ldlt-ttt`, `ldlt-mines`, `ldlt-umpire`,
`ldlt-theseus`, `ldlt-bym`, `ldlt-color-cube`, `ldlt-checkers`, and
`ldlt-chess`. They include rule/state invariants, game-theoretic or algebraic
properties where applicable, and Rust/Lean differential conformance checks.
The newer card and tabletop crates do not have Lean models yet.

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

### Card and tabletop primitives

| Crate | Purpose |
| --- | --- |
| `ldlt-rng` | Deterministic SplitMix64 generator and unbiased bounded sampling |
| `ldlt-cards` | Cards, suits/ranks, card bitsets, fixed-capacity decks, and seeded Fisher–Yates shuffle |
| `ldlt-dice` | Dice pools, fixed-capacity rolls, and scripted replay rolls |

### Card games

| Crate | Game |
| --- | --- |
| `ldlt-solitaire` | Klondike solitaire with Draw 1 / Draw 3, tableau runs, foundations, and unlimited recycling |
| `ldlt-blackjack` | Single-player Blackjack vs dealer with 1–8 deck shoes, S17/H17, double-down, and masked player views |
| `ldlt-euchre` | Four-seat partnership Euchre with bidding, bowers, tricks, scoring, and masked views |
| `ldlt-poker` | Heads-up fixed-limit Texas Hold'em with blinds, four streets, all-in runouts, and a 5-of-7 hand evaluator |
| `ldlt-hearts` | Four-player Hearts with rotating passing, hearts-broken rules, trick play, and shooting the moon |
| `ldlt-spades` | Four-player partnership Spades with bidding, nil, bags, trump play, and contract scoring |
| `ldlt-cribbage` | Two-player Cribbage with discard/crib, pegging, hand and crib scoring, and match play to 121 |

## Build and test

The workspace targets Rust stable. Library crates are `no_std`; the CLI is a
normal binary. The Lean projects additionally require a Lean 4 toolchain (managed by
`elan`; each project has a pinned `lean-toolchain`).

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

## Formal verification

The `lean/` tree contains self-contained Lean 4 verification projects for every
game engine and tabletop primitive crate, each pinned to
`leanprover/lean4:v4.37.1` via `lean-toolchain` and using Lean core without
Mathlib:

| Engine | Lean project | Focus | Rust/Lean conformance |
| --- | --- | --- | --- |
| `ldlt-ttt` | `lean/ttt/` | Round/Game invariants, exact rejections, FNV-1a and contract/state-hash parity, minimax draw theorem | Exhaustive 10,956 reachable single-round states (both openers), scripted match/API traces, hashes and contract fingerprint |
| `ldlt-mines` | `lean/mines/` | Bitboard construction, safe-first relocation, cascade, strikes, terminal/win invariants, action mask and observation consistency | 456 seeded boards, all 2,081 0/1/2-bomb mask boards, 274,692 one-step transitions, 13 scripted traces |
| `ldlt-umpire` | `lean/umpire/` | Authority state, intents, scoring, phases, seeded AI, event ordering, journal ring, wire parser, frozen contract | Bounded exhaustive walk (174 states, 3,306 transitions), 80 wire parse cases, 11 transcripts, AI/FNV/contract vectors |
| `ldlt-theseus` | `lean/theseus/` | Maze/wall/relay-memory invariants, explore/goal/timeout transitions, autopilot/policy/random determinism, observations | Exhaustive one-step families across mazes/modes/turns/entry-lock/timeouts, 150 random-policy vectors, SplitMix vectors, 22 scripted traces |
| `ldlt-bym` | `lean/bym/` | 15×19 grid/ASCII construction, pickups/timers, creature AIs, friendly/hostile rules, lives/win/lose invariants | Seeded RNG vectors, 23 full-state scripted traces, reset/seed checks, 4,389 bounded exhaustive depth-3 transitions |
| `ldlt-color-cube` | `lean/color-cube/` | Cubie/facelet validity, colour conservation, move inverse/order laws, coordinates, notation, SplitMix/slice/scramble laws | 18 moves on 8 states, exhaustive move sequences lengths 1–3 (6,174 lines), coordinate/notation/scramble/observation fixtures |
| `ldlt-checkers` | `lean/checkers/` | Board/piece invariants, geometry, mandatory captures, multi-jump continuation, crowning, counters/status/hash, legal move soundness/completeness | 10,240 ordered transitions, 8 traces, fixtures; perft initial depths 1–5: 7, 49, 302, 1,469, 7,361 |
| `ldlt-chess` | `lean/chess/` | Board/piece bounds, unique kings, `StateInv`, legal move king safety, castling/en-passant/promotion/status, exact rejects | 19 FEN/default listings, 28 perft lines across 10 fixtures (initial depth 4 = 197,281; Kiwipete depth 3 = 97,862), 7 games, 11 apply cases, 3 exhaustive tree digests |
| `ldlt-rng` | `lean/rng/` | SplitMix64 state/skip/determinism, bounded-sampling range and rejection invariants, golden vectors | 259-line report: raw streams, skip/state roll-backs, bounded specs, threshold/rejection corpus and sweep |
| `ldlt-cards` | `lean/cards/` | Card/rank/suit encoding, set algebra and counts, deck validation/draw/remove, Fisher–Yates permutation and golden shuffles | 126-line report: cards, card sets, deck listings, validation errors, draw/remove, 13 shuffle runs |
| `ldlt-dice` | `lean/dice/` | Face/count bounds, roll sums, scripted validation/no-advance/reset, golden rolls | 135-line report: constructors, validation, seeds, pool boundaries, scripted replay and reset |
| `ldlt-solitaire` | `lean/solitaire/` | Tableau/foundation invariants, 52-card conservation, reject immutability, recycling, win lockout, golden deals/hashes | 211-line report: golden/corpus deals, legal actions, transcripts, rejects, recycle passes, 76-action win |
| `ldlt-blackjack` | `lean/blackjack/` | Hand/ace value bounds, shoe conservation, settlement, rejection immutability, masked view, hash laws, golden states | 427-line report: RNG/shoe vectors, deals/hashes, S17/H17, double/natural/bust, reshuffles, 128-seed mask leak corpus, 1,000-seed digests |
| `ldlt-euchre` | `lean/euchre/` | Bowers/effective suit and strength order, trick winner, follow-suit legality, scoring, legal ordering, reject immutability, hashes | 648-line report: golden seeds/permutations, exhaustive 24×4×4 rule vectors, bidding/discard paths, scripted hands, all-seat masked views |
| `ldlt-poker` | `lean/poker/` | Evaluator order and best-five maximality, legal-action/cap laws, chip/street accounting, reject immutability, masked redaction, FNV laws | 260-line report: evaluator vectors, golden deals/hashes, betting/caps/all-in/refunds/split pot, rejects, masked views, 120-step session |
| `ldlt-hearts` | `lean/hearts/` | Card conservation, follow-suit/hearts-broken/trick rules, scoring/moon and winner, reject immutability, masked-view privacy, hashes | 123-line report: golden deals/hashes, all pass directions and 286-move pass order, trick/play rules, moon/match end, scripted hand, masked views |
| `ldlt-spades` | `lean/spades/` | Trick/bidding/contract laws, legal-move soundness/completeness, conservation, scoring/bags/nil, match end, reject immutability, masked views | 104-line report: golden deals/hashes, bidding/nil/ties, lead/follow/tricks, scoring/bags, match end, scripted hands for seeds 0/1/7/42, masked views |
| `ldlt-cribbage` | `lean/cribbage/` | Scoring formulas/vectors, deal conservation, shuffle permutation spec, pegging count bounds, discard/crib sizes, view privacy, rejection immutability, hashes | 148-line report: golden deals/hashes, 20 scoring vectors, pegging/go/reset, show order/29-hand, match end, scripted hands, masked views |

Core rule and invariant proofs are kernel-checked. Documented finite
`native_decide` boundaries remain for `ldlt-ttt`, `ldlt-blackjack`,
`ldlt-euchre`, `ldlt-hearts`, and `ldlt-spades`; the other projects use no
`native_decide` or added axioms. Differential conformance is L2 evidence, not a
machine-checked Rust refinement proof. Per-project boundaries are recorded in
[`lean/TRUST.md`](lean/TRUST.md).

Run all proof builds, metadata guards, conformance checks, and standalone
conformance lints from the repository root:

```sh
make lean-check          # metadata guards + every Lean project
make lean-check-ttt
make lean-check-mines
make lean-check-umpire
make lean-check-theseus
make lean-check-bym
make lean-check-color-cube
make lean-check-checkers
make lean-check-chess
make lean-meta-check            # toolchains, no sorry/admit, native_decide report
make lean-conformance-lint      # fmt + clippy for standalone conformance crates
make lean-report                # optional report + Lean source archive in target/
```

Each engine target builds the Lean library/conformance executable, builds the
standalone Rust conformance oracle, and byte-diffs their outputs. CI runs
`make lean-check` and `make lean-conformance-lint` on pushes and pull requests.
The Lean projects are repository verification tooling and are not included in
the published crates; an optional `lean-verification-report.yml` workflow can
upload a summary/source archive on manual dispatch or release.

See [`lean/README.md`](lean/README.md) for the verification index,
[`lean/ttt/README.md`](lean/ttt/README.md) for the TTT details,
[`lean/TRUST.md`](lean/TRUST.md) for trust boundaries, and
[`lean/LESSONS.md`](lean/LESSONS.md) for the retrospective and remaining
roadmap.

## Package verification

The library crates are publishable; `ldlt-ttt-cli` sets `publish = false`.
Verify a crate's published file set with:

```sh
for c in ldlt-chess ldlt-checkers ldlt-mines ldlt-color-cube \
         ldlt-bym ldlt-theseus ldlt-umpire ldlt-ttt \
         ldlt-rng ldlt-cards ldlt-dice \
         ldlt-solitaire ldlt-blackjack ldlt-euchre ldlt-poker \
         ldlt-hearts ldlt-spades ldlt-cribbage; do
  cargo package -p "$c" --list
done
```

The `Makefile` wraps the same commands CI runs:

```sh
make check          # test + lint + lean-check + lean-conformance-lint
make test
make lint
make wasm
make package-check
make lean-check
make lean-check-ttt
make lean-check-mines
make lean-check-umpire
make lean-check-theseus
make lean-check-bym
make lean-check-color-cube
make lean-check-checkers
make lean-check-chess
make lean-meta-check
make lean-conformance-lint
```

## Licenses

Licenses vary per crate. Each crate keeps its own license files, and its
`Cargo.toml` `license` field is authoritative: `ldlt-chess`, `ldlt-checkers`,
`ldlt-bym`, `ldlt-umpire`, `ldlt-ttt`, and `ldlt-ttt-cli` are MIT, while
`ldlt-mines`, `ldlt-color-cube`, and `ldlt-theseus` are MIT OR Apache-2.0.
