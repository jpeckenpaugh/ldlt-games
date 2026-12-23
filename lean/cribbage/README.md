# Lean 4 model and proofs for `ldlt-cribbage`

This directory formalizes the deterministic two-player Cribbage engine from
`crates/ldlt-cribbage` in Lean 4 and includes an independent Rust/Lean
differential conformance bridge.

Return to the [verification index](../README.md), [trust boundaries](../TRUST.md),
or the [retrospective and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltCribbage/Basic.lean` | Card/seat/phase/action/error/config types, hand-score and pegging-result records, shared helpers |
| `LdltCribbage/Scoring.lean` | Five-card hand and crib scoring (`fifteens`, pairs, runs with duplicate-rank multipliers, flush 4/5 and crib-only 5, nobs), golden score vectors |
| `LdltCribbage/Game.lean` | SplitMix64 + descending Fisher–Yates deal, explicit permutation validation/deal, discard/crib/starter/heels, pegging count/go/pairs/runs/reset, show order, match-to-121 immediate stop, legal move ordering, state transitions, rejection wrapper |
| `LdltCribbage/Hash.lean` | Exact FNV-1a 64 state hash over the tagged little-endian canonical byte stream, kernel-checked seed 0/42 deal and hash vectors |
| `LdltCribbage/View.lean` | Viewer-specific `MaskedView` and phased redaction privacy proofs |
| `LdltCribbage/Proofs.lean` | Insertion/removal/sort/split list lemmas, live-card conservation for valid 52-card permutations, card counting helpers |
| `LdltCribbage/Shuffle.lean` | Count-based swap permutation proof, generic `shuffleLoop` length/permutation specification, `nextBounded` bounds |
| `LdltCribbage/Invariants.lean` | Rejection immutability, deal hand sizes, go must-play rejection, play-card count bounds, reset/show field lemmas, discard hand/crib sizes |
| `Main.lean` | Executable deterministic report oracle |
| `rust_conformance/` | Standalone package (`[workspace]`, package `cribbage_conformance`) driving the actual Rust crate and emitting the byte-identical report |
| `check_conformance.sh` | Builds both sides and diffs their reports byte-for-byte |

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core only (no
Mathlib, no `sorry`/`admit`, no custom axioms, no `native_decide`).

- **Scoring**
  - `scoreFive_total_eq`: every five-card score's `total` is the saturated sum
    of its five components.
  - Kernel-checked golden vectors: 29 hand (`16/12/0/0/1 = 29`), the same five
    cards as a crib (`28`, no nobs), 28 hand with jack starter, 24 hand, 20
    double-double run, and the go-scenario hand/crib scores.
- **Cards and deal**
  - Insertion-sorted membership/length/permutation/nodup lemmas, removal length
    /nodup/permutation lemmas, and `sortCards`/`splitPairs` specifications.
  - `dealFromPermutation_conserved`: for any duplicate-free 52-card
    permutation, the live cards (both hands, crib, pegged cards, raw starter)
    are duplicate-free and number 13.
  - `dealFromPermutation_sizes`: from such a permutation both hands have 6
    cards, the crib and kept hands are empty, phase is `discard`, and the
    non-dealer is active.
- **Shuffle**
  - `swapPositions_perm` proves each Fisher–Yates swap is a list permutation
    (via count preservation under `List.set`).
  - `nextBounded_lt` proves the bounded-sampling result stays below the bound.
  - `shuffleLoop_spec`: for any `i < 52` and any 52-card deck, one shuffle
    loop preserves length and permutation; `standardDeck` length is 52.
- **Masked views**
  - `MaskedView.opponentHand_none_discard` / `_pegging` and
    `crib_none_discard` / `_pegging` / `crib_none_show_before_crib_stage`
    prove hidden opponent cards and crib identities are `none` before reveal.
  - `starter_none_discard` proves the starter is absent during discard.
  - `opponentHand_revealed_show` / `_complete`, `crib_revealed_at_crib_stage`
    / `_complete` prove reveal timing.
  - `MaskedView` has no seed/RNG/deck field; viewer hand selection and legal
    move projection are proved.
- **State transitions and invariants**
  - `applyWithState_error_unchanged`: every rejected action leaves the state
    component exactly unchanged; `apply_match_over_rejected` and hand-complete
    rejection lemmas expose the rejection order.
  - `go_mustPlay_rejected`: saying "go" while holding a fitting card is
    rejected with `MustPlay`.
  - `playCard_running_eq_or_zero` / `playCard_running_le`: an accepted play
    either advances the running count by the card value or resets it to 0, and
    preserves the `≤ 31` bound from a bounded state.
  - `beginShow_*` and `resetCount_*` prove count 0, cleared go flags, and no
    last player after count reset/show start.
  - `discard_success_sizes`: an accepted discard shrinks the actor's hand by 2,
    copies it to the kept hand, and grows the crib by 2 (under distinct-card,
    nodup, and crib-disjointness hypotheses).
- **Hashes**
  - Exact FNV-1a byte stream model with golden seed 0 deal prefix/initial hash
    `0x7ed0db1886fb0d01`, seed 42 deal prefix/initial hash
    `0x77063ed22d065886`, and structural hash congruence.

## Conformance coverage

`./check_conformance.sh` compares the Lean oracle and the Rust crate
byte-for-byte over 148 lines (~47.8 KB):

- **Golden deals/hashes**: seeds `0, 1, 2, 7, 42, 99` (permutation prefix,
  hands, hidden starter index, phase, dealer, active seat, hash), first-dealer
  swap, and zero winning-score normalization.
- **Scoring vectors**: 20 named hands scored both as hand and crib, covering
  29/28/24/20, double runs, run of five, ace-low no-wrap, runs of three, pair
  royal, four of a kind, flush variants, nobs/no-nobs, zero hands, and the go
  scenario components.
- **Pegging scenarios**: fifteens/31/pairs/runs/reset, pair royal/four of a
  kind/consecutive runs, and the go scenario with `Go` ordering and last-card
  retroactive scoring; every action checks points, phase, count, and state hash.
- **Go scenario rejects + show**: wrong turn, card not in hand, action not
  allowed, negative go (`MustPlay`), over-31, 15/31/pairs/runs reset, non-dealer
  hand → dealer hand → crib show order, full `HandResult`, post-hand rejects.
- **29 show hand**: deterministic first-legal pegging then all three show
  stages, confirming 29 points.
- **Match end**: heels normal/end, immediate pegging win, show-stage win with
  truncated `stages_counted`, match-over rejects for `apply`, `start_next_hand`,
  `deal_with_permutation`, and `start_next_hand_with_permutation`.
- **Default match**: seed 7 first-legal policy ends on hand 13 with scores
  `129:114`, winner seat 0, hash `0x296677bfe52fee79`.
- **Scripted hands**: first-legal full hands for seeds `0, 11, 123, 1234`,
  including pegging history and `HandResult`.
- **Discard-phase rejects/API**: wrong turn, action not allowed, same-card
  discard, card not in hand, in-progress next-hand rejects, duplicate/short
  permutation errors.
- **Masked redaction phases**: both viewers at initial discard, after one and
  two discards, pegging after 1 play and at count 26, show non-dealer hand,
  dealer hand, crib stage (crib revealed), and hand complete; hidden opponent
  hands/cribs print as `hidden` only.

## Trust boundaries and non-goals

- **Differential conformance is L2 evidence, not an L3 refinement theorem.**
  The Lean model and Rust crate agree on the report corpus; Rust source is not
  mechanically proved equivalent to Lean.
- **Shuffle global endpoint scope.** The generic `shuffleLoop_spec` and swap
  bound lemmas are kernel-checked, and concrete seed 0/42 deals and initial
  hashes are kernel-checked by `decide`. The general theorem that
  `shuffledPermutation seed` has length 52/no duplicates for *symbolic* `seed`
  is omitted because kernel reduction of the concrete loop under a symbolic
  UInt64 state expands exponentially; conformance covers multiple seeds and the
  generic loop step specification covers the algorithm's structure. Likewise
  `Game.new` conservation is not separately closed globally; card conservation
  is proved for any valid explicit 52-card permutation deal, and default/scripted
  matches are checked by conformance.
- **Bounded sampling fuel.** `nextBoundedFuel` uses a fuel of 64 draws per
  sample (Rust loops without a bound). For every bound here acceptance occurs
  on the first draw in practice; fuel exhaustion falls back to 0 and is
  documented, not proved unreachable for arbitrary seeds.
- **Transition-level invariants, not a packaged reachability induction.**
  Rejection immutability, initial hand sizes, play-card count bound, go
  must-play, reset helpers, and discard sizes are proved as individual
  transition lemmas. A single global `GameInv`/`Reachable` induction covering
  every action (including end-to-end go-last-card reset through `apply`) is not
  supplied; pegging/go behavior across full traces is covered by conformance.
- **Typed model boundary.** Explicit-`permutation` APIs take `List Card` and
  validate length 52 and duplicates; Rust takes fixed `[Card; 52]` arrays, so a
  wrong-length Rust array cannot occur at the type level. Malformed/unreachable
  states (e.g. show stages with non-four-card kept hands) are outside the proof
  hypotheses; public score functions assume five-card lists.
- **Out of scope:** search/AI policy, muggins/skunks/multi-game match play,
  three/four-player variants, cryptographic collision resistance, and
  exhaustive enumeration of all match states.

See [`../TRUST.md`](../TRUST.md) for the cross-engine registry.

## Commands

From the repository root:

```sh
make lean-check-cribbage   # when wired into the root Makefile by the manager
```

Or directly in this directory:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build cribbage_conformance
./check_conformance.sh
```

Requirements:

- Lean 4 via `elan`; `lean-toolchain` pins `leanprover/lean4:v4.37.1`.
- Rust stable (for `rust_conformance`).

Generated `.lake/` and `target/` directories are ignored.

## Source crate

- `crates/ldlt-cribbage/src/{lib,rules,scoring,state,game,view,hash}.rs`
- Crate docs: `crates/ldlt-cribbage/README.md`,
  `crates/ldlt-cribbage/docs/CRIBBAGE.md`
- Shared primitives: `crates/ldlt-cards` (cards/deck/shuffle),
  `crates/ldlt-rng` (SplitMix64)
