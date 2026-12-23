# Lean 4 model and proofs for `ldlt-poker`

This directory formalizes the deterministic, allocation-free heads-up
fixed-limit Texas Hold'em engine from `crates/ldlt-poker/src/` and provides
an independent Rust/Lean differential conformance bridge.

See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) ·
[lessons and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltPoker/Fnv.lean` | FNV-1a 64-bit model over `Nat` modulo `2^64`, append/composition laws, boundedness, and golden vectors |
| `LdltPoker/Cards.lean` | `Card = Fin 52`, rank/suit/card rendering and parsing, SplitMix64 step and bounded draw model, deterministic Fisher–Yates shuffle, golden shuffle/deal, `handSeedFor` |
| `LdltPoker/Evaluate.lean` | `HandCategory`, `HandValue`, category/kicker ordering, 5-card evaluator (`evaluateFive`), straight/wheel logic, all `k`-sublist enumeration, deterministic `bestFive`, 6/7-card selection and range rejects |
| `LdltPoker/Game.lean` | `Config` validation, seats/streets/phases/actions/rejections/events, blinds, deal order with burns, betting legality, check/call/bet/raise/fold transitions, all-in runouts and excess refunds, showdown/split/odd-chip accounting, next-hand rotation, masked views |
| `LdltPoker/Hash.lean` | Exact little-endian FNV-1a state-hash byte encoding matching `docs/POKER.md`, including hidden hole cards, remaining deck, RNG state, betting flags, and hand result/showdown data |
| `LdltPoker/GameProofs.lean` | Kernel-checked invariants, rejection immutability, cap/order lemmas, chip/street accounting through hand setup, blinds, folds, runouts, and showdowns, and masked-view redaction lemmas |
| `Main.lean` | Deterministic Lean conformance oracle emitting the report |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`) driving the real `ldlt-poker` crate and emitting the same report |
| `check_conformance.sh` | Builds both sides and byte-diffs the reports |

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core only (no
Mathlib, no `sorry`/`admit`, no added axioms, no `native_decide`; finite
concrete evaluator vectors use kernel `decide`).

- **FNV-1a 64**: `fnvBytes_append` composition, determinism, boundedness below
  `2^64`, and short golden vectors (`fnv1a64_empty`, `fnv1a64_a`,
  `fnv1a64_foobar`). `stateHash_bytes_lt` bounds every game state hash.
- **Hand-value order and ties**: `HandValue.lt`/`le`/`compare` are tied to the
  base-13 code; proved irreflexivity, transitivity, trichotomy by code,
  `compare_eq_iff`, `compare_lt_iff`, `compare_gt_iff`, asymmetry, and
  category dominance (`code_lt_of_category_lt`). Concrete evaluator vectors
  prove all nine categories in ascending order, wheel/steel-wheel values, and
  kicker/tie comparisons via kernel `decide`.
- **Best-five selection correctness**: `sublistsLen` enumerates every
  `k`-card sublist; `mem_sublistsLen_of_sublistOfLen` and
  `sublistOfLen_of_mem_sublistsLen` prove exact membership correspondence.
  `bestAmong_mem`, `bestAmong_value`, and `bestAmong_max` prove the selected
  five cards come from the input, carry the claimed value, and have maximal
  value among all five-card subsets (first subset wins ties). `bestFive_spec`
  and `bestFive_sound` expose subset, length, value, and maximality;
  `bestFive_none_of_length`/`bestFive_some_of_length` cover range rejects.
- **Rejection immutability**: `apply_reject_unchanged`,
  `applyAs_reject_unchanged`, `startNextHand_reject_unchanged`, and
  `apply_reject_hash_unchanged` prove rejected actions return the exact input
  state and hash.
- **Legal-action and cap invariants**: `legalActions_length_le_three` bounds
  the action list to 3; `raise_mem_legal_implies_cap_room` and
  `bet_mem_legal_implies_cap_room` prove any offered raise/bet has cap room;
  `no_raise_when_cap_reached` excludes raise/bet at the cap; `startStreet_fields`
  proves postflop street reset and non-button first-to-act ordering.
- **Chip and street accounting**: `putChips_total`, `refundChips_total`,
  `putChips_street_le`, `refundChips_street_le`, `splitAwards_sum`,
  `awardStacks_total`, `awardStacks_finish_total`, `setFold_total`,
  `foldRefund_total`, `settleFold_total`, `settleShowdownWith_total`,
  `settleShowdown_total`, `advanceBoard_total`, `startStreet_total`,
  `runOutAndShowdown_total`, `finishBettingRound_total`,
  `postBlindsChips_total`, `postBlindsAllIn_total`, `postBlinds_total`,
  `beginHandBase_total`, and `beginHand_total` prove chip totals are conserved
  through blind posting, raises/calls/bets, fold excess refunds, all-in
  runouts, showdown awards/splits, street advancement, and new-hand setup.
- **Masked-view redaction**: `maskedView_opponent_cards_hidden`,
  `maskedView_other_seat_cards_hidden`, and `maskedView_viewer_cards` prove
  the opponent's hole-card slots are always `Hidden` and only the viewer's own
  two hole cards are visible. `MaskedResult` structurally carries only the
  viewer's own hand value; opponent hole cards, opponent hand value, seed, RNG
  state, burn cards, and remaining deck order are not fields of `MaskedView`.

## Conformance coverage

`./check_conformance.sh` compares independently implemented Lean and Rust
reports byte-for-byte. The current report has **260 lines / 44,146 bytes**:

- **Configuration**: defaults, builder custom config, and all eight validation
  error variants plus valid config.
- **Evaluator**: all nine categories, wheel and steel wheel, no-wrap-around
  `Q-K-A-2-3`, kicker comparisons, exact tie comparison, six/seven/five-card
  best-five selections (including deterministic tie/order selection), and
  out-of-range card counts.
- **Shuffle and hashes**: golden top-12 draws and RNG states for seeds 0 and
  42, golden initial deals/hole cards, full seed-0 call/check/check-down
  transcript with state hashes at every step, derived `hand_seed_for` vectors,
  and `from_permutation` replay equality for seed 42.
- **Betting and order**: blinds/committed/legal-action listings at every step,
  postflop order, call/check/bet/raise/fold, raise cap 4 preflop and flop with
  capped rejects, equal-blinds preflop option, `max_raises = 1`, preflop fold
  refund and button rotation via explicit and derived seeds, postflop
  bet-fold refund, all-in full raises with runout/showdown and match-over
  rejects, short all-in call excess refund across two hands, and a tied split
  pot.
- **Rejections/no-mutation**: wrong-player, illegal actions at preflop/flop/
  facing-bet/completed-hand, next-hand in progress, match-over rejects,
  setup/config validation errors, and hash-unchanged checks.
- **Masked views**: both seats at preflop, flop, and completed showdown; live
  board slots vs `-`, own hole cards visible, opponent slots `hidden`, stacks/
  commitments/pot/betting/legal actions, and redacted results including only
  the viewer's hand value.
- **Scripted session**: deterministic 120-step policy session driving raises,
  bets, calls, all-in runout, showdown, hand completion, and match over.

## Trust boundaries and non-goals

- **Differential conformance is L2 evidence, not an L3 refinement theorem.**
  No extraction/generated bridge from Rust source to Lean is provided.
- **Finite shuffle fuel.** Bounded SplitMix64 draws use a total loop with fuel
  1024; ordinary draws accept immediately and the concrete corpus matches Rust
  exactly, but arbitrary pathological rejection streams beyond the fuel are
  outside the model's equality argument.
- **Typed model boundary.** Cards are `Fin 52`; malformed raw card indices are
  unrepresentable. U64 arithmetic is modeled as `Nat` modulo `2^64` under
  explicit wrapping definitions.
- **Accounting proof scope.** Total/street conservation is proved for the
  transition components listed above (blind setup, fold, showdown, runout,
  street transitions, and `beginHand`), not as one monolithic theorem over
  `applyCore` for every action branch. Legal-list structural lemmas and cap
  room are proved; full `apply_as` wrong-player completeness and every
  `applyActionCore` branch invariant are covered by differential conformance
  rather than individual top-level theorems.
- **Odd-chip rule.** The rule exists in the model and crate (private helper),
  but with equal starting stacks and matched heads-up contributions every
  showdown pot is even; the odd-chip path is unreachable through the public
  API and therefore not directly driven by conformance. Split pots are covered
  by a tied straight showdown.
- **Deterministic shuffle/hash primitives.** FNV-1a 64 and SplitMix64 are not
  cryptographic; no security claim is made. Golden full-state hashes are
  checked by differential conformance and observed vectors, not by a
  kernel-reduced `decide` proof over the full shuffle/hash pipeline.
- **Omitted surfaces.** No search/AI, UI, serialization, side pots, multi-way
  play, bankroll/tournament logic, or malformed raw states.

## Commands

From this directory (with `~/.elan/bin` on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build poker_conformance
./check_conformance.sh
```

Standalone Rust oracle lint/format:

```sh
cargo fmt --manifest-path rust_conformance/Cargo.toml --check
CARGO_BUILD_JOBS=1 cargo clippy --manifest-path rust_conformance/Cargo.toml --all-targets -- -D warnings
```

The Lean `lakefile.toml` pins Lean execution to `-j 1 -s 8192` via
`moreLeanArgs` for predictable kernel memory use. Requirements: Lean 4 via
`elan` pinned to `leanprover/lean4:v4.37.1`, and Rust stable for
`rust_conformance`. Generated `.lake/`, `rust_conformance/target/`, and
`rust_conformance/Cargo.lock` artifacts are ignored.

## Source crate

- `crates/ldlt-poker` (`src/lib.rs`, `src/{config,evaluate,game,hash,rules,state,view}.rs`)
- Crate docs: `crates/ldlt-poker/README.md`, `crates/ldlt-poker/docs/POKER.md`
