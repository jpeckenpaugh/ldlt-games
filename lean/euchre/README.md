# Lean 4 model, proofs, and conformance for `ldlt-euchre`

This directory formalizes the deterministic Euchre rule core and match state
machine from `crates/ldlt-euchre` in Lean 4 (Lean core only, no Mathlib) and
provides an independent Rust/Lean differential conformance oracle.

## Scope and model

| File | Contents |
| --- | --- |
| `LdltEuchre/Types.lean` | Typed 52-card `Card`/`Rank`/`Suit` encoding, 24-card Euchre deck and `Permutation = Fin 24 → Card`, `Seat`, `Team`, `Phase`, `Action`, `IllegalMove`/`Reject`, `DealError`, `BidAction`, `BidRecord`, `TrickPlay`, `TrickRecord`, `ScoredHand`, `HandResult`, `Config`, `Event`, and redacted `MaskedView` |
| `LdltEuchre/Rules.lean` | `sameColor`, right/left bower tests, `effectiveSuit`, `trumpStrength`, `nonTrumpStrength`, lexicographic `TrickKey`, and `trickStrength` |
| `LdltEuchre/Rng.lean` | `SplitMix64::new`/`nextU64`, rejection-sampled `nextBounded`, descending Fisher–Yates on the 24-card deck, and `shuffledPermutation` |
| `LdltEuchre/Game.lean` | Fixed-capacity hand/insert/remove helpers, permutation validation and dealing, `Game` state, legal-move generation in crate order, bidding/order-up/call-trump/stick-the-dealer/pass-out, dealer discard and buried pile, follow-suit and trick resolution, scoring (normal/march/euchred), match end, `apply`/`apply_as`, and `maskedView` |
| `LdltEuchre/Hash.lean` | Exact FNV-1a 64 state-hash byte layout from `crates/ldlt-euchre/src/hash.rs` (little-endian integers, domain tag, len-prefixed live lists) |
| `LdltEuchre/RuleProofs.lean` | Bower exclusivity, effective-suit characterizations, strength bounds, and strict trick-key ordering laws |
| `LdltEuchre/GameProofs.lean` | Trick-winner membership/maximality, follow-suit soundness/completeness, scoring formulas, rejection immutability, event fields, legal-move ordering, and deal/discard/order-up/play card-count lemmas |
| `LdltEuchre/HashProofs.lean` | Hash determinism, rejection no-mutation hashes, and golden explicit/seeded hashes plus golden seed-42 permutation |
| `LdltEuchre/Invariants.lean` | Aggregator importing the proof modules |
| `Main.lean` | Deterministic Lean conformance report executable `euchre_conformance` |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`, `publish = false`, edition 2021) driving the actual `ldlt-euchre` crate to emit the same byte-for-byte report |
| `check_conformance.sh` | Builds both sides and diffs the reports |

## Proved guarantees

All structural proofs are ordinary kernel-checked Lean 4 proofs using Lean core
only; there is no `sorry`/`admit`. The only `native_decide` uses are the three
documented finite golden checks in `LdltEuchre/HashProofs.lean`
(`golden_explicit_canonical_hash`, `golden_seeded_42_hash`,
`golden_permutation_seed_42`).

- **Bower and effective-suit laws** (`RuleProofs.lean`)
  - `isRightBower_eq_true_iff`, `isLeftBower_eq_true_iff`; right and left bowers
    are disjoint (`bowers_disjoint`, `rightBower_not_left`,
    `leftBower_not_right`), and left-bower suit differs from trump.
  - `leftBower_effectiveSuit`: a left bower counts as trump;
    `notLeftBower_effectiveSuit`: every other card keeps its printed suit;
    `effectiveSuit_eq_trump_iff`: a card is effective trump iff its suit is
    trump or it is the left bower.
  - Right-bower effective suit is trump; every effective suit is either the
    printed suit or trump.
- **Trump strength, ordering, and transitivity**
  - `trumpStrength_some_bounds`: every trump strength is in `1..=7`;
    `trumpStrength_right_bower = some 7`,
    `trumpStrength_left_bower = some 6`; `nonTrumpStrength_some_bounds` gives
    `1..=6`; trick-key category is `≤ 2` and power `≤ 7`.
  - `trickStrength_category_eq_two_iff` / `_one_iff` / `_zero_iff` characterize
    trump, led non-trump, and off-suit categories.
  - `TrickKey.beats_eq_true_iff`, `beats_irrefl`, `beats_asymm`,
    `beats_trans`, `beats_total` prove a strict total order; dominance lemmas
    `trumpKey_beats_nonTrumpKey`, `ledKey_beats_offSuitKey`,
    `right_bower_beats_left_bower`, and `left_bower_beats_trump_ace` establish
    that any trump beats any non-trump, a led-suit card beats an off-suit
    discard, and the bower hierarchy.
- **Trick-winner determination**
  - `bestFold_mem` / `resolveTrickPlays_mem`: the resolved winner is one of the
    played cards.
  - `bestFold_dominates` / `resolveTrickPlays_dominates`: no played card has a
    strictly stronger trick key than the winner, so the winner is a maximal
    play (ties keep the earlier play, matching Rust's strict `>` update).
- **Follow-suit legality, soundness, and completeness**
  - `mem_legalPlayCards_iff`: a card is in the legal play list iff it is in hand
    and either the trick is empty, there is no follower of the led effective
    suit, or the card matches the led suit.
  - `legalPlayCards_subset`, `legalPlayCards_follow_suit`,
    `legalPlayCards_complete_follower`, and
    `legalPlayCards_complete_void` prove soundness and completeness for both
    follower and void hands (including left-bower effective-suit cases).
  - `checkFollowSuit_ok_iff` and `playCard_accepts_iff` connect the executable
    follow-suit check to the `PlayCard` acceptance condition.
- **Scoring formulas**
  - `scoreHand_maker_ge3`: with at least three maker tricks, makers win;
    `points = 2` iff makers took all five (march), otherwise `1`; `euchred =
    false`, `march` matches five tricks.
  - `scoreHand_maker_lt3`: with fewer than three maker tricks, defenders win
    `2`, `euchred = true`, `march = false`.
  - `scoreHand_updates_only_winner`: only the winning team's score changes,
    by the saturating `u16` addition of points; all other state fields (config,
    hand number, hands, tricks, hand result) are unchanged by scoring.
  - `isMatchOver_iff` characterizes match completion by reaching the winning
    score; `ScoreFields` lemmas expose the exact score tuple.
- **Rejections and event fields**
  - `applyOrKeep_of_error` and `applyAsOrKeep_of_error`: an errored action
    keeps the original state; `apply_matchOver_error`,
    `apply_handComplete_error`, `applyAs_notYourTurn_error` give exact
    rejection behavior.
  - `applyForCurrent_event_fields` and `apply_ok_invariants`: every accepted
    action's `Event` carries the accepting actor/action, the actual phase
    before/after, and `matchOver` equal to the resulting state's match status.
- **Legal-move ordering**
  - `legalMovesFor_orderUp_eq`, `legalMovesFor_callTrump_eq`,
    `legalMovesFor_dealerDiscard_eq`, and `legalMovesFor_playing_eq` prove the
    exact ordered lists for each phase; `legalMovesFor_matchOver_eq_nil`,
    `legalMovesFor_not_active_eq_nil`, and
    `legalMovesFor_handComplete_eq_nil` prove when the list is empty.
- **Card-count conservation**
  - `sortCards_length`, `dealtHand_length`, `dealFromPermutation_hand_length`,
    `dealFromPermutation_buried_length`, and
    `dealFromPermutation_total_cards`: a deal gives five sorted cards per seat,
    three buried cards, one upcard, and 24 total cards.
  - `insertSortedList_mem`, `insertSortedList_length`,
    `insertSortedList_nodup`, `removeFirstCard_length_of_mem`,
    `orderUp_dealer_hand_length`, `discard_hand_length`,
    `discard_buried_length`, `pushCurrentTrick_length_if`, and
    `playCard_preserves_hand_total_with_trick` prove the local card-moving
    conservation laws for order-up, discard/burial, and trick play.
- **Golden hashes and determinism**
  - `fnvBytes_nil`, `stateHash_deterministic`,
    `applyOrKeep_hash_error`, `applyAsOrKeep_hash_error`, and
    `apply_error_state_unchanged_hash` show deterministic hashing and hash
    neutrality on rejections.
  - Golden values match the Rust crate tests:
    explicit canonical deal `0xa283439af9942951`; seeded `Config::new(42)` game
    `0x210d3ecf74643c81`; seed-42 permutation indices
    `[48, 22, 38, 7, 21, 46, 37, 51, 25, 20, 11, 33, 49, 36, 35, 12, 47, 8, 10, 24, 23, 50, 9, 34]`.

## Conformance coverage

`./check_conformance.sh` compares the Lean executable and the standalone Rust
oracle byte-for-byte. The report is **648 lines / 154,539 bytes**, covering:

- **Golden vectors**: explicit canonical-deal hash and seeded seed-42 hash,
  seed-42 explicit/permutation agreement, full canonical 24-card deck indices,
  and seven seeded permutations (`0, 1, 7, 42, 99, 1234, 3735928559`).
- **Seeded games**: full state keys/hashes for seven default seeded games.
- **Exhaustive rule vectors**: all 24 Euchre cards × four trump suits × four
  led suits, with effective suit (with and without trump), right/left bower
  flags, trump strength, non-trump strength, and trick-strength key
  (384 lines).
- **Deal validation and normalization**: duplicate-card and invalid-card
  rejection on new/existing deals, rejection immutability hashes, winning
  score zero normalization, valid `deal_with_permutation`,
  `start_next_hand_with_permutation`, and same-dealer re-deal.
- **Bidding paths**: order-up path (wrong actor/action rejects, order-up,
  dealer discard ordering and rejects, card-not-in-hand, wrong action in
  dealer-discard), order-up by a non-first actor, call-trump path
  (round-1 passes, legal call list excluding upcard suit, wrong action in
  round two, forced-dealer pass rejection, upcard-suit call rejection, accepted
  call), and passed-out path with stick-the-dealer disabled, hand-complete
  rejects, and next-hand seed deal.
- **Bower/follow-suit vector**: left bower effective as trump, sole legal
  follower, exact `must_follow_suit` and `card_not_in_hand` rejections, full
  trick resolution with `trick_winner`, history, and next leader.
- **Scripted full hands**: complete 20-play march, normal, and euchred hands
  with every event, legal listing, state key, hash, final scoring result, and
  match status.
- **Scoring and match end**: march scores 2, normal scores 1, euchred scores 2;
  winning-score-2/1/2 matches end, score/hash states, followed by `apply_as`,
  `start_next_hand`, `start_next_hand_with_permutation`, and
  `deal_with_permutation` match-over rejections with unchanged hashes.
- **Masked views**: all four viewers at initial, order-up, discard,
  mid-trick, after-trick, hand-complete, passed-out, and match-over states,
  with full redacted fields and an independently computed redaction check
  (hidden other-hand/buried cards absent from public cards/legals; counts,
  viewer hand, buried count, and legal moves consistent; no seed field).

## Trust boundaries and non-goals

- **Differential conformance is L2, not an L3 refinement theorem.** Lean and
  Rust are compared over the corpus above; the Rust implementation is not
  mechanically proved equivalent to the Lean model and no extraction bridge is
  provided.
- **`native_decide` boundary.** Three finite golden checks (two state hashes
  and one permutation) use Lean's compiled evaluator via `native_decide`, which
  is a trusted finite-check boundary. All rule, transition, ordering, scoring,
  rejection, and conservation proofs are kernel-checked without `native_decide`.
- **Typed model boundary.** `Card` is a typed suit/rank pair (all 52 cards are
  representable, including non-Euchre ranks for validation rejection);
  `Seat`/`Team`/`Suit`/`Rank` are inductive types; `handle` counters and
  card lists are `Nat`/`List` values with the Rust fixed-capacity limits
  encoded by bounded push helpers (hands cap 6, buried cap 4, bidding history
  cap 8, current trick cap 4, trick history cap 5, move list logically ≤ 6).
  Raw Rust `u8`/`u16`/`u32` overflow outside the copied saturating operations
  is not separately proved as a global machine-bound invariant.
- **Partial rejection sampling.** `SplitMix64.nextBounded` models the exact
  rejection loop as a `partial def`; termination of the rejection loop and
  full RNG stream laws are not proved. Golden seeds/permutations and
  conformance cover deterministic behavior on the corpus.
- **Conservation scope.** The project proves deal total counts and local
  conservation/count-change lemmas for each card-moving transition, not a
  single inductive all-state multiset invariant across every possible
  malformed/duplicate permutation state. Permutation validation is modeled over
  the 24-element `Fin 24 → Card` permutation domain; short/long raw slices are
  not representable.
- **Omitted surfaces.** No AI/search/evaluation, matchmaking, serialization
  beyond `stateHash`/report keys, or full game-theoretic strategy theorem is
  modeled. Masked view redaction is checked by corpus and by the typed view
  structure (which stores only counts for hidden hands/buried cards and no
  seed/RNG state); no general information-flow theorem is claimed.

See [`../TRUST.md`](../TRUST.md) for the cross-engine registry.

## Commands

From this directory:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build euchre_conformance
./check_conformance.sh
```

Rust conformance formatting/linting:

```sh
cargo fmt --manifest-path rust_conformance/Cargo.toml --check
cargo clippy --manifest-path rust_conformance/Cargo.toml --all-targets -- -D warnings
```

Requirements: Lean 4 via `elan`, pinned by `lean-toolchain` to
`leanprover/lean4:v4.37.1`; Rust stable for `rust_conformance`. Generated
`.lake/`, `rust_conformance/target/`, and `rust_conformance/Cargo.lock` files
are ignored build artifacts.

## Source crate

- `crates/ldlt-euchre` (`src/lib.rs`, `src/rules.rs`, `src/state.rs`,
  `src/game.rs`, `src/hash.rs`, `src/view.rs`, `tests/rules.rs`)
- Crate docs: `crates/ldlt-euchre/README.md`
