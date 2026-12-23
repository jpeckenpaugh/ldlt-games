# Lean 4 model and proofs for `ldlt-spades`

This directory formalizes the deterministic four-player partnership Spades
state machine from `crates/ldlt-spades/` and provides an independent Rust/Lean
differential conformance bridge.

See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).

## Model scope

| File | Contents |
| --- | --- |
| `LdltSpades/Types.lean` | `Card = Fin 52`, suits/ranks, `Seat`, `Team`, `Phase`, `Action`, `IllegalMove`, `DealError`, `MatchResult`, `NilResult`, `Config`, fixed `Pair`/`Quad` containers, `TrickPlay`, `BidRecord`, `TrickRecord`, `TeamHandScore`, `HandResult`, `Event`, `Game`, `MaskedView` |
| `LdltSpades/Core.lean` | SplitMix64 and Fisher-Yates shuffle, seeded 52-card permutation, explicit-permutation validation and sorted deal, bidding order/validation, nil toggle, contract selection and tie rule, follow-suit and spades-broken lead restrictions, `trickWinner`, legal move ordering, scoring (made/set/overtricks/bags/ten-bag penalty/nil), match end/winner/tie, redeal/next-hand entry points, masked view construction |
| `LdltSpades/Hash.lean` | Exact FNV-1a 64 state hashing with the `ldlt-spades:state:v1` domain tag, field order, little-endian integer encoding, option/result tags, and lower-case hex formatting |
| `LdltSpades/Proofs.lean` | Kernel-checked invariants and golden vectors/hashes (detailed below) |
| `Main.lean` | Deterministic Lean conformance oracle |
| `rust_conformance/` | Standalone Rust package (`[workspace]`, package `spades_conformance`, publish disabled) driving the actual `ldlt-spades` crate and emitting the same report |
| `check_conformance.sh` | Builds the Lean executable, runs both oracles, and byte-diffs their reports |

Modeled rules match `crates/ldlt-spades/src/{rules,state,game,view,hash}.rs` and
`crates/ldlt-spades/docs/SPADES.md`: seats `0..=3` clockwise, teams `{0,2}` and
`{1,3}`, 13 sorted cards per seat, single-round bidding `0..=13` with optional
nil bids, higher partnership total wins with the last-positive-bid/first-seat
tie rule, permanent trump spades, follow-suit and spades-broken lead rules,
partnership scoring with nil bids isolated from the regular contract and bags,
ten-bag deductions, and match end at the configured winning score with
higher-score/equal-score tie resolution.

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core only (no
Mathlib, no proof holes, no added axioms). Concrete large hash goldens use the
documented `native_decide` boundary described below; smaller finite facts use
kernel `decide`/`rfl`.

- **Trick and spade rules**
  - `cardBeats_spade_of_not_spade`, `cardBeats_not_spade_of_spade`,
    `cardBeats_spades_iff`, `cardBeats_led_suit`, `cardBeats_off_suit_never`,
    `cardBeats_led_beats_off_suit`, `cardBeats_irrefl`.
  - `trickWinner_mem`: every winner returned by `trickWinner` is one of the
    played seats; plus empty/singleton facts and concrete goldens for trump,
    led-suit, spade-lead, and off-suit plays (`trickWinner_*`).
- **Bidding and contract selection**
  - `contractFromBids_higher_zero`, `contractFromBids_higher_one`: higher
    partnership total wins.
  - `contractFromBids_all_zero`, `contractFromBids_all_none`: an all-zero
    auction goes to the team of the seat left of the dealer.
  - Concrete tie-path goldens `contractFromBids_tie_example` and
    `contractFromBids_all_zero_example`.
- **Legal move soundness and completeness**
  - `mem_legalMovesFor_iff`: exact membership characterization across all three
    phases (inactive/over seats have no moves; bidding yields the ordered bid
    range; playing yields filtered hand cards in canonical order).
  - `legalMovesFor_bidding_sound` / `legalMovesFor_bidding_complete`,
    `legalMovesFor_playing_sound` / `legalMovesFor_playing_complete`.
  - Ordering/list characterizations: `legalMoves_bidding_order`,
    `legalMoves_bidding_nil_enabled`, `legalMoves_bidding_nil_disabled`,
    `legalMoves_playing_filter`, `legalMovesFor_handComplete_empty`.
  - Rule predicates: `playAllowed_lead_spade_blocked`,
    `playAllowed_lead_only_spades`, `playAllowed_lead_broken_spade`,
    `playAllowed_follow_suit_required`, `playAllowed_follow_suit_allowed`,
    `playAllowed_void_any_card`.
- **Card conservation**
  - `stateCardCount` counts live cards in all four hands plus current-trick and
    completed-trick cards (four per history record).
  - `setupHand_stateCardCount`, `newGame_stateCardCount`, and
    `fromPermutationGame_stateCardCount` establish 52 live cards after a deal.
  - `apply_cardCount` proves every accepted action preserves live card count
    under `PlayBounds`, with supporting lemmas for bidding, partial/completed
    tricks, history pushes, sorted deal, and scoring (`applyBid_cardCount`,
    `applyPlaySuccess_cardCount`, `playG1_cardCount`,
    `stateCardCount_scoreHand`, `setupHand_playBounds`, etc.).
- **Scoring formulas and bag accounting**
  - `scoreTwoSeats_made_iff`, `scoreTwoSeats_contractPoints_eq`,
    `scoreTwoSeats_overtricks_eq`, `scoreTwoSeats_made_cases`,
    `scoreTwoSeats_scoreDelta_eq`.
  - Bag bounds/accounting: `scoreTwoSeats_bagsAfter_lt_ten` (remaining bags
    always `< 10`), `scoreTwoSeats_bagPenalty_nonpos` (penalty is never
    positive), `scoreTwoSeats_bagsAfter_formula`,
    `scoreTwoSeats_bagPenalty_formula`, and
    `scoreTwoSeats_bag_accounting` (ten-bag penalty and remainder when bag
    addition does not saturate `u16`).
- **Nil separation and nil results**
  - `scoreTwoSeats_nil_first` and `scoreTwoSeats_nil_second`: a nil bidder's
    tricks contribute neither to the team's regular bid nor to eligible
    contract/overtrick tricks; only total tricks and nil points include them.
  - `nilResultFor_success_iff`, `nilResultFor_failed_iff`,
    `nilResultsOf_success_iff`, `nilResultsOf_failed_iff`: nil success is
    exactly zero tricks and failure is one-or-more tricks.
- **Match end**
  - `matchResult_win_zero_of_scores`, `matchResult_win_one_of_scores`,
    `matchResult_tie_of_scores`, `matchResult_win_zero_both_of_higher`,
    `isMatchOver_of_win`, `isMatchOver_of_tie`.
- **Rejection immutability**
  - `applyState_error_unchanged`, `applyAsState_error_unchanged`: every error
    returns the original state unchanged in the state-only semantics.
  - Explicit rules for match-over, hand-complete, wrong-seat, invalid-bid,
    nil-disabled, next-hand/redeal phase errors, and match-over deal errors
    (`apply_*_rejects`, `applyAs_notYourTurn_rejects`,
    `startNextHand*_rejects`, `dealWithPermutation_*`).
- **Masked-view redaction**
  - `maskedView_viewerHand_eq`, `maskedView_legalMoves_eq`,
    `maskedView_handCount_eq`, `maskedView_handIsVisible_iff`.
  - `maskedView_eq_of_hidden_hands`: changing any hidden hand contents while
    preserving the viewer's hand and public hand counts leaves the masked view
    unchanged (the view struct has no hidden-hand fields).
  - `maskedView_ignores_seed`: changing the seed fields does not change the
    masked view.
- **Golden vectors and hashes**
  - `splitmix64_seed0_first`, `splitmix64_seed42_first`, `fnv64_step_a` by
    kernel `decide`.
  - `shuffled_seed42_prefix` and `shuffled_seed42_suffix` by kernel `decide`.
  - `state_hash_seed42_initial` (`0xd4172493e84d0c69`) and
    `state_hash_seed42_after_bid3` (`0x0231a3a5b8ec9669`) by documented
    `native_decide`; `seed42_initial_phase` by kernel `decide`.

## Conformance coverage

`./check_conformance.sh` builds the Lean oracle, runs both reports, and requires
byte equality. The report has **104 lines, 24,670 bytes** and covers:

- **Deals and hashes**: full 52-card permutations and initial hand/state keys
  for golden seeds `0, 1, 7, 42`; seed-42 repeat determinism; golden seed-42
  shuffle prefix/suffix; seed-42 initial and post-`Bid(3)` state hashes;
  hash sensitivity across seeds; `from_permutation` / `from_deck` equivalence;
  short-deck and duplicate-card deal errors.
- **Bidding and ties**: initial bidding legal listing (`b0..b13`), wrong-turn,
  invalid-bid, play-during-bidding, premature next-hand/redeal, and duplicate
  redeal rejects with unchanged state hashes; a four-bid normal path; zero-total
  tie (`[0,4,7,3]` → team 0, bid 7); all-zero tie (`[0,0,0,0]` → team 1, bid 0);
  nil-disabled legal listing (`b1..b13`), nil rejection, and contract result.
- **Play and trick rules**: lead-start legal listing excluding unbroken-spade
  leads; must-not-lead-spades and must-follow-suit rejects; follow-suit
  listing; void-hand listing; completed-trick winner/history; spades-broken
  trigger and spade-trump winner; legal spade lead after break; must-follow
  spade lead restriction; only-spades hand allowed to lead spades before break;
  and five `trick_winner` vectors.
- **Scoring**: made contract with overtricks, nil successes, bags; set contract;
  nil failure with partner regular contract; ten-bag accumulation and penalty
  across two hands with dealer rotation; full `TeamHandScore` and `HandResult`
  fields and state hashes.
- **Match end**: single team threshold reach, both teams reach with higher
  score, both reach with equal score (tie), and other team reaching; winning
  source and `start_next_hand` match-over rejection.
- **Rejection immutability**: bidding/playing/hand-complete/match-over rejects,
  wrong seat, invalid bid, nil disabled, card-not-in-hand, spade-lead/follow
  rejects, phase errors, redeal duplicate, and match-over next-hand/redeal
  errors, checking unchanged state and state hash.
- **Scripted hands**: first-legal-action full hand runs for seeds `0, 1, 7, 42`
  (56 actions each), including action count, final hash/phase, replay hash
  equality, and adjacent state-hash advance.
- **Masked views**: all four seats in bidding, playing, after one play, and
  hand-complete phases, with hand counts, viewer hand, legal moves, histories,
  results, visibility bits, and no-seed marker; hidden-hand swap and seed-change
  views compared for redaction equality.

## Trust boundaries and limitations

- **L2, not L3.** Differential conformance is strong regression evidence over
  the corpus above; it is not a machine-checked refinement proof from Rust
  source to Lean. The Lean model and Rust crate are separate implementations.
- **Documented `native_decide` boundary.** Two finite golden state-hash checks
  (`state_hash_seed42_initial`, `state_hash_seed42_after_bid3`) use
  `native_decide` because kernel reduction of the full byte-hash over the
  initial state is impractical. All other proofs are ordinary kernel-checked
  terms; small finite checks use `decide`/`rfl`.
- **Bounded bounded-draw fuel.** `SplitMix64.nextBounded` models the crate's
  rejection sampling with `NEXT_BOUNDED_FUEL = 64` attempts. Every conformance
  seed accepts well within this fuel; behavior after 64 consecutive rejected
  draws is outside the model.
- **Validated deal permutations.** `dealHands` implements the documented
  round-robin seat assignment and canonical sorting for validated 52-card
  permutations; explicit-deck and explicit-permutation constructors validate
  card count and duplicates before setup. Direct unvalidated `dealHands` calls
  on malformed permutations are outside the public API boundary.
- **Typed model boundary.** Cards are `Fin 52`, seats/teams/phases are typed,
  and histories use bounded lists whose playing-phase bounds are tracked by
  `PlayBounds`. Raw out-of-range integers cannot be represented as cards; bids
  use `Nat` so out-of-range bids can be rejected exactly like Rust `u8` values
  above 13. Rust's private fixed-capacity padding slots are not modeled, only
  live values.
- **Arithmetic modeling.** Scoring uses mathematical `Int`/`Nat` with explicit
  saturating helpers (`satAddU8`, `satAddU16`, `satAddU32`, `satAddI32`);
  reachable scores stay far from saturation, and saturation helpers are
  modeled for correspondence with Rust's saturating arithmetic.
- **Out of scope.** Blind nil, ten-for-two-hundred bonus, AI/search, UI,
  network play, and serialization/ABI layers are absent from the crate and not
  modeled. The crate's `no_std` allocation guarantees are not separately
  proved here.

## Commands

From this directory (`${HOME}/.elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build spades_conformance
./check_conformance.sh
```

From the repository root, lint the standalone Rust conformance package:

```sh
cargo fmt --manifest-path lean/spades/rust_conformance/Cargo.toml --check
cargo clippy --manifest-path lean/spades/rust_conformance/Cargo.toml --all-targets -- -D warnings
```

Requirements: Lean 4 via `elan` pinned by `lean-toolchain` to
`leanprover/lean4:v4.37.1`, and Rust stable. The Rust package has its own
`[workspace]` marker so it stays outside the repository workspace; generated
`.lake/`, `rust_conformance/target/`, and `rust_conformance/Cargo.lock` files
are ignored.

## Source crate

- `crates/ldlt-spades/src/lib.rs`, `src/rules.rs`, `src/state.rs`, `src/game.rs`,
  `src/view.rs`, `src/hash.rs`
- docs: `crates/ldlt-spades/README.md`, `crates/ldlt-spades/docs/SPADES.md`
- integration tests: `crates/ldlt-spades/tests/rules.rs`
