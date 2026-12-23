# Lean 4 model and proofs for `ldlt-hearts`

This project formalizes the deterministic four-player Hearts engine from
`crates/ldlt-hearts` in Lean 4 and provides an independent Rust/Lean
differential conformance oracle.

See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltHearts/Basic.lean` | `Card = Fin 52`, suits/seats/pass directions/phases/actions, error types, moon rules, `Config` and builders, card helpers, hand insertion/removal, card sorting |
| `LdltHearts/Rng.lean` | `SplitMix64`, fueled unbiased `nextBounded`, descending Fisher-Yates `shuffledPermutation` |
| `LdltHearts/State.lean` | Full Hearts state, deterministic dealing, pass rotation and simultaneous transfer, play validation (follow suit, hearts broken, first-trick points), trick resolution/history, hand scoring/moon rules, match end/lowest-score winner, legal move ordering, `apply`/`applyAs`, rejects |
| `LdltHearts/Hash.lean` | Exact FNV-1a 64 canonical byte encoding and `stateHash` |
| `LdltHearts/View.lean` | Viewer-specific `MaskedView` exposing only own hand/own pending pass, public table state/histories, hand counts, and viewer legal moves |
| `LdltHearts/ProofsBasic.lean` | Sorted hand insertion/removal count, length, membership, permutation, and multi-seat card-count lemmas |
| `LdltHearts/ProofsRules.lean` | Pass-transfer card-count conservation; trick-winner suit/membership/max-rank theorem; follow-suit, first-trick point, hearts-unbroken, and Q♠ lead validation lemmas; playing legal-move membership characterization |
| `LdltHearts/ProofsGame.lean` | `playCard` success/hands/hearts-broken properties; play-zone card conservation across `playCardPre`, `finishTrick`, and `playCard`; `lowestScoreSeat` minimality/tie-break spec; winner spec; shooter lookup and score-delta formulas |
| `LdltHearts/ProofsScoring.lean` | Normal/moon score-delta sum formulas (normal = sum of points taken; standard moon = 78; shooter moon = 26), shooter points, winner/lowest-score properties, score-hand result/scores projections |
| `LdltHearts/ProofsView.lean` | Masked-view field projections, viewer-only hand/pending pass, hand visibility, pending-pass privacy across non-passing/not-submitted states, other-seat pending irrelevance |
| `LdltHearts/ProofsReject.lean` | Rejected `finishTransition`/`finishTransitionAs` state immutability, exact match-over/hand-complete/not-your-turn/action-not-allowed/pass/deal rejection cases, golden shuffle/SplitMix vectors, seed-42 initial state hash witness |
| `Main.lean` | Executable Lean conformance oracle |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`) driving the actual `ldlt-hearts` crate and emitting the same report |
| `check_conformance.sh` | Builds both sides and diffs reports byte for byte |

## Proved guarantees

All proofs are kernel-checked Lean 4 using Lean core only (no Mathlib, no
`sorry`/`admit`, no added axioms). Finite golden shuffle/SplitMix vectors are
proved with kernel `decide`; full UInt64 state hashing for the concrete seed-42
golden witness uses `native_decide` (documented below).

- **Card conservation**
  - Insertion/removal and sorted hand operations preserve per-card counts
    (`Hand.count_insertSorted`, `Hand.count_remove`, `Hand.count_removeCards`,
    `count_insertCardsHand`, etc.).
  - Final passing transfer preserves the global count of every card across all
    four hands for `Left`, `Right`, and `Across`
    (`passTransfer_preserves_cardCount`).
  - An accepted play moves the played card from the actor's hand into the
    current trick or completed-trick history without changing total cards in
    play zones (`playCard_preserves_zoneCount`), from `playCardPre` through
    `finishTrick` and hand scoring.
- **Play legality and trick rules**
  - Followers holding the led suit must follow it
    (`validatePlay_follow_suit`); void players on trick one cannot play a point
    card while holding a non-point card
    (`validatePlay_void_first_trick_point`); leading an unbroken heart while
    holding a non-heart is rejected (`validatePlay_leading_heart_unbroken`);
    leading Q♠ on trick one while holding a non-point card is rejected
    (`validatePlay_leading_queen_first_trick`).
  - Playing legal cards exactly matches `legalMovesFor` membership during
    playing (`mem_legalMovesFor_playing_iff`).
  - An accepted play updates `heartsBroken` to `old || isHeart(card)`, a heart
    play breaks hearts, and hearts-broken is monotone under play
    (`playCard_ok_heartsBroken`, `playCard_breaks_hearts`,
    `playCard_heartsBroken_monotone`, `playCard_nonheart_preserves`).
  - Trick winner is always one of the four played cards, has the led suit, and
    has maximum rank among played cards of the led suit
    (`trickWinnerAux_spec`, `trickWinner_card_suit`,
    `trickWinner_mem_players`, `trickWinner_max_rank`).
- **Scoring, moon, and match end**
  - Shooter lookup returns the shooter seat with 26 points and normal-hand
    deltas equal `pointsTaken` (`findShooter_some_points`,
    `scoreHand_shooter_none_deltas`).
  - Delta sums are proved: normal hand = sum of `pointsTaken` (and equals 26
    when that sum is 26); `AddToOpponents` moon = 78 with shooter 0 and each
    opponent 26; `AddToShooter` moon = 26 with shooter 26 and others 0
    (`scoreHand_shooter_none_total`, `scoreHand_moon_addToOpponents_sum`,
    `scoreHand_moon_addToShooter_sum`).
  - Lowest-score seat is a minimum and breaks ties by lowest seat index
    (`lowestScoreSeat_spec`). Match winner is only defined when the match is
    over, equals the lowest-score seat, and satisfies the tie-break rule
    (`winner_spec`, `winner_is_lowest`, `winner_tie_break`).
- **Masked views**
  - Every exposed view field is proved equal to the corresponding public/own
    field (`maskedView_*` projector lemmas); `viewerHand` is only the viewer's
    hand (`maskedView_viewerHand`), other hands contribute only counts, and
    `viewerPendingPass` is only the viewer's own pending pass.
  - In non-passing phases or before viewer submission, pending pass is
    `none` (`maskedView_pendingPass_none_of_not_passing`,
    `maskedView_pendingPass_none_of_not_submitted`), and changing another
    seat's pending pass cannot change the viewer's pending-pass field
    (`maskedView_pendingPass_ignores_other`).
- **Rejections and immutability**
  - Rejected `finishTransition`/`finishTransitionAs` return the exact original
    state (`finishTransition_error_unchanged`,
    `finishTransitionAs_error_unchanged`), with explicit rejection lemmas for
    match-over, hand-complete, wrong-turn, wrong-phase action, duplicate pass,
    pass card-not-in-hand, and explicit-deal rejection cases.
- **Golden vectors**
  - Seed 0/42 shuffled permutation prefix/suffix, SplitMix64 first outputs
    (kernel `decide`), and seed-42 initial full-state hash
    `0xa91c1c5933b23031` (`native_decide` witness; cross-checked by conformance).

## Conformance coverage

`./check_conformance.sh` builds the Lean oracle and the standalone Rust
package and compares their reports byte-for-byte. The current report has
**123 lines / 42,347 bytes** and covers:

- **Golden deals/hashes**: seeded permutations for seeds 0/9/42 with full
  initial state keys/hashes and all 11 config variants (dealer, winning score
  normalization, passing disabled, first direction, hand limit, moon rule).
- **Passing**: `Left`/`Right`/`Across`/`Hold` initial states, full 286-move
  pass legal-move listing/order, step-by-step pending pass observations,
  simultaneous final transfer of all four selections, Hold/pass-disabled
  branches, and atomic-transfer/privacy rejections.
- **Playing rules/tricks**: first-trick point-card restrictions including
  Q♠ lead rejection, follow-suit enforcement, hearts-only lead and
  hearts-broken transitions, second-trick Q♠ legality, and trick winner/point
  accounting for heart and Q♠ tricks.
- **Scoring/match end**: full suit-block moon hand under both moon rules,
  normal non-moon seeded hand found deterministically, replay checkpoint
  determinism, multi-hand match end with lowest-score tie-break, `max_hands`
  limit, and match-over rejection/empty legal moves.
- **Rejects/no-mutation**: initial passing and playing-phase rejections,
  duplicate/card-not-in-hand/not-your-turn/action-not-allowed errors, started
  hand-complete rejections, invalid duplicate redeal, with state-hash
  unchanged checks.
- **Scripted hand and masked views**: seed-42 auto-play checkpoint transcript
  (final hand result/state); per-seat masked views in passing (before/after
  one pass), mid-playing, hand-complete, and match-over phases, with own
  hand/pending visibility, counts, public histories, legal moves, zero hidden
  card leaks, and no seed/RNG tokens in serialized view text.

## Trust boundaries and non-goals

- **L2 differential conformance, not L3 refinement.** Lean and Rust are
  independently implemented and compared over the report corpus. Rust source
  is not proved equivalent to Lean.
- **`native_decide` boundary.** `initial_state_hash_seed42` in
  `LdltHearts/ProofsReject.lean` uses `native_decide` for the concrete 64-bit
  FNV state-hash witness because kernel reduction of the UInt64 hash hits
  recursion-depth limits. This is compiled evaluation, not a kernel proof of
  that single concrete constant; all structural lemmas and golden shuffle/
  SplitMix vectors are kernel-checked. The hash is also independently
  exercised by conformance.
- **Typed/deal boundary.** Permutations are represented as lists with a
  length/nodup validation hook; the model's general dealing invariant (each
  hand has 13 sorted distinct cards and the deal preserves the deck multiset)
  is not proved as one theorem. Transition conservation and rule proofs are
  stated for the model state/operations covered above; sorted-hand invariants
  are used by concrete conformance fixtures rather than a totality proof for
  arbitrary malformed list states.
- **Bounded arithmetic/fuel.** Small counters/points model Rust `u8`/`u16`
  saturation via `min 255`/`min 65535` where used; hand numbers/seeds are
  `Nat`. `SplitMix64::nextBounded` uses a 1000-draw fuel cap for the rejection
  loop; every bound in Hearts (≤ 52) accepts immediately in the corpus, and
  the cap is not exercised or proved sufficient for adversarial state search.
- **Scoring totality.** Normal delta sums follow the score-when-shooter-some
  formulas; the model proves moon sums unconditionally over any state with a
  shooter and normal sum equals `pointsTaken`. A separate invariant proving
  that `pointsTaken` sums to 26 for every reachable completed hand is not
  formalized; conformance exercises the actual completed-hand corpus.
- **Omitted surface.** No AI, UI, networking, WASM bindings, or performance
  claims; no exhaustive game-tree/state-space enumeration and no search.

## Commands

From this directory (`${HOME}/.elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build hearts_conformance
./check_conformance.sh
cargo fmt --manifest-path rust_conformance/Cargo.toml --check
cargo clippy --manifest-path rust_conformance/Cargo.toml --all-targets -- -D warnings
```

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and
Rust stable for `rust_conformance`. The Rust package has its own `[workspace]`
marker so it stays outside the repository Cargo workspace; generated `.lake/`,
`rust_conformance/target/`, and `rust_conformance/Cargo.lock` are ignored.

## Source crate

- `crates/ldlt-hearts` (`src/rules.rs`, `src/state.rs`, `src/game.rs`,
  `src/hash.rs`, `src/view.rs`)
- Crate docs: `crates/ldlt-hearts/README.md`,
  `crates/ldlt-hearts/docs/HEARTS.md`
