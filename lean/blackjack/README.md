# Lean 4 model and proofs for `ldlt-blackjack`

This directory formalizes the deterministic, allocation-free single-player
Blackjack rules engine from `crates/ldlt-blackjack/src/{config,hand,hash,shoe,game}.rs`
and provides an independent Rust/Lean differential conformance bridge through
`rust_conformance/`.

Return to the [verification index](../README.md), [trust boundaries](../TRUST.md),
or the [retrospective and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltBlackjack/Rng.lean` | `SplitMix64` state/output finalizer, unbiased rejection-sampled `next_bounded` with explicit fuel, range proofs, golden `next_u64` vector |
| `LdltBlackjack/Hand.lean` | `Card = Fin 52`, rank/suit encoding, hard card values, `HandValue` soft/hard ace promotion, `Hand` with 32-card cap, value bounds and best-ace-assignment proofs, documented ace edge-case examples |
| `LdltBlackjack/Shoe.lean` | 1-to-8-deck `freshShoe`, exact Fisher–Yates `shuffle`/`shuffleAux` over live card slices, `drawTop`, permutation/length/card-count conservation proofs |
| `LdltBlackjack/Game.lean` | `Config`/`DealerRule`/`ConfigError`, `Status`, `Outcome`, `Action`, `Reject`, `Event`, `State`, validation, deal order, natural resolution, S17/H17 dealer draw policy, settlement, Hit/Stand/DoubleDown/NextHand transitions, legal actions, `PlayerView`/masked view, hash-ready state fields |
| `LdltBlackjack/Hash.lean` | Exact FNV-1a 64 implementation over canonical little-endian state encoding (config, status/outcome, counters, hands/doubled flags, RNG state, remaining shoe order), FNV/golden vector theorems, golden initial/Hit/two-deck hash witnesses |
| `LdltBlackjack/Proofs.lean` | Kernel-checked rejection order/no-mutation, natural settlement, dealer/non-bust settlement outcomes, bust-without-dealer-draw, legal-action semantics, hole-card independence of `PlayerView`, and shuffle/reshuffle/draw/deal card conservation |
| `Main.lean` | Executable Lean conformance oracle emitting the canonical report |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`, package `blackjack_conformance`, `publish = false`, edition 2021) driving the actual crate |
| `check_conformance.sh` | Builds both sides and byte-diffs their reports |

## Proved guarantees

All proof files use Lean core only (no Mathlib, no `sorry`/`admit`). The
structural FNV laws, range/conservation/transition/settlement/view theorems are
kernel-checked; seven finite golden vector/hash witnesses in `Hash.lean` use
`native_decide` (the compiled evaluator) and are listed in the trust boundary
section below.

- **Hand values and aces**
  - `cardValue_bounds`: every card has hard value in `1..=10`; ace is 1.
  - `handValue_soft_iff` / `handValue_soft_total` /
    `handValue_hard_total`: a soft total is exactly `hardTotal + 10` when at
    least one ace is present and the promoted total is `≤ 21`; otherwise the
    hard total is reported.
  - `hardTotal_add_ten_mul_ge_two_bust`: promoting two or more aces to eleven
    always busts (because every card has hard value at least one, so
    `hardTotal ≥ aceCount`).
  - `handValue_best_ace_assignment` and
    `handValue_valid_ace_assignment`: the reported total is the maximum
    non-busting total over all ace-eleven assignments, and whenever it is
    `≤ 21` it corresponds to a valid assignment.
  - `handValue_bust_iff_hard_gt_21`, `handValue_soft_le_21`,
    `handValue_soft_not_bust`: bust/soft behavior matches the crate.
  - Named kernel-checked ace examples: `A,6 = 17 soft`, `A,6,10 = 17 hard`,
    `A,A = 12 soft`, `A,A,9 = 21 soft`, `A,A,9,5 = 16 hard`,
    `A,A,A,8 = 21 soft`, `A,A,A,A,10 = 14 hard`, plus natural/non-natural 21
    and bust markers.
- **Shoe, Fisher–Yates, and card conservation**
  - `freshShoe_length` / `freshShoe_count`: a fresh multi-deck shoe has
    `52 * decks` cards and each card index appears exactly `decks` times.
  - `swapAt_perm`, `shuffle_perm`, `shuffle_length`, `shuffle_count`: every
    Fisher–Yates swap and the full seeded shuffle are permutations of the
    live shoe, preserving length and every card count.
  - `reshuffleShoe_count` / `reshuffleShoe_length`: rebuilding the shoe from
    configured decks restores exactly `decks` copies of each card and length
    `52 * decks`, independent of the old remaining order.
  - `drawN_spec`, `handsFromDrawn_counts`, `dealFrom_counts`,
    `dealHand_counts`: with at least four cards remaining (the no-reshuffle
    deal condition), drawing four cards and building player/dealer hands
    conserves every card count (`remaining shoe + player + dealer = initial
    shoe`); `drawCard_count_of_ne_nil` / `drawCard_shoe_length_of_ne_nil`
    cover the single non-empty draw path, and `resolveNaturals` preserves
    shoe/hand cards.
- **Configuration, dealer policy, legal actions, and rejection**
  - `config_validate_ok_iff`: validation accepts exactly `1..=8` decks and
    `cutCard ≤ decks * 52`; concrete reject values for decks 0/9 and cut
    53/417 are checked.
  - `dealerShouldHit_eq_true_iff`: dealer draws on totals below 17, and on
    soft 17 only under H17 (`dealerShouldHit_soft17_s17`,
    `dealerShouldHit_soft17_h17`).
  - `legalActions_settled`,
    `legalActions_playerTurn_double`,
    `legalActions_playerTurn_noDouble`: canonical action order and
    double-down legality match `allowDoubleDown && player.len == 2`.
  - Exact rejection/order theorems:
    `hit_reject_settled`, `stand_reject_settled`,
    `doubleDown_reject_settled`, `doubleDown_reject_disallowed`,
    `doubleDown_reject_cannotDouble`, `startNextHand_reject_inProgress`,
    their `apply` wrappers, and `newHand_reject_inProgress`; each rejection
    returns the exact input state.
- **Settlement correctness**
  - `resolveNaturals_both_blackjack`, `resolveNaturals_player_blackjack`,
    `resolveNaturals_dealer_blackjack`, `resolveNaturals_none`,
    `resolveNaturals_outcome_matches`: two-card natural resolution and
    immediate settlement/push behavior.
  - `settleOutcome_dealer_bust`, `settleOutcome_player_higher`,
    `settleOutcome_dealer_higher`, `settleOutcome_push` and
    `playDealerAndSettle_outcome_eq` / `_status` / `_outcome_field`: the
    dealer-bust/compare/push rules and final `Settled`/`Outcome` fields.
  - `hit_bust_outcome` and `doubleDown_bust_outcome`: a player bust settles
    as `DealerWin` immediately, marks double-down, and preserves the dealer
    hand without drawing.
- **Masked view and hidden hole card**
  - `maskedView_status`, `_playerHand`, `_dealerCardCount`,
    `_shoeRemaining`, `_outcome`, `_legalActions` expose only the visible
    fields.
  - `maskedView_ignores_hole_card`: replacing the dealer's second (hole) card
    leaves `maskedView` identically equal when upcard and dealer card count
    are unchanged; `maskedView_ignores_rng`, `maskedView_ignores_seed`, and
    `maskedView_ignores_shoe_order` likewise prove the view carries no seed,
    RNG state, or shoe order.
- **Hash determinism**
  - FNV-1a append/bound laws (`fnvBytes_append`, `fnvBytes_lt`,
    `fnv1a64_lt`), kernel FNV vectors (`fnv1a64_empty`, `fnv1a64_a`,
    `fnv1a64_foobar`), `State.stateHash_congr`, and `State.stateHash_deterministic`;
    golden state/shuffle vectors are checked in `Hash.lean` and independently
    matched by both runtimes in conformance.

## Conformance coverage

`./check_conformance.sh` builds both oracles and diffs their reports
byte-for-byte. The report has **427 lines, 69,742 bytes** and covers:

- **RNG and shoe golden vectors**: `SplitMix64` first five `u64` outputs and
  states for seeds 0/42; bounded draws for bounds 6/52/2 including rejection
  sampling; bound-1 no-draw; 1-to-8-deck shoes for seeds 0/42 with full
  length, post-shuffle RNG state, bottom/top slices, first five drawn cards,
  and per-card count conservation.
- **Cards and hand values**: all 52 `card_value` values; 14 hand fixtures
  (empty, hard/soft examples, multi-ace edge cases, two-card natural
  blackjack, three-card 21, bust) with `Hand::value` vs direct `hand_value`,
  `is_21`, `is_bust`, and `is_blackjack`.
- **Configuration**: validation and `Game::new` results for valid/invalid
  deck counts and cut-card boundaries; default S17/double/cut metadata.
- **Golden deals and hashes**: single-deck seed 0 initial state (hash
  `0xfc8b356727fd04d4`), Hit transition hash `0xee919c8313a29d85`, two-deck
  seed 42 cut 26 initial hash `0x6732e82754e875dc`, and all 1..8 deck counts
  at seed 42 with full state keys/RNG hashes.
- **Action fixtures**: player natural, dealer natural, both-natural push,
  stand win/loss/push, soft player hand, double win and double bust, a
  two-hit bust sequence with dealer length preserved, soft-17 S17 vs H17
  comparison on the same seed, and H17 soft-17-to-hard-17 stop case.
- **Rejections**: early `NextHand`/`start_next_hand`/`new_hand`; settled
  `Hit`/`Stand`/`DoubleDown`; double-disabled legal list/reject and settled
  check-order (HandOver before DoubleDownNotAllowed); double after a
  non-settling hit (`CannotDouble`); every case includes full state/hash and
  unchanged flag.
- **Cut-card and reshuffle traces**: full per-action trace for cut card 52
  (reshuffle on each of three hands), deterministic digests/reshuffle counts
  for two-deck cut 12 and cut 40 (40 hands), single-deck cut 0 mid-hand
  reshuffle trace (60 hands), and eight-deck fixture trace (20 hands).
- **Masked views**: 128 seeds played by a hit-below-17 policy, checking every
  state's view fields, alias equality, dealer hidden count, upcard value,
  legal actions, and runtime/Debug leak checks for the hole card, seed, RNG,
  and remaining shoe; every emitted view line reports `ok=true hidden=true`.
- **Determinism/sensitivity**: clone/replay equality and hashes; seed, dealer
  rule, double-down flag, cut card, and deck count each affect the state hash.
- **Bounded seeded sweeps**: per-step and final-state FNV digests plus outcome
  counts for seeds `0..1000` under stand-on-17-or-higher policy and seeds
  `0..256` under always-hit policy.

## Trust boundaries and non-goals

- **Differential conformance is L2, not an L3 refinement theorem.** Lean and
  Rust are independently implemented and compared over the report corpus
  above; the Rust source is not mechanically proved equivalent to Lean, and
  no extraction/generated bridge is provided.
- **`native_decide` boundary.** Seven concrete golden witnesses in
  `LdltBlackjack/Hash.lean` (`shuffle_seed0_state_golden`,
  `shuffle_seed0_first_eight_golden`, `shuffle_seed0_last_eight_golden`,
  `initial_seed0_hash_golden`, `initial_seed0_deal_golden`,
  `hit_seed0_hash_golden`, `initial_seed42_decks2_hash_golden`) use Lean's
  compiled evaluator via `native_decide`; all other theorems, including FNV
  laws, hand/ace bounds, shuffle permutation/conservation, settlement,
  rejections, and view hole independence, are ordinary kernel-checked proofs.
  The same values are independently produced by the executable Lean oracle
  and the Rust crate in conformance.
- **Bounded rejection and dealer fuel.** `SplitMix64.nextBounded` uses a
  2048-draw fuel bound for rejection sampling, and the dealer draw loop uses
  fuel 64. Both are far beyond any reachable conformance trace and are
  documented finite abstractions; a pathological stream exceeding the
  rejection fuel would fall back to `0` without consuming state, and dealer
  fuel exhaustion would stop the loop. The proofs state range/termination
  facts for the modeled transitions rather than probabilistic termination of
  arbitrary unbounded loops.
- **Counter bounds.** `handNumber` and `shoeReshuffles` are modeled as natural
  numbers reduced modulo `2^32` on increment (`wrap32`), matching Rust's
  `u32::wrapping_add`; hand length/capacity is modeled with the 32-card push
  cap. `Config.decks`/`cutCard` are `Nat` in the model (validated to
  `1..=8` / `≤ decks * 52`), so malformed out-of-u8-range Rust configs are
  outside the reachable model boundary; conformance covers the invalid
  boundary values in the crate contract.
- **Hand storage capacity.** The Rust fixed array comparator/index behavior is
  represented by `List Card` with the same 32-card cap and value semantics;
  reachable hands are far below the cap. Memory layout, `no_std`, fixed array
  placeholders, and debug formatting mimicry are not modeled.
- **Omitted surface.** Bankroll/betting, splitting, insurance, surrender,
  side bets, UI/I/O, wasm bindings, and any search/policy optimization are
  out of scope. The conformance policy traces are deterministic fixtures, not
  optimal-play claims. The state hash is an identity/replay check, not a
  cryptographic hash.
- **Conformance package dependencies.** `rust_conformance/` intentionally has
  its own `[workspace]` and drives the actual `ldlt-blackjack` crate; it also
  takes direct path dependencies on the crate's `ldlt-cards` and `ldlt-rng`
  workspace siblings to inspect raw card/RNG golden vectors without adding
  any test-only APIs to the engine crate.

## Commands

From this directory (`${HOME}/.elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake build blackjack_conformance
./check_conformance.sh
cargo fmt --manifest-path rust_conformance/Cargo.toml --check
cargo clippy --manifest-path rust_conformance/Cargo.toml --all-targets -- -D warnings
```

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and Rust
stable for `rust_conformance`. Generated `.lake/`,
`rust_conformance/target/`, and `rust_conformance/Cargo.lock` artifacts are
ignored.

## Source crate

- `crates/ldlt-blackjack` (`src/config.rs`, `src/hand.rs`, `src/hash.rs`,
  `src/shoe.rs`, `src/game.rs`); tests: `tests/rules.rs`
- Crate docs: `crates/ldlt-blackjack/README.md`,
  `crates/ldlt-blackjack/docs/BLACKJACK.md`
