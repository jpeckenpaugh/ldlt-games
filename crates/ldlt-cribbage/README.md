# ldlt-cribbage

Deterministic, allocation-free (`no_std`) two-player standard Cribbage rules and
match state machine, built on [`ldlt-cards`](https://docs.rs/ldlt-cards) and
[`ldlt-rng`](https://docs.rs/ldlt-rng).

## Features

- Two seats (`0` and `1`), standard 52-card deck, six cards dealt to each
  player, dealer alternating every hand (first dealer configurable, default
  `Seat::Zero`)
- Explicit phases: `Discard`, `Pegging`, `Show`, `HandComplete`
- Discard two cards per player to the dealer's crib, hidden from both players
  until the show; his heels (2 for a jack starter) scored immediately
- Full pegging with explicit `Action::PlayCard` and `Action::Go`, running count
  capped at 31, count resets, last-card points, fifteens, thirty-ones, pairs,
  pair royal, four of a kind, and consecutive runs
- Automatic no-muggins show counting in order: non-dealer hand, dealer hand,
  dealer crib, via `Action::CountNext`
- Public `score_hand` and `score_crib` scoring functions returning a per-component
  `HandScore` (fifteens, pairs, runs, flush, nobs, total)
- Match ends immediately when a player reaches or exceeds the configurable
  winning score (default 121), including mid-pegging or mid-show; complete
  deterministic `HandResult` records every component and `stages_counted`
- Seeded deterministic deals plus explicit deck/permutation entry points for
  golden vectors and conformance tests
- Legal move lists (`MoveList` / `LegalActions`) in documented canonical order
- Viewer-specific `MaskedView` redaction (own cards + public state; hidden
  opponent cards and crib until the show reveals them; no seed or deck order)
- Deterministic 64-bit FNV-1a `state_hash()` over the complete state
- `#![cfg_attr(not(test), no_std)]`, `#![forbid(unsafe_code)]`, fixed-capacity
  storage, no heap allocation

## Rules and defaults

| Rule | Behavior |
| --- | --- |
| Players | 2 seats: `Seat::Zero` (0) and `Seat::One` (1) |
| Dealer | Alternates each hand; first dealer configurable, default seat 0 |
| Deal | 6 cards each, one at a time starting with the non-dealer; hands sorted canonically |
| Discard | Non-dealer discards first, then dealer, each discarding 2 cards to the dealer's crib |
| Starter | Next card in the shuffled deck, revealed after both discards; hidden during discard |
| Heels | Starter is a jack: dealer scores 2 immediately |
| Pegging | Non-dealer leads; running count starts at 0 and may not exceed 31 |
| Go | Required when no card fits; that player is skipped for the rest of the count; both players must say go (or the other player is out of cards) to end a count below 31 |
| Last card | 1 point for the last card of a count below 31; exactly 31 scores 2 (no extra last-card point) |
| Pegging scores | 15: 2, 31: 2, pair: 2, pair royal: 6, four of a kind: 12, run of 3+: length |
| Show order | Non-dealer hand, dealer hand, dealer crib, each via `Action::CountNext` |
| Hand scoring | Fifteens 2 each; pairs; runs; flush 4 or 5; nobs 1 |
| Crib scoring | Fifteens; pairs; runs; flush 5 only; no nobs |
| Match end | First score `>= winning_score` (default 121) wins immediately, even mid-pegging/show |
| Muggins | Not played: all eligible points are scored automatically |

Full rule decisions, the state machine, masked-view policy, and the exact
state-hash encoding are in [docs/CRIBBAGE.md](docs/CRIBBAGE.md).

## Deterministic dealing

`shuffled_permutation(seed)` takes `Deck::standard()` in canonical ascending
order, shuffles it with `Deck::shuffle` using `SplitMix64::new(seed)`
(descending Fisher–Yates), and returns the resulting 52-card order:

- indices `0..12` are dealt one at a time starting with the non-dealer (even
  indices to the non-dealer, odd indices to the dealer); each hand is sorted
  canonically;
- index `12` is the starter;
- indices `13..52` are unused by the engine.

`Game::new_with_permutation`, `Game::from_permutation`, `Game::from_deck`,
`Game::start_next_hand_with_permutation`, and `Game::deal_with_permutation`
accept explicit deck orders.

## Example

```rust
use ldlt_cribbage::{Action, Config, Game, Phase, Seat};

let mut game = Game::new(Config::new(42));
assert_eq!(game.phase(), Phase::Discard);
assert_eq!(game.dealer(), Seat::Zero);
assert_eq!(game.current_player(), Some(Seat::One)); // non-dealer discards first
assert_eq!(game.hand(Seat::One).len(), 6);

let non_dealer = *game.hand(Seat::One);
let first = non_dealer.as_slice()[0];
let second = non_dealer.as_slice()[1];
let event = game.apply(Action::Discard(first, second)).unwrap();
assert_eq!(event.phase_after, Phase::Discard);
assert_eq!(game.current_player(), Some(Seat::Zero));
assert_eq!(game.crib().len(), 2);
```

## Golden vectors

- Seed `0`, first dealer seat 0: deal permutation begins `[46, 36, 8, 40, 14,
  24, 44, 9, 15, 0, 10, 6, 34]`; non-dealer (seat 1) receives indices `[8, 10,
  14, 15, 44, 46]`, dealer (seat 0) receives `[0, 6, 9, 24, 36, 40]`, starter
  is index `34`; initial state hash `0x7ed0db1886fb0d01`.
- Seed `42`: initial state hash `0x77063ed22d065886`.
- Score hands: the 29 hand `5C 5D 5H JS | 5S` scores 16 fifteens + 12 pairs +
  1 nobs = 29; the 28 hand `5C 5D 5H 5S | JH` scores 16 + 12 = 28; `4C 4D 5H
  5S | 6C` scores 24; the double-double run `3C 3D 4H 4S | 5C` scores 20.
- Go/pegging scenario (`10C,10S,6D`, go, go, then `8S,8C,7H`, go, `9D,9H`)
  gives pegging points dealer 7 / non-dealer 2, then show 8 + 7 + 14.
- Default match (seed 7, winning score 121, first legal action policy) ends on
  hand 13 with scores `[129, 114]`, winner seat 0, state hash
  `0x296677bfe52fee79`.

## Testing

```sh
cargo test -p ldlt-cribbage
cargo fmt -p ldlt-cribbage --check
cargo clippy -p ldlt-cribbage --all-targets -- -D warnings
cargo build -p ldlt-cribbage --target wasm32-unknown-unknown
```

## Limits

- Two-player standard Cribbage only; three- and four-player partnerships are
  out of scope.
- No muggins, skunks, or match play beyond the single `winning_score`
  threshold.
- After discards each player holds four cards, so pegging plays eight cards
  total (four per player); the two discarded cards per player are in the crib.
- The full remaining deck order (indices `13..52`) is not stored after the
  deal; only the starter is retained. Later hands take an explicit seed or
  permutation.
- `start_next_hand` requires the current hand to be complete and rotates the
  dealer.
- FNV-1a is for deterministic identity and replay checks, not cryptographic
  security.

## License

MIT — see [LICENSE](LICENSE).
