# ldlt-poker

Deterministic, `no_std`, allocation-free **heads-up fixed-limit Texas
Hold'em** built on [`ldlt-cards`](https://docs.rs/ldlt-cards) and
[`ldlt-rng`](https://docs.rs/ldlt-rng).

## What it is

- **Heads-up Hold'em**: two seats, button alternates each hand, blinds,
  four betting streets (preflop, flop, turn, river).
- **Fixed-limit betting**: configurable small/big bets (default 1/2),
  configurable blinds (default 1/2), per-street bet-unit cap (default 4,
  counting the opening blind/bet as unit 1, so three raises above it).
- **Complete betting actions**: fold, check, call, bet, raise, plus next-hand
  control. Full raise increments required; short all-in calls allowed with
  immediate refund of uncalled excess; any matched all-in runs out the board.
- **Accurate chip accounting**: stacks, commitments, pot, uncalled-bet refunds
  on fold, split pots on ties, and match-over detection when a seat busts.
- **Standalone hand evaluator**: best five of seven cards (all 21 subsets),
  high card through straight flush, wheel `A-2-3-4-5`, kickers, split ties.
- **Deterministic**: seeded `SplitMix64` shuffle through `ldlt-cards`, burns
  before flop/turn/river, explicit deck-permutation entry for golden tests.
- **Masked views**: `masked_view(seat)` exposes the viewer's own hole cards,
  public board, stacks, pot, betting state, legal actions, and a redacted
  result. Opponent hole cards, seed, RNG state, burns, and deck order are
  never stored in the view.
- **Canonical state hash**: FNV-1a 64 over the full state including hidden
  cards and remaining deck.
- **`#![forbid(unsafe_code)]`**, `#![warn(missing_docs)]`, only path
  dependencies `ldlt-cards` and `ldlt-rng`.

## Install

```toml
[dependencies]
ldlt-poker = "0.1"
```

The library name is `ldlt_poker`.

## Quick start

```rust
use ldlt_poker::{Action, Config, Event, Game, Seat, Street};

let mut game = Game::new(Config::new(0)).unwrap();
assert_eq!(game.hand_number(), 1);
assert_eq!(game.button(), Seat::Zero); // button = small blind, acts first preflop
assert_eq!(game.stacks(), [199, 198]);
assert_eq!(game.pot(), 3);

// Preflop: button calls 1, big blind checks; flop is dealt with a burn.
assert!(matches!(
    game.apply(Action::Call).unwrap(),
    Event::Call { amount: 1, street_complete: false, .. }
));
assert!(matches!(
    game.apply(Action::Check).unwrap(),
    Event::Check { street_complete: true, .. }
));
assert_eq!(game.street(), Street::Flop);
assert_eq!(game.board().len(), 3);
assert_eq!(game.current_player(), Some(Seat::One)); // big blind acts first postflop

let view = game.masked_view(Seat::Zero);
assert_eq!(view.hole_cards(), game.hole_cards(Seat::Zero));
assert_eq!(view.opponent_hole_count, 2);
assert!(view.opponent_hole_cards().iter().all(|c| c.is_hidden()));
```

## Defaults and rules

| Rule | Behavior |
| --- | --- |
| Seats | `Seat::Zero`, `Seat::One`; seat 0 starts on the button |
| Starting stack | 200 each (must be at least the big blind) |
| Blinds | small 1 / big 2; button posts small blind and acts first preflop |
| Postflop order | non-button (big blind) acts first on flop, turn, river |
| Fixed-limit bets | small bet 1 preflop/flop, big bet 2 turn/river |
| Bet/raise increments | bet = street bet size; raise adds street bet size to current bet |
| Cap | `max_raises = 4` bet units per street, including opening blind/bet (e.g. one bet + three raises) |
| Legal actions | fold always; check if `to_call == 0`, else call; bet postflop with no bet; raise if full increment fits under cap and stack |
| Short stacks | short all-in call allowed; short bet/raise disallowed; excess opponent chips refunded immediately |
| All-in | matched all-in ends betting and runs out remaining streets with burns to showdown; facing all-in only fold/call |
| Fold | winner's uncalled current-street excess returned; matched pot awarded |
| Showdown | best 5 of 7; equal values split pot; odd chip (if it could exist) to non-button |
| Match end | one seat has 0 chips after a settled hand |
| Deal order | SB, BB, SB, BB; burn before flop (3 cards), turn (1), river (1); 12 cards consumed |
| Next hand | `start_next_hand(seed)` rotates button with explicit seed; `Action::NextHand` uses `hand_seed_for` |

### Note on the default stakes

Defaults are blinds 1/2 with fixed-limit bets 1/2 as documented above. Preflop
opens at the posted big blind (2) and each raise adds the small bet (1), so
preflop betting levels are 2, 3, 4, 5. Flop levels are 1, 2, 3, 4 and
turn/river levels are 2, 4, 6, 8. For a traditional structure where the big
blind equals the small bet, use
`Config::new(seed).with_blinds(small_bet, small_bet)`.

Full rules, accounting examples, evaluator spec, hash byte layout, and
limitations are in [docs/POKER.md](docs/POKER.md).

## Hand evaluation

```rust
use ldlt_cards::{Card, Rank, Suit};
use ldlt_poker::{best_five, HandCategory};

let board = [
    Card::new(Rank::Ace, Suit::Spades),
    Card::new(Rank::King, Suit::Spades),
    Card::new(Rank::Queen, Suit::Spades),
    Card::new(Rank::Jack, Suit::Spades),
    Card::new(Rank::Ten, Suit::Spades),
    Card::new(Rank::Two, Suit::Clubs),
    Card::new(Rank::Three, Suit::Diamonds),
];
let best = best_five(&board).unwrap();
assert_eq!(best.value.category(), HandCategory::StraightFlush);
assert_eq!(best.value.kickers(), [12, 0, 0, 0, 0]);
```

- Categories: `HighCard`, `OnePair`, `TwoPair`, `ThreeOfAKind`, `Straight`,
  `Flush`, `FullHouse`, `FourOfAKind`, `StraightFlush`.
- Wheel `A-2-3-4-5` is a five-high straight (and straight flush); no
  wrap-around straights.
- `HandValue` kickers are raw rank indices `Two = 0` .. `Ace = 12`, ordered
  most significant first with trailing zeros.
- `evaluate_five`, `evaluate_seven`, `evaluate`, `best_five` are
  allocation-free. `best_five` checks all 21 subsets of seven cards; equal
  values keep the first subset in ascending bitmask order.

## Determinism, replay, and hashing

- Seed 0, default config initial deal: seat 0 `JH 5H`, seat 1 `AC 7D`; flop
  `8H 5C AS`; turn `QS`; river `TS`; burns `6S 7H 8D`.
- Seed 42: seat 0 `JC TC`, seat 1 `QC KH`; flop `4C KC QD`; turn `KS`;
  river `6H`; burns `TH TD 7C`.
- State hashes: seed 0 initial `0x861c3984a147a7d6`; after seat 0 calls
  `0xab67e4fcf0b7b04f`; after seat 1 checks (flop dealt) `0x3d88a872b7d320c5`;
  after the seed-0 check-down showdown `0xd0704cd2e06099f7`; seed 42 initial
  `0x4961c6bf5d86011e`.
- `Game::from_deck(config, shuffled_deck(config.seed))` and
  `Game::from_permutation` reproduce `Game::new(config)` exactly, including
  `state_hash()`.
- `Game::state_hash()` is FNV-1a 64 over all state (configuration, hand/RNG
  seeds, button, streets, board, all hole cards, remaining deck, stacks,
  commitments, betting flags, result). Exact byte layout is in
  [docs/POKER.md](docs/POKER.md).

## Masked views

`MaskedView` contains the viewer's own hole cards, live board slots
(`[Option<Card>; 5]`), stacks, pot, commitments, betting state, current
player, legal actions, and a redacted `MaskedResult`. Opponent hole cards are
represented only by `opponent_hole_count` and `HoleCardView::Hidden`
sentinels; the opponent's cards and hand value, the seed, RNG state, burn
cards, and remaining deck are never present. This redaction applies even at
showdown; full revealed hands come only from the full `Game` and
`HandResult::showdown`.

## Public API summary

- Config: `Config`, `ConfigError`, `SetupError`, `DEFAULT_*` constants.
- Game: `Game`, `shuffled_deck`, `hand_seed_for`.
  - Construct: `new`, `from_deck`, `from_permutation`.
  - Advance: `apply`, `apply_as`, `start_next_hand`.
  - Query: `config`, `hand_number`, `hand_seed`/`seed`, `rng_state`, `button`,
    `small_blind_seat`, `big_blind_seat`, `blinds`, `small_blind`,
    `big_blind`, `small_bet`, `big_bet`, `max_raises`, `street`, `phase`,
    `is_hand_complete`/`is_complete`, `is_match_over`/`is_match_complete`,
    `match_winner`, `current_player`, `board`, `deck`, `remaining_deck`,
    `hole_cards`, `player`, `players`, `stack`, `stacks`, `committed`, `pot`,
    `current_bet`, `bet_size`, `bet_units`, `to_call`, `to_call_for`,
    `betting_state`, `legal_actions`, `hand_result`/`result`, `winner`,
    `winners`, `masked_view`, `state_hash`.
- Types: `Seat`, `Street`, `Phase`, `Action`, `LegalActions`, `BettingState`,
  `Reject`/`IllegalMove` alias, `Player`, `Showdown`, `ShowdownHand`,
  `HandResult`, `Event`.
- Views: `MaskedView`, `MaskedResult`, `HoleCardView`.
- Evaluator: `HandCategory`, `HandValue`, `BestFive`, `evaluate_five`,
  `evaluate_seven`, `evaluate`, `best_five`.
- Hash: `Fnv1a64`, `fnv1a64`, `FNV_OFFSET_BASIS`, `FNV_PRIME`,
  `STATE_HASH_VERSION`.

## Testing

```sh
cargo fmt -p ldlt-poker
cargo test -p ldlt-poker
cargo clippy -p ldlt-poker --all-targets -- -D warnings
cargo build -p ldlt-poker --target wasm32-unknown-unknown
```

The test suite covers evaluator categories/kickers/wheel/ties and brute-force
21-combination best-five checks, deal order and burns, preflop/postflop
order, blinds, checks/calls/bets/raises, raise cap counting, all-in run-outs,
short all-in call refunds, fold refunds, split pots, match-over rejections,
masked-view redaction, deterministic replay, state-hash golden vectors, and a
deterministic bot simulation that asserts chip conservation across many hands.

## Limitations

- Heads-up only: no multi-way pots, side pots, or split-pot side chips. The
  odd-chip rule is implemented and unit-tested but unreachable with equal
  starting stacks and matched heads-up contributions.
- Short opening bets and short raises are disallowed; a short stack may only
  call all-in for less (or check/fold).
- No bankroll, tournament logic, UI, or serialization; state hash and accessors
  are for replay/diagnostics.
- FNV-1a 64 is not cryptographic and the seeded SplitMix64 shuffle is not
  suitable for real-money or adversarial randomness.

## License

MIT — see [LICENSE](LICENSE).
