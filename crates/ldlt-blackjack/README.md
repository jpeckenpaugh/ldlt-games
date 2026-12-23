# ldlt-blackjack

Deterministic, `no_std` single-player Blackjack built on
[`ldlt-cards`](https://docs.rs/ldlt-cards) and
[`ldlt-rng`](https://docs.rs/ldlt-rng).

## What it is

- **Single player vs dealer Blackjack** with a seeded 1-to-8-deck shoe.
- **Deterministic.** The same configuration, seed, and action sequence always
  produce the same cards, outcomes, state, and 64-bit state hash.
- **`no_std`, zero allocation, zero dependencies** beyond path crates
  `ldlt-cards` and `ldlt-rng`.
- **`#![forbid(unsafe_code)]`.**
- **Fixed-capacity state.** The shoe holds up to 416 cards, each hand up to 32
  cards, and legal-action lists are fixed arrays.
- **Masked view.** `masked_view()` / `player_view()` exposes the player hand,
  dealer upcard, dealer card count, and shoe count without leaking the hole
  card, seed, RNG state, or remaining shoe order.
- **No ambient randomness.** Every shuffle uses one `ldlt_rng::SplitMix64`
  stream stored in the game state.

## Rules and defaults

| Rule | Behavior |
| --- | --- |
| Shoe | 1 to 8 standard 52-card decks (`MIN_DECKS..=MAX_DECKS`); default 1 |
| Shuffle | `ldlt_cards::shuffle` Fisher–Yates over the live shoe |
| Deal order | player, dealer upcard, player, dealer hole card |
| Totals | aces 1/11, best total not over 21; soft/hard reported |
| Naturals | two-card 21 settles immediately; dealer natural beats non-natural; both push |
| Dealer | stands on all 17s (S17) by default; `DealerRule::HitsSoft17` selects H17 |
| Player actions | `Hit`, `Stand`, `DoubleDown` (configurable, default allowed on two cards) |
| Hit to 21 | auto-stands and settles as an ordinary 21, not a natural |
| Bust | player bust loses immediately; dealer does not draw |
| Cut card | default 26 cards (or 4 minimum); reshuffle before a deal below threshold; empty shoe reshuffles on demand |
| Outcome | `PlayerBlackjack`, `PlayerWin`, `Push`, `DealerWin`, `DealerBlackjack` |
| Splitting | out of scope; always one player hand |
| Bankroll | out of scope; outcomes are named, not chip balances |

Full details and the exact state-hash encoding are in
[docs/BLACKJACK.md](docs/BLACKJACK.md).

## Install

```toml
[dependencies]
ldlt-blackjack = "0.1"
```

The library name is `ldlt_blackjack`.

## Quick start

```rust
use ldlt_blackjack::{Action, Event, Game, GameConfig, Outcome, Status};

let mut game = Game::new(GameConfig::new(0)).unwrap();
assert_eq!(game.status(), Status::PlayerTurn);
assert_eq!(game.player_hand().value().total, 15);
assert_eq!(game.dealer_upcard().index(), 12); // ace of clubs

// Seed 0, one deck, single-deck golden deal: JH 5H vs AC (7D hole).
let view = game.masked_view();
assert_eq!(view.dealer_card_count(), 2);
assert_eq!(view.dealer_hidden_count(), 1);
assert_eq!(view.shoe_remaining(), 48);

// Hit: the next card is 6S, making 21; the dealer's soft 18 stands.
let event = game.apply(Action::Hit).unwrap();
assert!(matches!(event, Event::Hit { hand_value, outcome: Some(Outcome::PlayerWin), .. } if hand_value.total == 21));
assert_eq!(game.status(), Status::Settled);

let next = game.start_next_hand().unwrap(); // or apply(Action::NextHand)
assert!(matches!(next, Event::NextHand { hand_number: 2, .. }));
```

## Determinism and masking

- `Game::state_hash()` is FNV-1a 64 over a canonical encoding of the complete
  state: configuration, status, outcome, counters, all player/dealer cards,
  doubled flags, RNG state, and the remaining shoe order.
- `Game` implements `Clone`, `PartialEq`, and `Eq`; a clone is a canonical
  snapshot round-trip.
- `Game::masked_view()` returns a `PlayerView` with no field, accessor, or
  `Debug` output containing the dealer hole card, seed, RNG state, or shoe
  order. The full state is available through `player_hand()`, `dealer_hand()`,
  `dealer_upcard()`, `dealer_hole_card()`, `shoe()`, and `rng_state()`.

## Golden vectors

- Single deck, seed `0`: player `[35, 29]` (`JH 5H`), dealer `[12, 18]`
  (`AC` upcard, `7D` hole), next draw `43` (`6S`); initial state hash
  `0xfc8b356727fd04d4`; after `Hit`, hash `0xee919c8313a29d85`.
- Two decks, seed `42`, cut card `26`: player `[9, 6]`, dealer `[19, 5]`,
  initial state hash `0x6732e82754e875dc`.

## Testing

```sh
cargo test -p ldlt-blackjack
cargo fmt --all --check
cargo clippy -p ldlt-blackjack --all-targets -- -D warnings
cargo build -p ldlt-blackjack --target wasm32-unknown-unknown
```

## Limits

- Single player hand; splitting and insurance are out of scope.
- No bankroll or betting; callers map `Outcome` values to their own payouts.
- The dealer hole card is inspected internally for natural-blackjack
  resolution at deal time, but it is never included in `PlayerView` or
  `LegalActions`.
- `GameConfig` allows 1..=8 decks and `cut_card <= decks * 52`; invalid
  configurations return `ConfigError` from `Game::new` or `validate`.
- The FNV-1a hash is for deterministic identity and replay checks, not
  cryptographic security.

## License

MIT — see [LICENSE](LICENSE).
