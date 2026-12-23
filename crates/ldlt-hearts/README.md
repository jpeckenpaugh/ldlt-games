# ldlt-hearts

Deterministic, allocation-free (`no_std`) four-player Hearts rules and match
state machine, built on `ldlt-cards` and `ldlt-rng`.

## Features

- Standard 52-card deck, 13 cards to each of four seats, fixed-capacity hands
- Seeded dealing with `SplitMix64` and `ldlt_cards::Deck::shuffle`, plus
  explicit permutation and deck entry points for conformance tests
- Phases: `Passing`, `Playing`, `HandComplete` (match-over is a derived flag)
- Standard passing rotation: Left, Right, Across, Hold by hand number,
  configurable first direction, or passing disabled entirely
- Rules: follow suit, hearts cannot be led until broken (unless holding only
  hearts), first-trick hearts/Q♠ restrictions, Q♠ worth 13, each heart worth 1
- Scoring: standard shoot-the-moon (shooter 0, each opponent +26), optional
  shooter-plus-26 variant, cumulative match score to 100 by default
- Lowest cumulative score wins; ties are broken deterministically by lowest
  seat index
- Fixed-capacity `MoveList` in documented canonical order
- Viewer-specific `MaskedView`: own hand and public state only, no hidden card
  identities, other pass selections, seed, or RNG state
- Deterministic FNV-1a 64-bit `state_hash()` over the complete canonical state

## Example

```rust
use ldlt_hearts::{Action, Config, Game, Phase, Seat};

let mut game = Game::new(Config::new(42));
assert_eq!(game.phase(), Phase::Passing);
assert_eq!(game.current_player(), Some(Seat::One));

let hand = *game.hand(Seat::One);
let pass = [hand.as_slice()[0], hand.as_slice()[1], hand.as_slice()[2]];
game.apply(Action::Pass(pass)).unwrap();
assert_eq!(game.current_player(), Some(Seat::Two));
```

## Deterministic dealing

`shuffled_permutation(seed)` starts with `ldlt_cards::Deck::standard()` in
ascending canonical order, shuffles it in place with `Deck::shuffle` using
`SplitMix64::new(seed)`, and returns the resulting 52-card order. Card `i` in
that permutation is dealt to seat `i % 4` (13 rounds of seats `0, 1, 2, 3`),
then each hand is sorted in canonical card order.

`Game::new_with_permutation` (alias `Game::from_permutation`),
`Game::from_deck`, and `Game::deal_with_permutation` accept explicit deal
orders in the same format. See [docs/HEARTS.md](docs/HEARTS.md) for the full
rules, error precedence, and hash encoding.

## Test

```sh
cargo test -p ldlt-hearts
cargo clippy -p ldlt-hearts --all-targets -- -D warnings
cargo build -p ldlt-hearts --target wasm32-unknown-unknown
```

Normal builds are `no_std`; tests use `std` only for the harness.

## License

MIT — see [LICENSE](LICENSE).
