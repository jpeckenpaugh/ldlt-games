# ldlt-spades

Deterministic, allocation-free (`no_std`) four-player partnership Spades rules
and match state machine, built on [`ldlt-cards`](https://docs.rs/ldlt-cards) and
[`ldlt-rng`](https://docs.rs/ldlt-rng).

## Features

- Four seats `0..=3` clockwise; teams `{0, 2}` and `{1, 3}`
- Standard 52-card deck, 13 cards per seat, canonical sorted hands
- Seeded deterministic Fisher–Yates dealing with `ldlt_cards::Deck::shuffle`
  and `ldlt_rng::SplitMix64`
- Dealer rotation, next-hand entry points, and explicit deck/permutation
  constructors for golden tests
- Single-round bidding `0..=13` (`0` is nil, optionally disabled) with
  deterministic partnership contract selection and documented tie-breaking
- Permanent spades trump, follow-suit, spade-breaking and spade-leading rules,
  trick resolution, and trick history
- Partnership scoring with made/set contracts, overtricks, bags, ten-bag
  penalties, nil success/failure, and match-end handling (win or draw)
- Fixed-capacity hands, move lists, bidding history, and trick history
- Viewer-specific `MaskedView` redaction (own hand + public state only; no
  seed, deck order, or hidden card identities)
- Deterministic FNV-1a 64 `state_hash()` over the complete canonical state

## Rules and conventions

| Rule | Behavior |
| --- | --- |
| Seats and teams | `0..=3` clockwise; `{0, 2}` vs `{1, 3}` |
| Deal | 52 cards, 13 each, sorted canonically per hand |
| Dealer | `Config::dealer`, default seat `0`; rotates clockwise each hand |
| Bidding | Four bids in order left of dealer; `0..=13`, `0` is nil |
| Contract | Higher partnership bid total; tie goes to the team whose running total first reached the tied final total (all-zero tie goes to the team left of the dealer) |
| Lead | Left of dealer leads first; cannot lead a spade until broken unless holding only spades |
| Follow suit | Must follow the led suit if possible; void players may play any card |
| Spades | Broken as soon as any spade is played; permanent trump |
| Trick winner | Highest spade if any, otherwise highest card of the led suit |
| Regular score | `+10 * bid` and one bag per overtrick when made; `-10 * bid` when set |
| Nil | `+100` for zero tricks, `-100` for one or more; nil tricks never count toward the regular contract or bags |
| Bags | Accumulate per team; each 10 deducts 100 points and removes 10 bags |
| Match end | Default winning score `500`; higher score wins if both reach it, equal scores are a draw |
| Out of scope | Blind nil, 10-for-200 bonus, AI, UI, and network play |

Full rules and hashing notes are in [docs/SPADES.md](docs/SPADES.md).

## Example

```rust
use ldlt_spades::{Action, Config, Game, Phase, Seat};

let mut game = Game::new(Config::new(42));
assert_eq!(game.phase(), Phase::Bidding);
assert_eq!(game.current_player(), Some(Seat::One));

game.apply(Action::Bid(3)).unwrap();
assert_eq!(game.current_player(), Some(Seat::Two));

// Masked views expose only the viewer's own hand and public table state.
let view = game.masked_view(Seat::Zero);
assert_eq!(view.hand_counts, [13, 13, 13, 13]);
assert_eq!(view.legal_moves.len(), 0); // seat 0 is not on turn yet
```

## Determinism

`shuffled_permutation(seed)` starts from `Deck::standard()` in canonical order,
shuffles it in place with `SplitMix64::new(seed)`, and returns the 52-card
order. Card `i` is dealt to seat `i % 4`, and each hand is sorted canonically.

`Game::from_permutation`, `Game::from_deck`, `Game::deal_with_permutation`,
`Game::deal_with_deck`, and `Game::start_next_hand_with_permutation` accept
explicit decks or permutations for scripted conformance tests.

## Testing

```sh
cargo test -p ldlt-spades
cargo clippy -p ldlt-spades --all-targets -- -D warnings
cargo build -p ldlt-spades --target wasm32-unknown-unknown
```

Normal builds are `no_std`; tests use `std` only for the harness.

## License

MIT — see [LICENSE](LICENSE).
