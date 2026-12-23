# ldlt-solitaire

Deterministic, `no_std`, allocation-free **Klondike solitaire** state machine.

## What it is

- **Seeded dealing.** `Config::new(seed, DrawMode::One | DrawMode::Three)`
  shuffles a standard 52-card `ldlt_cards::Deck` with `ldlt_rng::SplitMix64`
  and deals seven tableau columns, four empty foundations, and a 24-card
  stock.
- **Explicit rules.** Face-up/face-down tableau state, alternating-color
  descending tableau builds, king-only empty columns, ace-up foundation
  builds, single-card waste moves, and top runs moved by `count`.
- **Deterministic state machine.** One mutator, `Game::apply(Action)`, returns
  an `Event` or a descriptive `Reject` and never changes state on rejection.
- **Complete action API.** `Action::Draw`, `Action::Recycle`, and
  `Action::Move { from, to, count }` over `PileRef::{Stock, Waste,
  Foundation(Suit), Tableau(u8)}`. `legal_actions()` returns a fixed-capacity
  `ActionList`.
- **Views for UI and tests.** `stock()`, `waste()`, `waste_top()`,
  `tableau(column)`, `tableau_top(column)`, `foundation(suit)`,
  `foundations()`, `remaining()`, `is_won()`, `status()`, and `state_hash()`.
- **Replay helpers.** `Game::new(config)` is the seeded deal;
  `Game::from_permutation(config, &cards)` and `Game::from_deck(config, deck)`
  accept an explicit bottom-to-top deck for replays and golden tests.
- **No heap, no ambient randomness, `#![forbid(unsafe_code)]`.** The only
  dependencies are the workspace path crates `ldlt-cards` and `ldlt-rng`.

## Install

```toml
[dependencies]
ldlt-solitaire = "0.1"
```

The library name is `ldlt_solitaire`.

## Quick start

```rust
use ldlt_solitaire::{Action, Config, DrawMode, Game, PileRef, Suit};

let mut game = Game::new(Config::new(42, DrawMode::Three));
assert_eq!(game.stock_len(), 24);
assert_eq!(game.waste_len(), 0);
assert_eq!(game.remaining(), 52);

game.apply(Action::Draw).unwrap(); // draws up to 3 cards to the waste
assert_eq!(game.stock_len(), 21);
assert_eq!(game.waste_len(), 3);

let legal = game.legal_actions();
for action in &legal {
    println!("{action:?}");
}

// Example foundation move:
let _ = game.apply(Action::Move {
    from: PileRef::Waste,
    to: PileRef::Foundation(Suit::Clubs),
    count: 1,
});
```

Run the example:

```sh
cargo run -p ldlt-solitaire --example quickstart
```

## Rules

- **Tableau:** seven columns; column `i` starts with `i + 1` cards, all but
  the top face-down. Build downward in alternating colors
  (`K, Q, ..., 2, A`); only a king may move to an empty column. A face-up top
  run of any length that is internally descending and alternating may move
  as a unit (`count` is the number of top cards). Exposing a face-down card
  flips it face-up automatically.
- **Foundations:** one per suit, building `A, 2, 3, ..., K`. Only the top
  waste card or a tableau top card may move to a foundation. Foundation top
  cards may move back to tableau columns.
- **Waste:** only its top card may move to a tableau or foundation.
- **Stock:** `Action::Draw` moves one card (`DrawMode::One`) or up to three
  cards (`DrawMode::Three`), stopping early if fewer than three remain. The
  last card drawn is the playable waste top.
- **Recycling:** explicit `Action::Recycle`, legal only when the stock is
  empty and the waste is non-empty. Waste is reversed into the stock so the
  next pass repeats the draw order. **Recycling is unlimited** (no score or
  pass limit), matching common Klondike rules. There is no automatic recycle
  on draw.
- **Win:** all 52 cards on the foundations (each foundation holds 13 cards).
  After a win, every action is rejected with `Reject::GameOver` and
  `legal_actions()` is empty.

## Determinism

`Game::new(config)` shuffles `Deck::standard()` with
`Deck::shuffle(&mut SplitMix64::new(config.seed))` (descending Fisher–Yates,
51 bounded draws). It then deals top-first from the shuffled deck: for each
column `0..7` in order, draw `column + 1` cards; the last drawn card of each
column is its face-up top. The remaining 24 cards become the stock in the same
bottom-to-top order, so its top is the last remaining deck card.

Golden vectors (`Card::index()` values, bottom-to-top within a pile):

- Seed `0`, `Draw 1`: hash `0xE264835FB8F29391`; tableau
  `[35u]`, `[12d,29u]`, `[18d,43d,32u]`, `[3d,51d,31d,49u]`,
  `[19d,47d,45d,39d,25u]`, `[2d,21d,27d,16d,41d,23u]`,
  `[11d,48d,37d,13d,20d,33d,17u]`; stock
  `[46,36,8,40,14,24,44,9,15,0,10,6,34,7,50,38,30,1,28,4,26,5,42,22]`.
- Seed `42`, `Draw 3`: hash `0x31AF578EF5CB5EBB`; tableau
  `[9u]`, `[10d,8u]`, `[37d,34d,2u]`, `[11d,23d,21d,50u]`,
  `[5d,30d,38d,47d,24u]`, `[20d,41d,45d,44d,3d,49u]`,
  `[35d,15d,29d,48d,51d,32d,16u]`; stock
  `[6,28,12,39,40,0,26,25,22,4,46,36,27,42,31,17,14,43,18,13,19,1,33,7]`.

## State hash

`Game::state_hash()` is FNV-1a 64 over, in order: seed little-endian bytes,
draw count byte, each tableau column length and `(card index, face-up)` bytes
bottom-to-top, stock length and indices, waste length and indices, then each
foundation (canonical suit order `Clubs, Diamonds, Hearts, Spades`) length and
indices. Hidden face-down cards are included.

## Test

```sh
cargo fmt --all
cargo test -p ldlt-solitaire
cargo clippy -p ldlt-solitaire --all-targets -- -D warnings
cargo build -p ldlt-solitaire --target wasm32-unknown-unknown
```

## License

MIT — see [LICENSE](LICENSE).
