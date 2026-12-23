# ldlt-cards

Deterministic, `no_std` playing-card primitives, 52-bit card sets, and
fixed-capacity decks with seeded Fisher–Yates shuffling.

## What it is

- **Compact cards.** `Suit`, `Rank`, `Color`, and a one-byte `Card` indexed as
  `suit * 13 + rank` in `0..52`.
- **`CardSet`.** A `u64` bitset for hands and remaining-card tracking, with
  set algebra, a 52-card complement, and an allocation-free iterator.
- **`Deck`.** Fixed capacity of 52, no heap allocation, standard (52-card) and
  euchre (24-card) constructors, top/end drawing, ordered removal, and
  deterministic shuffling.
- **Canonical ordering only.** Card comparison follows encoding order. Euchre
  bowers and poker straight rules are left to the games that use the crate.
- **`no_std`, zero allocation, `#![forbid(unsafe_code)]`.**
- **Deterministic shuffle.** Fisher–Yates driven by
  [`ldlt-rng`](https://docs.rs/ldlt-rng) `SplitMix64::next_bounded`, with
  golden tests for seeds and decks.

## Install

```toml
[dependencies]
ldlt-cards = "0.1"
```

The library name is `ldlt_cards`.

## Quick start

```rust
use ldlt_cards::{Card, CardSet, Deck, Rank, Suit};
use ldlt_rng::SplitMix64;

let ace_spades = Card::new(Rank::Ace, Suit::Spades);
assert_eq!(ace_spades.index(), 51);

let mut deck = Deck::standard();
assert_eq!(deck.len(), 52);
deck.shuffle(&mut SplitMix64::new(0));
let card = deck.draw().unwrap(); // top/end card

let mut hand = CardSet::empty();
hand.insert(card);
assert_eq!(hand.len(), 1);
```

## Encoding and ordering

```text
suit index: Clubs=0, Diamonds=1, Hearts=2, Spades=3
rank index: Two=0, Three=1, ..., Ten=8, Jack=9, Queen=10, King=11, Ace=12
card index: suit * 13 + rank
```

`CardSet` bit `n` corresponds to `Card::from_index(n)`. `CardSet::complement`
returns the missing cards within all 52 cards; bits above bit 51 are never
set.

`Deck` stores remaining cards bottom-to-top in `cards()`. `draw()` removes the
last element (the top/end card). `remove(card)` removes the first matching
card and preserves the order of the rest. `Deck::standard()` is in ascending
card index order, so the ace of spades starts on top; `Deck::euchre()` has the
24 cards of ranks nine through ace in ascending card index order.

## Shuffle contract

`shuffle(cards, rng)` (and `Deck::shuffle`) runs:

```rust
for i in (1..cards.len()).rev() {
    let j = rng.next_bounded((i as u64) + 1) as usize;
    cards.swap(i, j);
}
```

Slices of length 0 or 1 consume no draws. Standard 52-card decks consume 51
draws; euchre decks consume 23.

Golden vectors (`Card::index()` values):

- Standard deck, seed `0`: first eight `[46, 36, 8, 40, 14, 24, 44, 9]`,
  last eight `[51, 3, 32, 43, 18, 29, 12, 35]`; first five draws
  `[35, 12, 29, 18, 43]`.
- Standard deck, seed `42`: first eight `[6, 28, 12, 39, 40, 0, 26, 25]`,
  last eight `[23, 11, 2, 34, 37, 8, 10, 9]`.
- Euchre deck, seed `42`: first eight `[48, 22, 38, 7, 21, 46, 37, 51]`,
  last eight `[47, 8, 10, 24, 23, 50, 9, 34]`.

## Test

```sh
cargo test -p ldlt-cards
cargo fmt --check
cargo clippy -p ldlt-cards --all-targets -- -D warnings
```

## License

MIT — see [LICENSE](LICENSE).
