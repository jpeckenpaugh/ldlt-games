# Card and deck contract

## Encoding

| Suit | Index | Color |
| --- | --- | --- |
| Clubs | 0 | Black |
| Diamonds | 1 | Red |
| Hearts | 2 | Red |
| Spades | 3 | Black |

| Rank | Two | Three | Four | Five | Six | Seven | Eight | Nine | Ten | Jack | Queen | King | Ace |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |

`Card::index() = suit.index() * 13 + rank.index()`, so cards occupy `0..52`.
`Card::from_index(i)` returns `None` for `i >= 52`.

Derived `Ord` on `Card` compares this byte, i.e. clubs two through ace, then
diamonds, hearts, and spades. It does not encode game-specific orders such as
euchre bowers or poker straights.

## CardSet

`CardSet` wraps a `u64`. Bit `i` is set iff `Card::from_index(i)` is in the
set. Bits 52 through 63 are always clear; `from_bits` masks them away.

- `union` = bitwise OR
- `intersection` = bitwise AND
- `difference` = `self & !other`
- `complement` = `!self & ((1 << 52) - 1)`

Iteration extracts the lowest set bit (`trailing_zeros`, then `bits &= bits - 1`)
and yields cards in ascending index order. Reverse iteration extracts the
highest set bit.

## Deck

`Deck` holds `cards: [Card; 52]` and `len: u8`. Only `cards[..len]` is live;
unused slots are reset to a fixed placeholder so equality compares live
contents. The live prefix is ordered bottom to top. `draw` pops the last live
card. `remove` finds the first live match and shifts the remaining tail left,
preserving order.

- `Deck::standard()`: all 52 cards in ascending card index order.
- `Deck::euchre()`: ranks nine through ace in each suit, ascending index order,
  24 cards total.
- `Deck::from_cards(&[Card])`: preserves input order, rejects more than 52 cards
  with `DeckError::TooManyCards { count }`, rejects duplicates with
  `DeckError::DuplicateCard(card)`.

## Shuffle

```rust
for i in (1..cards.len()).rev() {
    let j = rng.next_bounded((i as u64) + 1) as usize;
    cards.swap(i, j);
}
```

Descending Fisher–Yates: `i` runs from `len - 1` down to `1`; each step draws
`j` uniformly from `0..=i` using `SplitMix64::next_bounded`. Length 0 and 1
make no draws. A standard deck consumes 51 draws; a euchre deck consumes 23.

## Golden vectors

All indices are `Card::index()` values.

Standard deck (ascending 0..52), seed `0`:

```text
first 8: 46 36 8 40 14 24 44 9
last 8:  51 3 32 43 18 29 12 35
first 5 draws: 35 12 29 18 43
rng state after shuffle: 850D3FF45BD6B82F
```

Standard deck, seed `42`:

```text
first 8: 6 28 12 39 40 0 26 25
last 8:  23 11 2 34 37 8 10 9
rng state after shuffle: 850D3FF45BD6B859
```

Euchre deck (clubs, diamonds, hearts, spades; nine through ace), seed `42`:

```text
first 8: 48 22 38 7 21 46 37 51
last 8:  47 8 10 24 23 50 9 34
rng state after shuffle: 36FBEFAA6FB1260D
```
