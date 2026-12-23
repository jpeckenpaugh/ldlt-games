# ldlt-blackjack rules and determinism

This document pins the exact behavior of `ldlt-blackjack` 0.1.0.

## Configuration

`GameConfig` is constructed with `GameConfig::new(seed)` and optional builder
methods:

- `seed: u64` — the initial `SplitMix64` seed.
- `decks: u8` — 1..=8 standard 52-card decks; default 1.
- `dealer_rule: DealerRule` — `StandsOnSoft17` (S17, default) or
  `HitsSoft17` (H17).
- `allow_double_down: bool` — default `true`.
- `cut_card: u16` — default 26; must be `<= decks * 52`.

`GameConfig::validate()` and `Game::new()` reject deck counts outside 1..=8
with `ConfigError::DecksOutOfRange` and cut cards above the shoe size with
`ConfigError::CutCardExceedsShoe`. Invalid configurations create no game and
consume no RNG.

## Shoe

A shoe holds `decks * 52` cards in a fixed `[Card; 416]` array. It is built by
concatenating `decks` copies of `ldlt_cards::Deck::standard()` in canonical
order and shuffling the live slice with `ldlt_cards::shuffle`:

```text
for i in (1..len).rev() {
    let j = rng.next_bounded((i as u64) + 1) as usize;
    cards.swap(i, j);
}
```

The top of the shoe is the end of the remaining slice; `draw()` removes the
last card. Shuffling an N-card shoe consumes N-1 accepted bounded draws from
the game's single RNG stream (plus any rejection-sampling draws).

### Cut card and reshuffle

Before each hand is dealt, if the shoe has fewer than `cut_card` cards
remaining **or** fewer than four cards (the initial deal size), the shoe is
rebuilt from all configured decks and reshuffled with the current RNG state.
The game increments `shoe_reshuffles` and reports `reshuffled: true` on the
`Event::NextHand`. The initial shuffle is not counted.

If a draw is needed and the shoe is empty at any point (possible when
`cut_card < 4` or during a long hand), the shoe is rebuilt and reshuffled on
the spot with the current RNG state. This behavior is deterministic.

## Hand values

Each card has a hard value: ace 1, two through nine pips, ten/jack/queen/king
10. `hand_value` sums hard values. If at least one ace is present and adding
10 keeps the total at or below 21, one ace counts as 11 and the result is
`soft`. At most one ace can count as 11 without busting.

Examples:

| Cards | Total | Soft |
| --- | --- | --- |
| `A, 6` | 17 | yes |
| `A, 6, 10` | 17 | no |
| `A, A` | 12 | yes |
| `A, A, 9` | 21 | yes |
| `A, A, 9, 5` | 16 | no |
| `A, A, A, 8` | 21 | yes |
| `A, A, A, A, 10` | 14 | no |
| `T, T, 2` | 22 | no (bust) |

A hand is a natural blackjack only when it has exactly two cards and total 21.
A three-card 21 is an ordinary 21.

## Deal, turn, and settlement

1. `Game::new` builds the RNG and shoe, then deals hand 1. Deal order from the
   top of the shoe: player card 1, dealer upcard, player card 2, dealer hole
   card.
2. Naturals are resolved immediately:
   - player natural only -> `PlayerBlackjack`, settled;
   - dealer natural only -> `DealerBlackjack`, settled;
   - both natural -> `Push`, settled;
   - neither -> `PlayerTurn`.
3. On `PlayerTurn`:
   - `Hit` draws one card. If the total exceeds 21, the hand settles as
     `DealerWin` and the dealer does not draw. If the total is exactly 21,
     the player automatically stands and the dealer resolves the hand. The
     event is `Event::Hit { card, hand_value, outcome }`, with `outcome: None`
     only when play continues.
   - `Stand` runs the dealer and settles the hand.
   - `DoubleDown` is allowed only when `allow_double_down` is true and the
     player still has two cards. It marks the hand doubled, draws exactly one
     card, then settles: a bust is `DealerWin` without dealer draws; otherwise
     the dealer resolves. The event is `Event::Double`.
4. Dealer play runs automatically:
   - draw while total < 17;
   - at total == 17, draw under H17 only when the total is soft;
   - stand otherwise (including all totals >= 18 and hard 17).
5. Non-bust settlement compares totals:
   - dealer bust -> `PlayerWin`;
   - player total > dealer total -> `PlayerWin`;
   - player total < dealer total -> `DealerWin`;
   - equal totals -> `Push`.
6. After settlement, `Status::Settled` and `Outcome` are set. The only legal
   action is `NextHand`. `start_next_hand()` and `new_hand()` are method
   aliases for `apply(Action::NextHand)`.

## Rejections

`Game::apply` returns `Err(Reject)` and leaves the game byte-for-byte
unchanged when:

- a player action (`Hit`, `Stand`, `DoubleDown`) arrives after settlement:
  `Reject::HandOver`;
- `NextHand` arrives before settlement: `Reject::HandInProgress`;
- `DoubleDown` arrives with `allow_double_down == false`:
  `Reject::DoubleDownNotAllowed`;
- `DoubleDown` arrives with other than two player cards:
  `Reject::CannotDouble`.

Checks are ordered: status first (`HandOver`), then configuration
(`DoubleDownNotAllowed`), then card count (`CannotDouble`).

## Full state and masked view

`Game` stores the configuration, RNG, shoe, player hand, dealer hand, status,
outcome, hand number, and shoe reshuffle count. It derives `Clone`,
`PartialEq`, and `Eq`; no ambient randomness or heap allocation is used.

`Game::masked_view()` (alias `player_view()`) returns `PlayerView` with only:

- `status`
- player's `Hand` (cards and doubled flag)
- dealer upcard
- dealer card count (including the hidden cards)
- shoe remaining count
- outcome
- legal actions

`PlayerView` has no fields or accessors for the dealer hole card, dealer hit
cards, seed, RNG state, or remaining shoe order. Its derived `Debug` prints
only those visible fields, and `Hand`/`Shoe` have custom `Debug`
implementations that print only live cards. The hole card is inspected
internally for natural resolution but stays masked in the view even after
settlement; showdown callers use the full `Game::dealer_hand()`.

## State hash

`Game::state_hash()` is FNV-1a 64 (offset basis `0xcbf29ce484222325`, prime
`0x100000001b3`) over these bytes in order:

1. ASCII tag `ldlt-blackjack|state|1`
2. `seed` as 8 little-endian bytes
3. decks (1 byte), dealer rule code (`0` S17, `1` H17), double-down flag (1 byte each)
4. `cut_card` as 2 little-endian bytes
5. status code (`0` PlayerTurn, `1` Settled)
6. outcome code (`0` none, then `1` PlayerBlackjack, `2` PlayerWin, `3` Push,
   `4` DealerWin, `5` DealerBlackjack)
7. hand number as 4 little-endian bytes
8. shoe reshuffle count as 4 little-endian bytes
9. player hand: length (1 byte), doubled flag (1 byte), each card index
10. dealer hand: length (1 byte), doubled flag (1 byte), each card index
11. RNG raw state as 8 little-endian bytes
12. remaining shoe length as 2 little-endian bytes, followed by each remaining
    card index from bottom to top (1 byte each)

All multi-byte integers are little-endian. The result is deterministic across
targets and covers every card, the shoe order, and RNG position.

## Out of scope

- Splitting, insurance, surrender, side bets, and multiple player hands.
- Bankroll, betting, and chip payouts (map `Outcome` in the caller).
- UI, input, and wasm bindings; the crate is a rules engine only.
