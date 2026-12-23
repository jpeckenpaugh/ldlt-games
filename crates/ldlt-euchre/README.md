# ldlt-euchre

Deterministic, allocation-free (`no_std`) four-seat partnership Euchre rules and
match state machine, built on `ldlt-cards` and `ldlt-rng`.

## Features

- 24-card Euchre deck, fixed-capacity hands, bounded bidding and trick histories
- Phases: `OrderUp`, `CallTrump`, `DealerDiscard`, `Playing`, `HandComplete`
- Stick-the-dealer, passed-out hands, dealer discard/buried cards, bower and
  follow-suit rules, trick resolution, and standard scoring (normal, march,
  euchred)
- Seeded deterministic deals with explicit deck-permutation entry points for
  conformance tests
- Legal move lists in documented canonical order
- Viewer-specific `MaskedView` redaction (own hand + public state only; no
  hidden card identities, seed, or RNG state)
- Deterministic FNV-1a 64-bit `state_hash()` over the complete canonical state

## Deterministic dealing

`shuffled_permutation(seed)` takes `Deck::euchre()` in canonical ascending
order, shuffles it with `Deck::shuffle` using `SplitMix64::new(seed)`
(descending Fisher-Yates), and returns the resulting 24-card order:

- card `i` in `0..20` is dealt to seat `i % 4` (five rounds of `0,1,2,3`),
  then each hand is sorted in canonical card order;
- index `20` is the upcard;
- indices `21..24` are the three buried cards.

`Game::new_with_permutation` and `Game::deal_with_permutation` accept an
explicit permutation in the same format.

## Example

```rust
use ldlt_euchre::{Action, Config, Game, Phase, Seat};

let mut game = Game::new(Config::new(42));
assert_eq!(game.phase(), Phase::OrderUp);
assert_eq!(game.current_player(), Some(Seat::One));
game.apply(Action::OrderUp).unwrap();
assert_eq!(game.phase(), Phase::DealerDiscard);
assert_eq!(game.hand(Seat::Zero).len(), 6);
```

Normal builds are `no_std`; tests use `std` only for the harness.

## License

MIT — see [LICENSE](LICENSE).
