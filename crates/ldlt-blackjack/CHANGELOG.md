# Changelog

## 0.1.0 — 2026-12-23

- Initial release of the deterministic `no_std` single-player Blackjack crate.
- Added seeded 1-to-8-deck fixed-capacity `Shoe` using `ldlt-cards` shuffling
  and `ldlt-rng::SplitMix64`.
- Added Blackjack `Game` state machine with `Hit`, `Stand`, `DoubleDown`, and
  `NextHand` actions, legal-action lists, and typed rejection reasons.
- Added soft/hard ace totals, natural blackjack handling, S17/H17 dealer rule,
  bust/win/loss/push settlement, and configurable double-down support.
- Added masked `PlayerView` exposing player cards and dealer upcard/counts
  without the hole card, seed, RNG state, or shoe order.
- Added FNV-1a 64 state hashing, fixed-capacity hands, and golden deal tests.
- Added deterministic cut-card and mid-hand reshuffle coverage.
