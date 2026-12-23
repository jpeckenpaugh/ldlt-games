# Changelog

## 0.1.0 — 2026-12-23

- Initial release of the deterministic `no_std` playing-card primitives.
- Added `Suit`, `Rank`, `Color`, and compact `Card` encoding.
- Added the 52-bit `CardSet` with set algebra and allocation-free iteration.
- Added fixed-capacity `Deck` with standard and euchre constructors.
- Added seeded Fisher–Yates `shuffle` with golden test vectors.
