# Changelog

## 0.1.0 — 2026-12-23

- Initial clean-room deterministic `no_std` four-player partnership Spades
  engine.
- Added seeded 52-card dealing, explicit permutation and deck constructors,
  dealer rotation, and next-hand entry points.
- Added one-round bidding (`0..=13`, `0` as nil) with deterministic contract
  selection and tie-breaking.
- Added follow-suit, spade-breaking, spade-leading, and trick-resolution rules.
- Added partnership scoring with nil bids, bags, ten-bag penalties, and match
  completion with deterministic tie handling.
- Added fixed-capacity hands, move lists, bidding and trick histories.
- Added viewer-specific masked views and FNV-1a 64 state hashing.
- Added integration tests for dealing, bidding, play, scoring, masking,
  replay, rejection immutability, and legal-move ordering.
