# Changelog

## 0.1.0 — 2026-12-23

- Initial clean-room deterministic `no_std` four-player Hearts engine.
- Added seeded dealing, explicit permutation and deck deals, rotating
  left/right/across/hold passing, legal play validation (follow suit,
  hearts-broken, first-trick point restrictions), trick resolution, shooting
  the moon, cumulative match scoring, and lowest-score match winners.
- Added fixed-capacity masked views, legal move lists, and deterministic
  FNV-1a state hashing.
