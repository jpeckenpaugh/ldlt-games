# Changelog

## 0.1.0 — 2026-12-23

- Initial clean-room deterministic `no_std` two-player standard Cribbage engine.
- Added seeded and permutation deals, alternating dealer, discard/crib phase,
  pegging with explicit `Go` actions, heels, step-by-step show counting,
  match scoring to a configurable winning score, masked views, and FNV-1a
  state hashing.
- Added public `score_hand` / `score_crib` scoring with per-component results
  and golden scoring vectors including the 29 hand and 28 hand.
