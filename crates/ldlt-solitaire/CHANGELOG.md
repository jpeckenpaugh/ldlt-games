# Changelog

## 0.1.0 — 2026-12-23

- Initial release of the deterministic, allocation-free, `no_std` Klondike
  solitaire state machine.
- Added seeded dealing (`Draw 1` and `Draw 3`), explicit draw/recycle rules,
  tableau, waste, and foundation moves, legal-action enumeration, win/status
  queries, and a documented FNV-1a state hash.
- Added golden deal/shuffle and state-hash tests, rule validation tests, and a
  scripted full-game win.
