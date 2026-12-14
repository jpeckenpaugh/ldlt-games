# Changelog

## 0.1.3 — 2026-12-14

- Repository moved to https://github.com/jpeckenpaugh/ldlt-games.
- No API or behavior changes; this release updates crates.io metadata.

## 0.1.0 — 2026-12-12

- Extracted the deterministic chess state machine and minimax search from the
  `wasm-fb` appliance into a standalone crate.
- Renamed the package to `ldlt-chess` and the library to `ldlt_chess`.
- Removed framebuffer, input, menu, and match-broker concerns.
- Added a starting-position perft regression suite.
