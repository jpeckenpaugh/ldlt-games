# Changelog

## 0.1.0 — 2026-12-23

- Initial release of the deterministic `no_std` dice crate.
- Added `Die` with `d6`/`d20` constructors and unbiased rolling.
- Added `Dice` pools of up to 16 dice with rejection of invalid constructs.
- Added fixed-capacity `Rolls` results with slice, iterator, index, and sums.
- Added `ScriptedRolls` for deterministic replay and face verification.
- Added golden tests for d6 and d20 pools.
