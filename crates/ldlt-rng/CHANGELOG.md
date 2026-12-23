# Changelog

## 0.1.0 — 2026-12-23

- Initial release of the deterministic `no_std` SplitMix64 generator.
- Added unbiased `next_bounded` via threshold rejection sampling.
- Added state checkpointing (`state`, `from_state`, `set_state`) and `skip`.
- Added golden tests for raw and bounded outputs.
