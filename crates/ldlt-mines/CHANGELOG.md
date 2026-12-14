# Changelog

## 0.1.0 — 2026-12-12

- Extracted the deterministic 8×8 Minesweeper engine from the `mines-sm`
  showcase repository into a standalone crate.
- Renamed the package to `ldlt-mines` and the library to `ldlt_mines`.
- Kept the zero-dependency `no_std` engine, exhaustive test tiers, golden
  traces, and `from_mine_mask` fixtures.
- Removed the browser harness, ONNX policy checkpoints, and Wasm adapter from
  the published crate.
