# ldlt-rng

A deterministic, `no_std` SplitMix64 pseudo-random number generator with
unbiased bounded sampling.

## What it is

- **SplitMix64.** State plus the golden-ratio increment
  `0x9E37_79B9_7F4A_7C15`, mixed with the standard two-multiplier finalizer.
  Matches the generator used in `ldlt-color-cube`.
- **Unbiased `next_bounded`.** Rejection sampling with threshold
  `2^64 mod bound`; no modulo bias, no floating point.
- **`no_std`, zero dependencies, allocation-free.**
- **`#![forbid(unsafe_code)]`.**
- **Stable contract.** The output stream and bounded-sampling draw count are
  covered by golden tests.

## Install

```toml
[dependencies]
ldlt-rng = "0.1"
```

The library name is `ldlt_rng`.

## Quick start

```rust
use ldlt_rng::SplitMix64;

let mut rng = SplitMix64::new(0);
assert_eq!(rng.next_u64(), 0xE220_A839_7B1D_CDAF);
assert_eq!(rng.next_bounded(6), 1); // value in 0..6
assert_eq!(rng.next_bounded(1), 0); // does not consume a draw
```

Checkpoint and restore a stream:

```rust
use ldlt_rng::SplitMix64;

let mut rng = SplitMix64::new(42);
let _ = rng.next_u64();
let saved = rng.state();
let mut restored = SplitMix64::from_state(saved);
assert_eq!(rng.next_u64(), restored.next_u64());
```

## API

- `SplitMix64::new(seed: u64) -> Self` (const)
- `SplitMix64::from_state(state: u64) -> Self` (const)
- `state(&self) -> u64`, `set_state(&mut self, state: u64)`, `skip(&mut self, steps: u64)`
- `next_u64(&mut self) -> u64`
- `next_bounded(&mut self, bound: u64) -> u64` — panics when `bound == 0`

Constants: `GAMMA`, `MUL_A`, `MUL_B`.

## Test

```sh
cargo test -p ldlt-rng
cargo fmt --check
cargo clippy -p ldlt-rng --all-targets -- -D warnings
```

## License

MIT — see [LICENSE](LICENSE).
