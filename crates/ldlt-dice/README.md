# ldlt-dice

Deterministic, `no_std` dice, fixed-capacity roll results, and scripted replay
built on [`ldlt-rng`](https://docs.rs/ldlt-rng).

## What it is

- **`Die`**: one die with `sides >= 2`, including `d6()` and `d20()`
  constructors.
- **`Dice`**: a pool of 1 to 16 identical dice, constructed with
  `Dice::new(count, sides)`. Oversized pools are rejected, never truncated.
- **`Rolls`**: a stack-allocated result with slice access, iteration,
  indexing, `get`, `sum`, and `total`.
- **`ScriptedRolls`**: a fixed-capacity replay source for tests, with optional
  face verification against a side count.
- **`no_std`, zero allocation, zero dependencies beyond `ldlt-rng`.**
- **`#![forbid(unsafe_code)]`.**
- **Unbiased sampling**: every face is
  `SplitMix64::next_bounded(sides as u64) + 1`.
- **Deterministic.** The same seed and call order produce the same faces.

## Install

```toml
[dependencies]
ldlt-dice = "0.1"
```

The library name is `ldlt_dice`.

## Quick start

```rust
use ldlt_dice::Dice;
use ldlt_rng::SplitMix64;

let mut pool = Dice::new(5, 6).unwrap(); // 5d6
let rolls = pool.roll(&mut SplitMix64::new(0));
assert_eq!(rolls.as_slice(), &[2, 1, 2, 5, 2]);
assert_eq!(rolls.sum(), 12);
assert_eq!(rolls[0], 2);
```

Single dice:

```rust
use ldlt_dice::Die;
use ldlt_rng::SplitMix64;

let mut rng = SplitMix64::new(0);
assert_eq!(Die::d6().roll(&mut rng), 2);
```

Scripted replay:

```rust
use ldlt_dice::ScriptedRolls;

let mut script = ScriptedRolls::from_slice(&[2, 1, 2, 5, 2]).unwrap();
assert_eq!(script.roll(6), Some(2));
assert_eq!(script.roll(6), Some(1));
assert_eq!(script.remaining(), 3);
```

## Limits

- `MIN_SIDES = 2`, and sides are a `u8` (at most 255).
- `MAX_DICE = 16`; `Dice::new(count, sides)` returns `None` when `count == 0`,
  `count > 16`, or `sides < 2`.
- `MAX_SCRIPTED_ROLLS = 256`; `ScriptedRolls::from_slice` returns `None` for
  longer slices.
- `ScriptedRolls::roll(sides)` returns `None` without advancing when the next
  entry is `0`, is greater than `sides`, or when `sides < 2`.

## Test

```sh
cargo test -p ldlt-dice
cargo fmt --check
cargo clippy -p ldlt-dice --all-targets -- -D warnings
```

## License

MIT — see [LICENSE](LICENSE).
