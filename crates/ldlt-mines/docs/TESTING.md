# Testing

## Fast default suite

```sh
cargo test
```

Covers:

- deterministic board creation and bomb clamping
- safe first reveal
- reveal/flag validity
- cascade behavior
- strikes and terminal states
- win detection
- observation encoding
- action-mask encoding
- repeated-run determinism
- property tests over random action sequences

## Goldens

`tests/goldens.rs` pins known boards, cascade traces, and exact tensor values.
The golden fixtures use `from_mine_mask` so a failure names an exact layout, not
a seed to hunt down.

## Exhaustive tiers

The larger families are marked `#[ignore]` so the fast loop stays fast:

```sh
cargo test --release -- --ignored
```

CI runs both tiers. The exhaustive tier includes:

- all 1-bomb layouts
- all 2-bomb layouts
- the full 3-bomb shielded grid
- full 4-, 5-, and 6-bomb enumeration in release

## No browser dependency

The published crate is the engine only. Browser harnesses, ONNX policies, and
Wasm adapters live outside this repository.
