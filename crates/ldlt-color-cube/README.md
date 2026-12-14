# ldlt-color-cube

A deterministic, allocation-free **3×3×3 colour-cube** state machine.

It stores the cube at the cubie level, converts losslessly to and from the 54
facelets, and implements the 18 face turns. Seeded scrambles, Singmaster
notation, validity checks, and reinforcement-learning observation/action masks
are included. Solvers live in a separate crate.

## Install

```toml
[dependencies]
ldlt-color-cube = "0.1"
```

The library name is `ldlt_color_cube`.

## Quick start

```rust
use ldlt_color_cube::{Cube, Move, N_FACELETS};

let mut cube = Cube::SOLVED;
cube.apply(Move::ALL[0]);
cube.apply(Move::ALL[0].inverse());
assert!(cube.is_solved());

let facelets = cube.facelets();
assert_eq!(facelets.len(), N_FACELETS);
assert_eq!(Cube::from_facelets(&facelets).unwrap(), cube);
```

Seeded construction and RL surfaces:

```rust
use ldlt_color_cube::{Cube, N_MOVES, N_OBSERVATIONS};

let (cube, scramble) = Cube::from_scramble(42, 25);
assert!(!scramble.is_empty());

let mut observation = [0.0f32; N_OBSERVATIONS];
cube.write_observation(&mut observation);

let mut mask = [0.0f32; N_MOVES];
cube.write_canonical_mask(None, &mut mask);
```

## Surface

- 18 face turns, face-major action order.
- `Cube::from_seed` for the frozen uniform-state contract.
- `Cube::from_scramble` for pruned demo scrambles.
- Facelet ↔ cubie round-trips with invariant rejection.
- Allocation-free Singmaster notation formatting and parsing.
- Canonical 324-float one-hot observation and action masks.
- Fixed-capacity `Scramble` and `FixedMoves` types.

The crate is `#![no_std]`, has no dependencies, and is
`#![forbid(unsafe_code)]`.

## Testing

```sh
cargo test
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo build --target wasm32-unknown-unknown
```

The suite includes 37 integration tests covering conventions, invariants,
facelet round-trips, seeded states, notation, observations, and scrambles.

## Lineage

Extracted from the `color-cube` crate in
[`jpeckenpaugh/cc-livive-net`](https://github.com/jpeckenpaugh/cc-livive-net).
The engine source is unchanged; the upstream test suite is included here.
See [`docs/concept.md`](docs/concept.md) for the design specification and
[`docs/UPSTREAM.md`](docs/UPSTREAM.md) for provenance.

## License

MIT OR Apache-2.0 — see [LICENSE-MIT](LICENSE-MIT) and
[LICENSE-APACHE](LICENSE-APACHE).
