# Lean 4 model and proofs for `ldlt-dice`

This directory formalizes the deterministic, allocation-free dice core from
`crates/ldlt-dice/src/{lib,die,dice,rolls,scripted}.rs` together with the
SplitMix64 bounded-sampling semantics from `crates/ldlt-rng/src/lib.rs`, and
provides an independent Rust/Lean differential conformance bridge.

See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltDice/Rng.lean` | `SplitMix64` state, `nextU64` wrapping finalizer, exact `next_bounded` threshold rejection with explicit draw fuel (`BOUNDED_FUEL = 1024`), and the successful-draw bound theorem |
| `LdltDice/Dice.lean` | `Die` (`sides >= 2`), `Dice` (`1 <= count <= 16`, `sides >= 2`), `Rolls` (ordered bounded face list, `len`, `isEmpty`, `get`, `idx`, `iter`, `sum`, `total`), constructors/defaults, pool rolling in die order, and sum/order lemmas |
| `LdltDice/Scripted.lean` | `ScriptedRolls` (`MAX_SCRIPTED_ROLLS = 256`), `empty`, `fromSlice`, `len`, `remaining`, `position`, `isFinished`, `reset`, unchecked `next`, face-validating `roll`, and the `rollState` no-advance view |
| `LdltDice/Proofs.lean` | Kernel-`decide` golden vectors for SplitMix64, `d6`, `d20`, `5d6`, `3d20`, scripted replay, invalid-face no-advance, reset determinism, and iterator replay |
| `Main.lean` | Executable Lean conformance oracle producing the canonical report |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`) producing the same report directly from `ldlt-dice` and `ldlt-rng` |
| `check_conformance.sh` | Builds both sides and diffs their reports byte for byte |

The model keeps the crate's observable behavior:

- `Die::new(sides)` rejects exactly `sides < 2`; `d6`/`d20`/default are `6`/`20`/`6`.
- `Dice::new(count, sides)` rejects exactly `count == 0`, `count > 16`, or
  `sides < 2`; `d6`/`d20`/default are `1d6`/`1d20`/`1d6`; `die()` reports the
  pool's side count.
- Rolling a pool consumes `count` bounded draws in die order, each face is
  `next_bounded(sides) + 1`, and the result has exactly `count` entries.
- `Rolls::new()` is empty and sums to `0`; `get` returns `none` out of bounds;
  `sum` and `total` agree; `idx` is a totalized indexing helper for valid
  indices (Rust's `Index` panics out of bounds).
- `ScriptedRolls::from_slice` rejects lists longer than `256`; `roll(sides)`
  rejects `sides < 2`, exhaustion, `0`, and values above `sides` without
  advancing; `next` consumes without face validation; `reset` rewinds to `0`.

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core only (no
Mathlib, no `sorry`/`admit`, no added axioms, no `native_decide`). Finite
golden facts use kernel `decide`.

- **Bounded sampling and face bounds**
  - `SplitMix64.nextBoundedFuel_spec` / `nextBounded_spec`: every successful
    bounded draw is strictly below its nonzero bound.
  - `Die.roll?_bounds`: every successful die roll lies in `1..=sides`.
  - `Dice.roll?_faces`: every face in a successful pool roll lies in
    `1..=sides`; `Dice.roll?_length` gives exactly `count` faces and
    `Dice.roll?_valid` gives at most `MAX_DICE` entries.
- **Sums and order independence**
  - `Rolls.sumFaces_le_length_mul` bounds a face list's sum by length times
    the maximum face; `Dice.roll?_sum_bound` gives `sum <= count * sides` and
    `Dice.roll?_sum_le_4080` gives the global `16 * 255 = 4080` bound.
  - `Rolls.sumFaces_perm` / `Rolls.sum_eq_of_perm` prove sum invariance under
    any permutation of the rolled faces.
- **Scripted validation, advance, and no-advance**
  - `ScriptedRolls.fromSlice_some_props` / `fromSlice_some_valid` /
    `fromSlice_none_iff` cover capacity acceptance/rejection and cursor
    initialization.
  - `ScriptedRolls.roll_some_props` / `roll_some_bounds` / `roll_some_valid`
    prove successful rolls are legal faces, advance the cursor by one, and
    preserve validity; `roll_some_remaining` decrements remaining by one.
  - `roll_none_of_invalid_sides`, `roll_none_of_invalid_face`,
    `roll_none_of_exhausted`, `rollState_invalid_sides`,
    `rollState_invalid_face`, `rollState_exhausted`, and
    `rollState_none_unchanged` prove every rejection leaves the script
    unchanged.
  - `next_some_props`, `next_some_valid`, `next_some_remaining`,
    `next_none_iff`, and `next_value_eq` cover unchecked iterator consumption.
- **Reset determinism**
  - `reset_values`, `reset_position`, `reset_idempotent`, `reset_valid`,
    `reset_remaining`, `reset_len`, `reset_eq_of_values_eq`, and
    `reset_next_head` prove reset rewinds to the first entry, is idempotent,
    preserves values, and makes replay independent of prior consumption.
- **Golden deterministic vectors (kernel `decide`)**
  - SplitMix64 seed `0`/`42` outputs, `next_bounded(6)` seed `0`.
  - `d6` seed `0` five rolls `[2,1,2,5,2]` with state `1715609F7C746C69`;
    `d20` seed `42` three rolls `[14,12,19]` with state `DAA66D2C7DDF7469`;
    `5d6` seed `0` and `3d20` seed `42` pool vectors and sums.
  - Scripted replay `[2,1,2,5,2]`, invalid `[0,7,6,1]` no-advance, reset
    determinism after consuming three entries, and iterator replay.

## Conformance coverage

`./check_conformance.sh` builds the Lean oracle and the standalone Rust
conformance package and diffs their reports byte-for-byte. The report has
**135 lines, 8,740 bytes** and covers:

- **Constructors and validation errors**: `Die::new` for sides
  `0,1,2,3,6,20,255`; `Die::d6/d20/default`; `Dice::new` across count
  `0,1,2,15,16,17,255` and sides `0,1,2,6,20,255`, plus `16d255`, `17d255`,
  `255d255`; `Dice::d6/d20/default`; `Dice::die` shape; `ScriptedRolls`
  `from_slice` lengths `0,1,256,257` and empty-script accessors.
- **Golden deterministic rolls (7 seeds: `0`, `1`, `42`, `99`, `0x1234`,
  `0xDEADBEEFCAFEBABE`, `0xFFFFFFFFFFFFFFFF`)**: SplitMix64 first three draws
  and state; `d6` and `d20` five consecutive rolls; `2d6`, `5d6`, `3d20` pool
  rolls with sums and final RNG states; a mixed stream rolling `d6`, `d20`,
  `2d6`, `3d20`, `4d8`, and `16d255` sequentially from one RNG.
- **Pool boundaries**: `1d2`, `16d2`, and `16d255` from seeds `0` and `42`,
  including the maximum pool sum bound.
- **Rolls accessors and sums**: empty `Rolls::new`, `len`, `is_empty`,
  slice/iterator order, `get` in/out of bounds, indexing, `sum`/`total`, and
  sum equality under reversal and a fixed permutation.
- **Scripted replay**: golden replay with per-step position/remaining/finished,
  exhaustion, `next` exhaustion, reset, replay after reset, reset idempotence;
  invalid faces `0`/`7` and invalid side counts `0`/`1` with no cursor
  advance; retry with `[5,7,6,1]` across d6/d8 and `next`; iterator
  consumption and collection; 256-entry capacity roll/reset; replay of the
  `5d6` golden vector; and reset determinism after consuming three entries.

## Trust boundaries and non-goals

- **Differential conformance is L2, not an L3 refinement theorem.** The Lean
  model and Rust crate are compared over the corpus above; Rust source is not
  mechanically proved equivalent to Lean. No extraction/generated bridge is
  provided.
- **Bounded rejection loop.** Rust's `next_bounded` loops until an accepted
  draw; Lean models it with explicit fuel `BOUNDED_FUEL = 1024` draws per
  bounded sample. `Die.roll?`/`Dice.roll?` return `Option` and all proofs are
  stated for successful draws. For dice bounds `2..=255` the rejection
  threshold is below `255`, and the conformance corpus never exhausts the
  fuel; the model does not prove termination of the unbounded Rust loop for
  arbitrary seeds. The `next_bounded(0)` Rust panic path is modeled as `none`
  and is unreachable for valid dice (`sides >= 2`); `next_bounded(1)` returns
  `0` without consuming a draw as in Rust.
- **`Rolls` representation.** Lean stores faces as a bounded `List UInt8`
  with the invariant `values.length <= 16`; the private `push` helper and raw
  fixed array layout are not modeled. `Rolls.idx` totalizes out-of-bounds
  indexing with fallback `0`, while Rust's `Index` panics; conformance only
  indexes valid positions.
- **Scripted cursor representation.** Lean's `ScriptedRolls` stores
  `values : List UInt8` and `position : Nat` with invariant
  `position <= values.length`; Rust stores a fixed `[u8; 256]` array and
  `usize` cursor. The pure `roll`/`next` functions return the updated script
  on success; `rollState` exposes the no-advance view on failure.
- **No allocation/`no_std`/panic surface claims.** The model does not prove
  `no_std`, absence of allocation, or panic behavior of out-of-bounds
  indexing; it covers the deterministic value semantics and validation.
- **Defaults and `Hash`/`Debug` traits.** `Default` is modeled by the `d6`
  constants; derived `Clone`/`Copy`/`Debug`/`PartialEq`/`Eq`/`Hash` trait
  behavior is outside the proof model (equality is used by conformance).

## Commands

From this directory (`${HOME}/.elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build dice_conformance
./check_conformance.sh
```

Rust conformance lint/format:

```sh
cargo fmt --manifest-path rust_conformance/Cargo.toml -- --check
cargo clippy --manifest-path rust_conformance/Cargo.toml --all-targets -- -D warnings
```

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and Rust
stable for `rust_conformance`. The Rust package has its own `[workspace]`
marker so it stays outside the repository Cargo workspace; generated `.lake/`,
`rust_conformance/target/`, and `rust_conformance/Cargo.lock` artifacts are
ignored.

## Source crate

- `crates/ldlt-dice` (`src/lib.rs`, `src/die.rs`, `src/dice.rs`,
  `src/rolls.rs`, `src/scripted.rs`); docs: `crates/ldlt-dice/README.md`,
  `crates/ldlt-dice/docs/DICE.md`
- Shared RNG: `crates/ldlt-rng/src/lib.rs`
