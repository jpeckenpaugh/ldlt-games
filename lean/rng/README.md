# Lean 4 model and proofs for `ldlt-rng`

This directory formalizes the deterministic SplitMix64 generator and unbiased
bounded-sampling algorithm from `crates/ldlt-rng/src/lib.rs`, proves core
invariants in Lean 4 core (no Mathlib), and provides an independent Rust/Lean
differential conformance bridge.

See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltRng/Core.lean` | `GAMMA`, `MUL_A`, `MUL_B`, `SplitMix64` state, pure state-transition model of `new`, `fromState`, `state`, `setState`, `skip`, `nextU64`, `threshold`, and fuel-instrumented `nextBounded` with the exact rejection loop |
| `LdltRng/Proofs.lean` | Kernel-checked state/skip/determinism proofs, successful-result bounds, fuel monotonicity, threshold and no-modulo-bias invariants, power-of-two threshold theorem, and golden-vector theorems checked with kernel `decide` |
| `Main.lean` | Executable Lean conformance oracle emitting the canonical line-oriented report |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`) driving the actual `ldlt-rng` crate and emitting the same report |
| `check_conformance.sh` | Builds both sides and byte-diffs their reports |

Rust's methods mutate `&mut SplitMix64`. The Lean model is purely functional:
operations return the updated generator explicitly, and callers thread it as
they would thread the Rust value. All `UInt64` arithmetic wraps exactly like
Rust `u64` arithmetic. The `state` accessor is the structure projection
mirroring `SplitMix64::state`.

`nextBounded` in Rust loops until a draw is accepted. Because general
termination of rejection sampling is not structurally evident (and would
require a probabilistic argument), the Lean model takes an explicit
`fuel : Nat` and returns `Option (SplitMix64 × UInt64)`:

- `bound = 0` returns `none`, modeling the Rust panic.
- `bound = 1` returns `some (rng, 0)` without consuming a draw.
- For `bound > 1`, `threshold = (-bound) % bound` and each loop iteration draws
  `nextU64`; a draw `r >= threshold` is accepted and returns `r % bound`, while
  `r < threshold` advances the state and recurses. `none` means no draw was
  accepted within the supplied fuel.

## Proved guarantees

All proofs are constructive kernel-checked Lean 4 proofs using Lean core only
(no Mathlib, no unproved placeholders, no added axioms, no `native_decide`;
finite golden vectors use kernel `decide`).

- **State transitions and accessors**
  - `new_state`, `fromState_state`, `setState_state`, `setState_id`,
    `fromState_eq_new`, `skip_state`, `skip_zero`, `skip_after_setState`, and
    `nextU64_state` pin the exact state update rules, including wrapping
    `+ GAMMA` and `+ GAMMA * steps`.
- **Determinism**
  - Two generators with equal state produce equal `nextU64`, equal `skip`, and
    equal `nextBounded` results (`nextU64_eq_of_state_eq`, `skip_eq_of_state_eq`,
    `nextBounded_eq_of_state_eq`); `nextU64_deterministic` is the direct
    self-equality form.
- **Skip composition**
  - `skip_composition` proves `(rng.skip a).skip b = rng.skip (a + b)` with
    wrapping `u64` step addition; `skip_comm` proves order independence.
  - `skip_matches_draws` and `skip_matches_draws_u64` prove `skip` advances the
    state identically to that many raw `nextU64` calls, for every natural step
    count and every `u64` step count (including wraparound behavior).
  - `skip_one_state` ties `skip 1` to one `nextU64` state advance.
- **Exact rejection loop and bounds**
  - `nextBounded_zero` proves bound `0` is rejected as `none`;
    `nextBounded_one` and `nextBounded_one_no_consume` prove bound `1` returns
    `0` and leaves the state untouched.
  - `nextBoundedLoop_succ`, `nextBoundedLoop_reject`, and
    `nextBoundedLoop_accept` expose the exact reject/accept branch structure
    and consequence.
  - `nextBounded_some_lt` and `nextBounded_some_lt_of_ne_zero` prove every
    successful result satisfies `out < bound` whenever `bound > 0`.
  - `nextBoundedLoop_some_mono` and `nextBounded_some_mono` prove extra fuel
    never changes a successful result: once a call returns `some`, all larger
    fuel values return the same generator/output pair.
- **No-modulo-bias rejection invariant**
  - `threshold_toNat` proves the crate's `(-bound) % bound` expression equals
    `2^64 mod bound` as a natural number for every non-zero `u64` bound.
  - `threshold_lt_bound` proves the threshold is strictly below the bound.
  - `acceptedCount_eq`, `acceptedCount_pos`, and `acceptedCount_mod_bound`
    prove the accepted range has size
    `2^64 - threshold = bound * (2^64 / bound)`, is non-empty, and is an exact
    multiple of the bound, so every residue class is sampled without modulo
    bias.
  - `power_of_two_threshold_zero` proves every non-zero power-of-two bound in
    `u64` range has threshold zero and therefore never rejects a draw.
- **Golden vectors**
  - `goldenNextU64SeedZero` and `goldenNextU64Seed42` check the raw output
    streams and final states from the crate's golden tests.
  - `goldenBoundedSeedZeroBoundSix`, `goldenBoundedSeed42Bound52`, and
    `goldenBoundedSeed7Bound2` check the crate's bounded golden streams and
    final states across composite, odd, and power-of-two bounds.
  - `goldenBoundedBoundOneNoConsume` checks bound `1` leaves state unchanged.
  - `goldenBoundedRejectionSeed14` checks a seed whose two bounded draws over
    `2^63 + 1` require rejected draws before acceptance.
  - `goldenThresholds` checks representative threshold values with kernel
    `decide`.

## Conformance coverage

`./check_conformance.sh` builds the Lean oracle and the standalone Rust
conformance package and diffs their stdout byte for byte. The report has
**259 lines, 27,504 bytes** and covers:

- **Constants and golden raw streams**: `GAMMA`, `MUL_A`, `MUL_B`, and five
  `next_u64` outputs plus state after each draw for seeds `0`, `1`, `42`,
  `0xDEADBEEFCAFEBABE`, and `u64::MAX`.
- **Seed/state round-trips and API behavior**: `new`, `from_state`, raw `state`,
  saving/restoring mid-stream state, `set_state(0)` producing the seed-zero
  stream, original state remaining unchanged, and two independent generators
  producing identical bounded streams (`repro`).
- **Skip semantics**: `skip` for steps `0, 1, 2, 3, 5, 17` across five seeds,
  comparing state and next output against actually drawing that many times;
  plus `skip` composition for pairs including `0`, `1`, and wrapping
  `u64::MAX` step counts.
- **Golden bounded sequences (21 specifications, 153 call lines)**: bounds
  `1`, powers of two (`2`, `4`, `8`, `16`, `64`, `2^32`, `2^63`), odd and
  composite values (`3`, `5`, `6`, `7`, `9`, `37`, `52`, `1000`), the full
  `u64` range `2^64 - 1`, a second seed for bound `6`, and multiple seeds at
  `2^63 + 1` where rejections occur. Each line reports the accepted output and
  resulting state.
- **Bound-zero panic**: Rust calls the real crate inside `catch_unwind` and
  observes a panic; Lean observes `nextBounded ... 0 = none` and both emit
  `bound_zero result=panic`.
- **Threshold and no-bias checks**: 18 bounds reporting the computed threshold,
  `threshold < bound`, and `accepted_count % bound == 0`.
- **Explicit rejection cases**: four seeds for bound `2^63 + 1` with reported
  threshold, first raw draw, first-draw rejection flag, bounded output, final
  state, and number of raw draws consumed (up to 8 observed); every one
  exercises at least one rejected draw.
- **Bounded sweep**: seed `0x123456789ABCDEF0`, bounds `2..=64`, 32 calls per
  bound (2,016 bounded calls) with in-range, zero/max-edge, FNV-mix digest, and
  final-state reporting.

## Trust boundaries and non-goals

- **Differential conformance is L2, not an L3 refinement theorem.** The Lean
  model and Rust crate are compared over the corpus above; the Rust source is
  not mechanically proved equivalent to Lean. No extraction or generated bridge
  is provided.
- **Bounded rejection fuel.** The Lean `nextBounded` takes explicit fuel and
  returns `Option`; proofs cover every result that returns `some` and prove
  monotonicity in fuel, but general almost-sure termination of rejection
  sampling over all seeds/bounds is not proved. Conformance uses fuel `256` for
  every call; all chosen sequences terminate well within it (the largest
  rejection sequence observed consumes 8 raw draws). A `none` result means the
  fuel was insufficient, not a different algorithm.
- **Panic modeling.** Rust panics on `bound = 0`; Lean models this as `none`.
  The conformance oracle catches the Rust panic to report it without aborting,
  and the panic message text itself is not part of the modeled contract.
- **Pure-state model boundary.** Rust's mutable `&mut self` API is modeled by
  explicit updated values; conformance drives the mutable crate and emits the
  observable outputs/states. There is no unsafe code, allocation, OS randomness,
  or cross-target concern in the crate model.
- **Finite golden checks.** Golden vectors and threshold witnesses are finite
  facts proved with the kernel `decide` tactic; no compiled-evaluator shortcut
  (`native_decide`) or extra axiom is introduced. General algebraic properties
  are proved for arbitrary states/bounds as described above.
- **Conformance corpus scope.** The bounded sequences are selected vectors plus
  a small sweep, not an exhaustive enumeration of the `2^64` draw space or of
  all `u64` bounds; uniformity relies on the analytic threshold/divisibility
  proofs.

## Commands

From this directory (`${HOME}/.elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build rng_conformance
./check_conformance.sh
```

From the repository root, standalone Rust package checks:

```sh
cargo fmt --manifest-path lean/rng/rust_conformance/Cargo.toml --check
cargo clippy --quiet --manifest-path lean/rng/rust_conformance/Cargo.toml --all-targets -- -D warnings
```

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and Rust
stable for `rust_conformance`. The Rust package has its own `[workspace]`
marker so it stays outside the repository Cargo workspace; generated `.lake/`,
`rust_conformance/target/`, and `rust_conformance/Cargo.lock` artifacts are
ignored.

## Source crate

- `crates/ldlt-rng` (`src/lib.rs`); docs: `crates/ldlt-rng/README.md`,
  `crates/ldlt-rng/docs/RNG.md`
