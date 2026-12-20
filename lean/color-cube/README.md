# Lean 4 model and proofs for `ldlt-color-cube`

This directory formalizes the deterministic, allocation-free 3×3×3 colour-cube
core from `crates/ldlt-color-cube/src/{lib,coords,error,geometry,notation,rng,scramble}.rs`
and provides a Rust/Lean differential conformance bridge.


See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).
## Scope and model

| File | Contents |
| --- | --- |
| `LdltColorCube/Basic.lean` | `Color`, `Move`, `Cube`, `Transition`, the 18 cubie transitions transcribed from the crate's derived tables, `apply`, `applyAll`, `applyInverse`, `isSolved`, `IsPerm` |
| `LdltColorCube/Parity.lean` | Inversion parity, adjacent-swap decomposition of the 18 transition permutations, `cpParity`/`epParity`, `coSum`/`eoSum`, `Valid`/`isValid`, transition parity equality |
| `LdltColorCube/Geometry.lean` | 54-facelet net, fixed centres, Kociemba corner/edge tables, facelet encoding, decoder, ordered `fromFacelets` checks and `CubeError` |
| `LdltColorCube/Invariant.lean` | Move preservation of all validity invariants, inverse cancellation, order-four laws, solved-state validity |
| `LdltColorCube/FaceletsProofs.lean` | `fromFacelets (facelets c) = ok c` and `fromFacelets_ok_valid`, color conservation (nine of each color), finite decode-table facts |
| `LdltColorCube/Coords.lean` | `cornerTwist`, `edgeFlip`, `sliceCombination`, raw setters, coordinate bounds, setter/getter round-trips, validity preservation for twist/flip setters, combinadic unrank specification for all 495 slice ranks |
| `LdltColorCube/Notation.lean` | Singmaster formatter/parser, all-or-nothing buffer writer, tokenizer, parse-format round-trip and injectivity proofs |
| `LdltColorCube/Rng.lean` | SplitMix64 (`UInt64` wrapping), frozen 36-draw `uniformState`/`fromSeed`, pruned-walk `fromScramble`, canonical/default masks, 324-slot observation |
| `LdltColorCube/RngProofs.lean` | Seeded-state validity proof (Fisher-Yates permutation preservation, orientation sums, parity fix), fuel-loop specs |
| `LdltColorCube/ScrambleProofs.lean` | `fromSeed` result spec, scramble length/replay/validity/canonical-list/non-solved proofs, canonical-mask pointwise characterization |
| `Main.lean` | Executable Lean conformance oracle producing the canonical report |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`) producing the same report directly from `ldlt-color-cube` |
| `check_conformance.sh` | Builds both sides and diffs their reports byte for byte |

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core only
(no Mathlib, no `sorry`, no added axioms, no `native_decide`). Finite facts
about the 18 move tables and the 495 slice ranks use Lean's kernel `decide`
(the slice unranking spec raises `maxRecDepth` locally for the 495-case check).

- **Cubie/facelet model**
  - The model has 8 corners, 12 edges, 6 fixed centres, 54 facelets, and all
    18 face turns as bounded `Fin` transitions.
  - `fromFacelets (facelets c) = .ok c` for every `Valid c`.
  - `fromFacelets F = .ok c` implies `Valid c`.
  - Every valid cube has exactly nine facelets of each of the six colours
    (`colorCount_facelets`), following from corner/edge piece permutation and
    orientation invariance.
  - The centre check and the ordered rejection variants
    (`MalformedFacelets` → `InvalidCenter` → `InvalidPermutation` → `Twist` →
    `Flip` → `Parity`) are mirrored by construction and compared in
    conformance.
- **Validity and transitions**
  - `Valid` combines injective/permutation `cp`/`ep`, corner twist sum `mod 3`,
    edge flip sum `mod 2`, and corner/edge parity equality.
  - Every one of the 18 face turns preserves `Valid`
    (`apply_preserves_valid`); so every state reachable from `SOLVED` by any
    move sequence is valid (`applyAll_solved_valid`).
  - Every move followed by its inverse returns the original cube
    (`apply_inverse_cancel`), and every move has order four on every cube
    (`apply_order_four`).
  - The solved state is valid (`solved_valid`) and `isSolved` characterizes
    the unique solved cubie state (`eq_solved_of_isSolved`).
- **Coordinates**
  - `cornerTwist c < 2187`, `edgeFlip c < 2048`, and
    `sliceCombination c < 495` for every valid cube.
  - `setCornerTwist`/`setEdgeFlip` getter-after-setter round-trips for all
    in-range values, reverse round-trips from valid states
    (`setCornerTwist_cornerTwist`, `setEdgeFlip_edgeFlip`), and both setters
    preserve `Valid`.
  - `unrankSlice_spec` proves for all 495 ranks that the combinadic unranking
    yields four strictly increasing valid positions and that the slice rank
    sum recovers the rank. Solved slice rank is `494`.
- **Notation**
  - `parseMoves (formatMoves moves) = .ok moves` for every list of at most 64
    moves (`parseMoves_formatMoves`), and formatting is injective on that
    domain (`formatMoves_injective`).
  - `writeSingmaster` is all-or-nothing: short buffers return
    `BufferTooSmall` and leave the buffer unchanged; successful writes have
    the exact prefix and preserve the tail (`writeSingmaster_ok_prefix`).
  - Tokenization is exact for the uppercase Singmaster language and splits
    on ASCII whitespace; capacity is checked before token validity, so a 65th
    token is `TooManyMoves`.
- **RNG, seeds, scrambles, masks**
  - `SplitMix64` uses exact wrapping `UInt64` arithmetic and produces the
    deterministic 36-draw stream.
  - `uniformState` is proved `Valid` for every seed
    (`uniformState_valid`): Fisher–Yates shuffles preserve `IsPerm`, the
    implied orientation entries make `coSum % 3 = 0` and `eoSum % 2 = 0`, and
    the adjacent `ep[10]`/`ep[11]` parity fix equalizes corner/edge parity.
  - `fromSeedFuel_spec` proves any non-solved result returned by the bounded
    retry loop is `Valid` and not solved; `fromSeedOpt_spec` specializes this
    to the top-level seed options.
  - For `fromScrambleOpt seed turns = some (cube, ms)`, the model proves:
    `ms.length = min turns 32`, `cube = applyAll SOLVED ms`, `Valid cube`,
    every adjacent pair of `ms` passes canonical pruning (`CanonicalList`),
    and if `min turns 32 > 0` then `isSolved cube = false`.
  - `canonicalMask_getD` gives the exact per-move mask bit as
    `if isAcceptable last candidate then 1 else 0`; `actionMask` and
    observation lengths/values are proved (`observation_length`,
    `observationAt_range`).

## Conformance coverage

`./check_conformance.sh` produces and diffs a **7,014-line, ~1.8 MB** report
(`7,014 lines, 1,801,782 bytes` after the final edit) byte-for-byte between
the independent Lean and Rust oracles:

- **Moves and transitions**: metadata for all 18 moves (name, face, power,
  quarter turns, inverse, `from_index`, inverse involution); all 18 moves
  applied to 8 base states (`SOLVED`, seeds `0`, `42`, `u64::MAX`,
  `0x0123456789ABCDEF`, scramble `(7,25)`, superflip, checkerboard) = 144
  transition lines with full cubie key, facelets, facelet FNV-1a, validity,
  solved flag, and coordinates; inverse cancellation bool per transition.
- **Exhaustive short sequences**: every move sequence of lengths 1, 2, and 3
  from `SOLVED` (18 + 324 + 5,832 = **6,174 lines**), each with the full
  `cubeSummary`.
- **Scripted sequences and algebraic checks**: superflip, checkerboard,
  `(R U R' U')^6`, `(U R U' R')^6`, all inverse pairs, all 18 moves, all
  moves twice; inverse cancellation (18), order four (18), and opposite-face
  commutation for all power combinations (27).
- **Facelets and validity**: solved/error fixtures for all six `CubeError`
  variants, two precedence fixtures, mirrored-corner acceptance and
  re-encoding mismatch, round-trips for all base states; bounded invalid-cube
  validity fixtures; raw out-of-range/duplicate/parity byte checks `(11)`
  including `cp[0]=8`, `ep[0]=200`, `co[0]=3`, `eo[0]=2`.
- **Coordinates**: coordinates and setter round-trips for the 8 base states;
  exhaustive kernel/independent Rust runs for all `2,187` twist values,
  `2,048` flip values, and `495` slice values, folded into three FNV-1a
  digests plus solved-slice rank; setter/getter values and validity checked
  for each case.
- **Notation**: 7 format/parse samples including all 18 moves and 64-move
  lists; 6 buffer-capacity cases including untouched short buffers; 25 parse
  inputs covering whitespace, empty input, malformed tokens, wrong case,
  capacity boundary 64/65, 65th-invalid precedence, and NBSP; 65
  deterministic format/parse round-trip lists.
- **Seeds**: 67 full seed cube summaries (seeds `0..63`, `0x0123456789ABCDEF`,
  `0xDEADBEEFCAFEBABE`, `u64::MAX`), an FNV digest over 1,000 seeded states,
  and four seed-dependence witnesses.
- **Scrambles**: 34 seeds (0..31 plus two special seeds) × 10 turn counts
  (`0,1,2,5,25,30,32,33,200,255`) = 340 full reports with moves, replay
  equality, canonical pruning, solved status, validity and cube summary;
  plus an FNV digest over 128 seeds × 5 turn counts = 640 cases.
- **Observations and masks**: full 324-bit observations for the 8 base states
  with length/one-count, default action mask, canonical masks for `None` and
  all 18 last moves, and an FNV digest over observations of seeds `0..99`.

## Trust boundaries and non-goals

- **Conformance is differential testing (L2), not a machine-checked refinement
  theorem.** Both sides are implemented independently from the same spec and
  compared byte-for-byte; Rust source is not proved equivalent to Lean.
- **Bounded `Cube` fields.** Lean stores cubie indices in
  `Fin 8`/`Fin 12`/`Fin 3`/`Fin 2`, so Rust's out-of-range byte rejection is
  outside the core type model. The conformance oracle mirrors the raw Rust
  range checks in a harness-only `rawIsValid` function and includes out-of-range
  vectors; this is checked, not kernel-proved.
- **Bounded rejection loops.** The crate's `next_accepted` loop is unbounded
  in Rust; Lean models it with `NEXT_ACCEPT_FUEL = 1,000,000` draws. The retry
  loops use the crate's `MAX_WALK_ATTEMPTS = 1024` and
  `MAX_FINAL_REDRAWS = 64`. Proofs for `fromSeedOpt` and `fromScrambleOpt`
  are conditional on the bounded search returning `some`; the executable
  fallbacks (`fromSeed` → `SOLVED`, `fromScramble` → `(SOLVED, [])`) are not
  proved unreachable (Rust panics in those measure-zero/pathological cases).
  Conformance confirms exact stream/retry behavior on the checked corpus.
- **No full group-theoretic completeness.** Inverse cancellation and order
  four for all 18 moves are proved; opposite-face commutation and the six-move
  order of the two sexy sequences are checked in conformance, not proved.
  No state-space reachability count or solver statement is claimed.
- **Facelet decode asymmetry.** Matching Rust, `from_facelets` checks piece
  colour sets and reference-sticker indices but not the cyclic order of the
  two non-reference corner stickers. A mirrored corner facelet array is
  accepted and re-encodes to the unique cyclic representative. The lossless
  theorem proved is `fromFacelets (facelets c) = .ok c`; the mirrored fixture
  is included in conformance and prints `mirror_reencode_equals_input=false`.
- **Raw slice setter.** `setSliceCombination` is modeled as the raw stable
  partition and can change `ep` parity, as documented by the crate (D017).
  `unrankSlice_spec`, the slice bound, and all 495 setter/getter/validity
  cases are checked; general validity preservation of the raw slice setter is
  not claimed in Lean. Twist/flip setters have full validity-preservation
  proofs.
- **Finite kernel checks.** Transition table facts (permutation, orientation
  sums, inverse/order identities, parity) and `unrankSlice_spec` use kernel
  `decide`; there is no `native_decide`. Larger corpus checks are in the
  differential conformance harness rather than theorem statements.
- **Notation character scope.** Parsing/formatting are modeled on `List Char`
  and checked for ASCII inputs, ASCII whitespace variants, and an NBSP
  negative; other non-ASCII UTF-8 edge cases are outside the checked corpus.
  Observation/model floats are compared as canonical 0/1 categories, not raw
  `f32` bit patterns.

## Commands

From this directory (`${HOME}/.elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./check_conformance.sh
```

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and Rust
stable for `rust_conformance`. The Rust package has its own `[workspace]`
marker so it stays outside the repository Cargo workspace; generated `.lake/`,
`rust_conformance/target/`, and `rust_conformance/Cargo.lock` artifacts are
ignored.

## Source crate

- crates/ldlt-color-cube (`src/lib.rs`, `src/coords.rs`, `src/geometry.rs`, `src/notation.rs`, `src/rng.rs`, `src/scramble.rs`); docs: `crates/ldlt-color-cube/README.md`, `crates/ldlt-color-cube/docs/concept.md`
