# Lean 4 model and proofs for `ldlt-mines`

This directory formalizes the `BoardState` state machine from
`crates/ldlt-mines/src/lib.rs`, proves reachability invariants and exact
transition/rejection behavior, and includes a Rust/Lean differential
conformance bridge.


See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).
## Scope and model

| File | Contents |
| --- | --- |
| `LdltMines/Core.lean` | Board/action/result types, 64-cell bitboard helpers, SplitMix64, `from_mine_mask`, seeded construction, safe-first relocation, cascade, `step`, observations, action masks |
| `LdltMines/Invariant.lean` | `BoardInvariant`, cascade/relocation/transition preservation, exact rejection and acceptance equations, action-mask and observation theorems, reachable-state corollaries |
| `Main.lean` | Executable conformance oracle emitting canonical board/observation/mask/transition data plus scripted traces |
| `rust_conformance/` | Standalone Rust package producing the same report directly from `ldlt-mines` |
| `check_conformance.sh` | Builds both sides and diffs their outputs |

## Proved guarantees

All core proofs are ordinary kernel-checked Lean proofs (no `sorry`, no
`native_decide` in the rule/invariant development).

- **Construction invariants**: `from_mine_mask` always produces a board in
  `BoardInvariant`; seeded construction satisfies it conditioned on the
  rejection-sampling loop reaching the clamped bomb count.
- **Reachability**: `BoardReachable` is closed under `step`, and
  `boardReachable_invariant` derives mask bounds, bomb count equals mask
  popcount (≤ 64), adjacency-count recomputation, revealed/flagged
  disjointness, detonated ⊆ revealed ∩ mines, revealed mines are detonated,
  strike accounting (`strikes = popcount detonated`), strike bound ≤ 64,
  terminal/win consistency, and "won means every safe cell is revealed".
- **Transition preservation**: every accepted `step` preserves
  `BoardInvariant`, including safe-first relocation (bomb count preserved),
  cascade closure (never reveals flags or mines, keeps revealed/flagged
  disjoint), bomb strikes/detonation, and win transition.
- **Exact rejection/acceptance**:
  - terminal or `cell >= 64` returns `valid_move = false`, reason fields from
    the stored terminal/won state, and leaves the board unchanged;
  - flagging a revealed cell is rejected unchanged;
  - revealing a revealed or flagged cell is rejected unchanged;
  - accepted flags toggle exactly the target bit and increment `move_count`;
  - `FlagAccepted`/`RevealAccepted` characterize `valid_move = true`, and
    `step_reveal_accepted_eq` gives the exact accepted reveal outcome
    (relocation, bomb/terminal, safe cascade, win) as an equation.
- **Terminal absorption**: after `is_terminal = true`, every action returns
  the same board, `valid_move = false`, and `terminal = true`.
- **Action mask correctness**: terminal masks are all `0.0`;
  nonterminal `actionMaskAt b cell = 1.0` iff `RevealAccepted b cell` iff
  `Reveal` on that cell is accepted. The mask describes reveal actions only.
- **Observation consistency**: exact values for detonated (`-2.0`), flagged
  (`-0.5`), hidden (`-1.0`), and exposed (`adj/10.0`) cells; a complete
  four-way classification; and for reachable boards any legal reveal target
  (`actionMaskAt = 1.0`) is observed as hidden (`-1.0`).

## Conformance coverage

`check_conformance.sh` compares two independently implemented oracles
(Lean model vs `ldlt-mines` Rust crate) byte-for-byte:

- **Seeded construction**: 456 boards = 19 seeds (0..16, `0x0123456789ABCDEF`,
  `u64::MAX`) × 12 requested bomb counts (0, 1, 2, 3, 5, 8, 10, 20, 32, 63,
  64, 200) × 2 `max_strikes` values (1, 3); includes goldens and clamp-to-63.
- **Exhaustive `from_mine_mask` boards**: all 2,081 masks with 0, 1, or 2
  bombs (`max_strikes = 1`), each serialized with full board key, observation,
  and action mask.
- **Exhaustive one-step transitions**: 274,692 actions = 2,081 boards × 2
  action kinds × cells 0..65 (including out-of-range cells 64, 65), each
  reporting exact result fields and the full resulting board key.
- **Scripted multi-step traces** (13 traces, 146 trace lines): seeded boards,
  safe-first relocation, flag-before-first-reveal, cascade with a flagged
  blocker, shielded strikes/max_strikes 3, strike then win, full-mine
  unwinnable fixture, zero-bomb win with flagged cell, `max_strikes = 0`, flag
  toggles/rejections, out-of-range cells (64, 255), and terminal actions.
## Trust boundaries and non-goals

- **Honest limits**: this is differential conformance (L2), not a
  machine-checked Rust refinement theorem. Multi-step state space is not
  enumerated exhaustively (flagged-subset state is huge); deeper behavior is
  covered by scripted traces. The executable seeded oracle uses an unbounded
  partial recursion matching Rust's loop; termination/completeness of
  rejection sampling for all seeds is not proved, and `BoardInvariant.newSeededFuel`
  is conditional on reaching the target count. Lean masks are `Nat` values
  bounded to 64 bits by the invariant; `moveCount` is modeled as an unbounded
  `Nat` (Rust stores `u16`) and has no rule effect. The Rust crate's other
  surfaces (`no_std` attributes, float widths, Cargo/API packaging) are outside
  this model; observation tokens compare the documented category and
  `adj/10` grid rather than raw float bits.

## Commands

From this directory (`~/elan/bin` must be on `PATH`):

```sh
lake build
./check_conformance.sh
```

The Rust conformance package has its own `[workspace]` marker, so it does not
join the repository root Cargo workspace. Generated `.lake/`, `target/`, and
`Cargo.lock` artifacts are ignored.

## Source crate

- crates/ldlt-mines (`src/lib.rs`); docs: `crates/ldlt-mines/README.md`, `crates/ldlt-mines/docs/ENGINE.md`, `crates/ldlt-mines/docs/API.md`
