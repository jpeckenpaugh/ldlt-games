# Engine

`ldlt-checkers` is a pure state machine:

```text
CheckersState::new()
CheckersState::legal_moves() -> MoveList
CheckersState::apply_hop(from, to) -> ApplyResult
CheckersState::state_hash
select_best_move(&state, difficulty, rng_seed)
select_full_ai_turn(&mut state, difficulty)
```

It owns:

- the 32-square playable board
- mandatory jumps and multi-jump chains
- crowning
- draw-rule state
- turn state
- alpha-beta minimax
- deterministic AI move selection

It does not own:

- rendering
- input
- menus
- matchmaking
- difficulty labels shown in a UI
- persisted games

Those belong to an application.

## Formal model and conformance

The repository contains a self-contained Lean 4 project for this engine under
`lean/checkers/`:

- `LdltCheckers/Types.lean` and `LdltCheckers/Rules.lean` mirror pieces, board,
  coordinates, move generation, `apply_hop`, counters, status/winner, and
  FNV-1a state hash.
- `LdltCheckers/MoveProofs.lean` and `LdltCheckers/Invariant.lean` prove
  geometry/bounds, legal move soundness/completeness, mandatory jumps,
  multi-jump continuation, crowning, exact rejection, counter/terminal
  behavior, and invariant preservation over reachable states.
- `lean/checkers/Main.lean` and `lean/checkers/rust_conformance/` independently
  generate and compare ordered transitions, fixtures, traces, and perft counts
  through `make lean-check-checkers`.

Search/minimax/AI selection is intentionally outside the Lean scope. The
conformance check is differential (L2), not a machine-checked Rust refinement
theorem; see `lean/checkers/README.md` for details and trust boundaries.
