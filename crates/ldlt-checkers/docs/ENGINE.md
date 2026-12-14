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
