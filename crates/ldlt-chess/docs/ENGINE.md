# Engine

`ldlt-chess` is a pure state machine:

```text
ChessState::new()
ChessState::legal_moves(&mut MoveBuffer)
ChessState::apply_move(ChessMove)
ChessState::apply_move_unchecked(ChessMove)
ChessState::status
ChessState::state_hash
select_ai_move(&state, depth)
```

It owns:

- piece placement and color
- castling rights
- en passant square
- halfmove/fullmove counters
- check, checkmate, stalemate, and 50-move status
- legal move generation
- alpha-beta minimax

It does not own:

- rendering
- input
- menus
- matchmaking
- AI difficulty labels
- persisted games

Those belong to an application.
