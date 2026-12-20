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

## Formal model and conformance

The repository contains a self-contained Lean 4 project for this engine under
`lean/chess/`:

- `LdltChess/Basic.lean`, `Rules.lean`, and `Wire.lean` mirror typed board/
  piece state, castling/en-passant/history fields, legal move generation,
  transitions, status, and canonical state/move rendering.
- `LdltChess/Invariants.lean`, `MoveProofs.lean`, `AttackProofs.lean`, and
  `TransitionProofs.lean` prove board/king invariants (`StateInv`), legal-move
  king safety and membership, castling/en-passant/promotion rules, exact
  rejection, and check/checkmate/stalemate/draw status properties.
- `lean/chess/Main.lean` and `lean/chess/rust_conformance/` independently
  generate and compare FEN listings, perft lines/digests, scripted games, and
  apply/rejection cases through `make lean-check-chess`.

Search/evaluation/AI selection is outside scope, as are threefold-repetition
and insufficient-material rules not implemented by the crate. The conformance
check is differential (L2), not a machine-checked Rust refinement theorem; see
`lean/chess/README.md` for details and trust boundaries.
