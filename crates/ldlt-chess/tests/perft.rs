#![allow(clippy::needless_range_loop)]

//! Perft coverage for chess move generation.

use ldlt_chess::{ChessState, MoveBuffer};

fn perft(state: &ChessState, depth: u32) -> u64 {
    if depth == 0 {
        return 1;
    }
    let mut moves = MoveBuffer::new();
    state.legal_moves(&mut moves);
    if depth == 1 {
        return moves.count as u64;
    }
    let mut nodes = 0;
    for index in 0..moves.count {
        let mut next = *state;
        next.apply_move_unchecked(moves.moves[index]);
        nodes += perft(&next, depth - 1);
    }
    nodes
}

#[test]
fn starting_position_perft() {
    let state = ChessState::new();
    assert_eq!(perft(&state, 1), 20);
    assert_eq!(perft(&state, 2), 400);
    assert_eq!(perft(&state, 3), 8_902);
}
