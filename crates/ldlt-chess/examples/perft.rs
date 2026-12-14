#![allow(clippy::needless_range_loop)]

//! Perft from the starting chess position.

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

fn main() {
    let state = ChessState::new();
    for depth in 1..=3 {
        println!("perft({depth}) = {}", perft(&state, depth));
    }
}
