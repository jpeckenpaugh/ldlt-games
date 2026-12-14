//! Count the opening legal moves in English Draughts.

use ldlt_checkers::{CheckersState, PLAYER_RED};

fn main() {
    let state = CheckersState::new();
    assert_eq!(state.turn, PLAYER_RED);
    let legal = state.legal_moves();
    println!("red has {} legal opening moves", legal.len);
    for mv in legal.as_slice() {
        println!("{} -> {}", mv.from, mv.to);
    }
}
