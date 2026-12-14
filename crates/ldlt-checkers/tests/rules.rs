//! Opening and rule-level checks for checkers.

use ldlt_checkers::{CheckersState, PLAYER_RED};

#[test]
fn initial_position_has_opening_moves_for_red() {
    let state = CheckersState::new();
    assert_eq!(state.turn, PLAYER_RED);
    assert_eq!(state.legal_moves().len, 7);
    assert_eq!(state.piece_counts(), (12, 12));
}

#[test]
fn a_hop_changes_turn_and_hash() {
    let mut state = CheckersState::new();
    let before = state.state_hash();
    let first = state.legal_moves().moves[0];
    let result = state.apply_hop(first.from, first.to);
    assert!(result.valid);
    assert!(result.turn_complete);
    assert_ne!(state.state_hash(), before);
}
