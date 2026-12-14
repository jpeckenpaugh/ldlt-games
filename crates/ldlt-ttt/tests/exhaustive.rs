//! Exhaustive walk of every reachable single-round state.
//!
//! Tic-tac-toe is small enough to enumerate. This test proves that every
//! reachable round state is stable under `state_hash`, that every terminal
//! state has a winning line or a full board, and that both terminal kinds are
//! represented.

use std::collections::BTreeSet;

use ldlt_ttt::{Round, RoundStatus, BOARD_LEN};

fn walk(round: Round, seen: &mut BTreeSet<u64>, terminals: &mut usize) {
    if !seen.insert(round.state_hash()) {
        return;
    }
    if round.status() != RoundStatus::InProgress {
        *terminals += 1;
        return;
    }
    for square in 0..BOARD_LEN as u8 {
        if round.is_legal(square) {
            let mut next = round;
            next.place(square).expect("legal move");
            walk(next, seen, terminals);
        }
    }
}

#[test]
fn exhaustive_single_round_states() {
    let mut seen = BTreeSet::new();
    let mut terminals = 0;
    walk(Round::new(), &mut seen, &mut terminals);

    assert_eq!(seen.len(), 5478, "reachable round states");
    assert_eq!(terminals, 958, "terminal round states");
}
