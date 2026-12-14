//! Replay a pinned single-bomb board and print the cascade trace.

use ldlt_mines::{Action, ActionType, BoardState, Rules};

fn main() {
    // One bomb at cell 20; every other cell is safe.
    let mut board = BoardState::from_mine_mask(1u64 << 20, Rules::default());
    let mut trace = Vec::new();

    while !board.is_terminal {
        let next = (0..64u8).find(|&cell| {
            let bit = 1u64 << cell;
            bit != (1u64 << 20) && board.revealed_mask & bit == 0 && board.flagged_mask & bit == 0
        });
        let Some(cell) = next else { break };
        let result = board.step(Action {
            action_type: ActionType::Reveal,
            cell,
        });
        trace.push(result.newly_revealed);
    }

    println!(
        "won={} moves={} strikes={} trace={:?}",
        board.is_won, board.move_count, board.strikes, trace
    );
    assert!(board.is_won);
}
