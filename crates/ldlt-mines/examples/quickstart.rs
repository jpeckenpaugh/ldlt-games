//! Small public-API example: reveal, flag, and inspect the agent tensors.

use ldlt_mines::{Action, ActionType, BoardState, Rules};

fn main() {
    let mut board = BoardState::new(42, 10, Rules::default());

    let first = board.step(Action {
        action_type: ActionType::Reveal,
        cell: 27,
    });
    println!(
        "reveal 27: valid={} newly_revealed={} hit_bomb={}",
        first.valid_move, first.newly_revealed, first.hit_bomb
    );

    board.step(Action {
        action_type: ActionType::Flag,
        cell: 0,
    });
    let rejected = board.step(Action {
        action_type: ActionType::Reveal,
        cell: 0,
    });
    println!("reveal flagged cell 0: valid={}", rejected.valid_move);

    let mut observation = [0f32; 64];
    let mut mask = [0f32; 64];
    board.get_observation(&mut observation);
    board.get_action_mask(&mut mask);

    let legal = mask.iter().filter(|&&value| value == 1.0).count();
    println!(
        "terminal={} won={} strikes={} legal_reveals={}",
        board.is_terminal, board.is_won, board.strikes, legal
    );
}
