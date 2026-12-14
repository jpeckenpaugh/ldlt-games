//! Replay a deterministic best-of-3 match that ends in an X clinch.

use ldlt_ttt::{Action, Game, MatchStatus, RoundStatus};

fn x_round(game: &mut Game) {
    let moves: &[u8] = if game.round().turn() == ldlt_ttt::Mark::X {
        &[0, 3, 1, 4, 2]
    } else {
        &[3, 0, 4, 1, 8, 2]
    };
    for square in moves {
        game.apply(Action::Place(*square)).expect("scripted move");
    }
}

fn main() {
    let mut game = Game::new(3).expect("best of 3 is valid");

    x_round(&mut game);
    assert_eq!(game.round().status(), RoundStatus::XWins);
    game.apply(Action::NextRound).expect("next round");

    x_round(&mut game);
    assert_eq!(game.status(), MatchStatus::XWins);

    let mut report = String::new();
    game.write_report(&mut report).expect("write to String");
    print!("{report}");
}
