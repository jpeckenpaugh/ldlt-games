//! Small public-API example: make one move and print the match report.

use ldlt_ttt::{Action, Game};

fn main() {
    let mut game = Game::new(3).expect("best of 3 is valid");
    game.apply(Action::Place(4)).expect("center is legal");
    game.apply(Action::Place(0)).expect("corner is legal");
    game.apply(Action::Place(8)).expect("corner is legal");

    let mut report = String::new();
    game.write_report(&mut report).expect("write to String");
    print!("{report}");
}
