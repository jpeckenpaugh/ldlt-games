//! Golden regression checks for the public API and contract.
//!
//! These pin the shape of a complete match and the generated contract. If a
//! change intentionally alters either, update these values deliberately.

use ldlt_ttt::contract;
use ldlt_ttt::{Action, Game, MatchStatus, RoundStatus};

const CONTRACT_FINGERPRINT: u64 = 0x3eaa_ab20_2591_e6a5;
const CLINCH_STATE_HASH: u64 = 0x6ccf_aa15_b874_1ba9;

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

#[test]
fn best_of_three_clinch_golden() {
    let mut game = Game::new(3).expect("best of 3");
    x_round(&mut game);
    assert_eq!(game.round().status(), RoundStatus::XWins);
    game.apply(Action::NextRound).expect("next round");
    x_round(&mut game);

    assert_eq!(game.status(), MatchStatus::XWins);
    assert_eq!(game.score().x, 2);
    assert_eq!(game.score().o, 0);
    assert_eq!(game.completed_rounds(), 2);
    assert_eq!(game.remaining_rounds(), 0);
    assert_eq!(game.state_hash(), CLINCH_STATE_HASH);
}

#[test]
fn contract_fingerprint_and_documents_are_stable() {
    assert_eq!(contract::contract_fingerprint(), CONTRACT_FINGERPRINT);

    let mut manifest = String::new();
    contract::write_manifest(&mut manifest).unwrap();
    assert!(manifest.contains("game|lodolite-ttt"));
    assert!(manifest.contains("opening|X_first_then_alternate"));
    assert!(manifest.contains("fingerprint|0x"));

    let mut help = String::new();
    contract::write_help(&mut help).unwrap();
    assert!(help.contains("Contract fingerprint: 0x"));

    let mut manual = String::new();
    contract::write_manual(&mut manual).unwrap();
    assert!(manual.contains("machine manual"));
    assert!(manual.contains("round draw"));
    assert!(manual.contains("match draw"));
}
