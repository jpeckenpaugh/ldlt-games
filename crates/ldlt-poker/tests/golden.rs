use ldlt_poker::{Action, Config, Game, Seat};

#[test]
fn state_hash_golden_vectors() {
    let mut game = Game::new(Config::new(0)).unwrap();
    assert_eq!(game.state_hash(), 0x861c_3984_a147_a7d6);
    assert_eq!(game.clone().state_hash(), 0x861c_3984_a147_a7d6);

    game.apply(Action::Call).unwrap();
    assert_eq!(game.state_hash(), 0xab67_e4fc_f0b7_b04f);

    game.apply(Action::Check).unwrap();
    assert_eq!(game.state_hash(), 0x3d88_a872_b7d3_20c5);

    // Check down the flop, turn, and river to showdown.
    for _ in 0..6 {
        game.apply(Action::Check).unwrap();
    }
    assert!(game.is_hand_complete());
    assert_eq!(game.winner(), Some(Seat::One));
    assert_eq!(game.state_hash(), 0xd070_4cd2_e060_99f7);

    let other = Game::new(Config::new(42)).unwrap();
    assert_eq!(other.state_hash(), 0x4961_c6bf_5d86_011e);
}

#[test]
fn all_in_showdown_hash_golden() {
    let config = Config::new(1)
        .with_starting_stack(6)
        .with_blinds(1, 2)
        .with_bets(2, 4);
    let mut game = Game::new(config).unwrap();
    game.apply(Action::Raise).unwrap();
    game.apply(Action::Raise).unwrap();
    let call = game.apply(Action::Call).unwrap();
    assert!(matches!(
        call,
        ldlt_poker::Event::Call {
            all_in: true,
            street_complete: true,
            ..
        }
    ));
    assert!(game.is_hand_complete());
    assert_eq!(game.hand_result().unwrap().pot, 12);
    assert_eq!(game.state_hash(), 0x0e24_0172_e920_1c9b);
}
