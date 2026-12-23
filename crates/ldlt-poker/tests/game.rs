use ldlt_cards::{Card, CardSet, Deck, Rank, Suit};
use ldlt_poker::{
    hand_seed_for, shuffled_deck, Action, Config, ConfigError, Event, Game, HandCategory,
    HoleCardView, LegalActions, Phase, Reject, Seat, SetupError, Showdown, Street,
};
use ldlt_rng::SplitMix64;

fn card(code: &str) -> Card {
    let bytes = code.as_bytes();
    let rank = match bytes[0] {
        b'2' => Rank::Two,
        b'3' => Rank::Three,
        b'4' => Rank::Four,
        b'5' => Rank::Five,
        b'6' => Rank::Six,
        b'7' => Rank::Seven,
        b'8' => Rank::Eight,
        b'9' => Rank::Nine,
        b'T' => Rank::Ten,
        b'J' => Rank::Jack,
        b'Q' => Rank::Queen,
        b'K' => Rank::King,
        b'A' => Rank::Ace,
        other => panic!("bad rank byte {other}"),
    };
    let suit = match bytes[1] {
        b'C' => Suit::Clubs,
        b'D' => Suit::Diamonds,
        b'H' => Suit::Hearts,
        b'S' => Suit::Spades,
        other => panic!("bad suit byte {other}"),
    };
    Card::new(rank, suit)
}

fn cards(codes: &[&str]) -> Vec<Card> {
    codes.iter().map(|code| card(code)).collect()
}

/// Builds a 52-card bottom-to-top deck whose top 12 draws are `top` in order.
fn deck_with_top(top: &[Card]) -> Deck {
    assert!(top.len() <= 52, "too many top cards");
    let mut used = CardSet::empty();
    for &card in top {
        assert!(used.insert(card), "duplicate top card {card}");
    }
    let mut bottom_to_top = Vec::with_capacity(52);
    for index in 0..52u8 {
        let card = Card::from_index(index).unwrap();
        if !used.contains(card) {
            bottom_to_top.push(card);
        }
    }
    for &card in top.iter().rev() {
        bottom_to_top.push(card);
    }
    assert_eq!(bottom_to_top.len(), 52);
    Deck::from_cards(&bottom_to_top).unwrap()
}

fn game_with_top(config: Config, top: &[Card]) -> Game {
    Game::from_deck(config, deck_with_top(top)).unwrap()
}

/// Top-12 draw order used by check-down tests:
/// slots 0..4 hole cards, 4 burn, 5..8 flop, 8 burn, 9 turn, 10 burn, 11 river.
fn sample_top() -> Vec<Card> {
    cards(&[
        "2C", "3D", "4H", "5S", // hole: seat0 [2C,4H], seat1 [3D,5S]
        "6C", // burn 1
        "7D", "8H", "9S", // flop
        "TC", // burn 2
        "JD", // turn
        "QH", // burn 3
        "KS", // river
    ])
}

fn royal_top() -> Vec<Card> {
    cards(&[
        "AS", "2C", "KS", "3D", // seat0 [AS,KS], seat1 [2C,3D]
        "4H", // burn 1
        "QS", "JS", "TS", // flop
        "5H", // burn 2
        "7H", // turn
        "6H", // burn 3
        "8D", // river
    ])
}

fn all_in_top() -> Vec<Card> {
    cards(&[
        "AS", "KD", "AC", "KC", // seat0 [AS,AC], seat1 [KD,KC]
        "2C", // burn 1
        "2H", "3D", "4S", // flop
        "5C", // burn 2
        "7C", // turn
        "6C", // burn 3
        "9H", // river
    ])
}

fn total_chips(game: &Game) -> u32 {
    game.stack(Seat::Zero) + game.stack(Seat::One) + game.pot()
}

fn assert_conserved(game: &Game, total: u32) {
    assert_eq!(total_chips(game), total, "chips must be conserved");
}

fn check_hand_complete_and_showdown(game: &Game) {
    assert!(game.is_hand_complete());
    assert!(game.is_complete());
    assert_eq!(game.current_player(), None);
    assert_eq!(game.pot(), 0);
    assert!(game.legal_actions().contains(Action::NextHand));
}

#[test]
fn defaults_and_initial_state() {
    let config = Config::new(0);
    let game = Game::new(config).unwrap();

    assert_eq!(game.config(), &config);
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.hand_seed(), 0);
    assert_eq!(game.seed(), 0);
    assert_eq!(game.rng_state(), 0x850D_3FF4_5BD6_B82F);
    assert_eq!(game.button(), Seat::Zero);
    assert_eq!(game.small_blind_seat(), Seat::Zero);
    assert_eq!(game.big_blind_seat(), Seat::One);
    assert_eq!(game.blinds(), (1, 2));
    assert_eq!(game.small_blind(), 1);
    assert_eq!(game.big_blind(), 2);
    assert_eq!(game.small_bet(), 1);
    assert_eq!(game.big_bet(), 2);
    assert_eq!(game.max_raises(), 4);

    assert_eq!(game.street(), Street::Preflop);
    assert_eq!(game.phase(), Phase::Betting(Street::Preflop));
    assert!(!game.is_hand_complete());
    assert!(!game.is_match_over());
    assert!(!game.is_match_complete());
    assert_eq!(game.match_winner(), None);
    assert_eq!(game.current_player(), Some(Seat::Zero));

    assert_eq!(game.stacks(), [199, 198]);
    assert_eq!(game.stack(Seat::Zero), 199);
    assert_eq!(game.stack(Seat::One), 198);
    assert_eq!(game.pot(), 3);
    assert_eq!(game.committed(Seat::Zero), 1);
    assert_eq!(game.committed(Seat::One), 2);
    assert_conserved(&game, 400);

    assert_eq!(game.hole_cards(Seat::Zero), [card("JH"), card("5H")]);
    assert_eq!(game.hole_cards(Seat::One), [card("AC"), card("7D")]);
    assert_eq!(game.hole_cards(Seat::Zero).map(Card::index), [35, 29]);
    assert_eq!(game.hole_cards(Seat::One).map(Card::index), [12, 18]);
    assert!(game.board().is_empty());
    assert_eq!(game.remaining_deck().len(), 48);
    assert_eq!(game.deck().len(), 48);

    let zero = game.player(Seat::Zero);
    assert_eq!(zero.seat(), Seat::Zero);
    assert_eq!(zero.stack(), 199);
    assert_eq!(zero.committed(), 1);
    assert_eq!(zero.street_committed(), 1);
    assert_eq!(zero.hole_cards(), [card("JH"), card("5H")]);
    assert!(!zero.is_folded());
    assert!(!zero.is_all_in());
    assert_eq!(game.players(), [zero, game.player(Seat::One)]);

    assert_eq!(game.current_bet(), 2);
    assert_eq!(game.bet_size(), 1);
    assert_eq!(game.bet_units(), 1);
    assert_eq!(game.to_call(), 1);
    assert_eq!(game.to_call_for(Seat::Zero), 1);
    assert_eq!(game.to_call_for(Seat::One), 0);

    let betting = game.betting_state();
    assert_eq!(betting.street, Street::Preflop);
    assert_eq!(betting.bet_size, 1);
    assert_eq!(betting.current_bet, 2);
    assert_eq!(betting.to_call, 1);
    assert_eq!(betting.bet_units, 1);
    assert_eq!(betting.max_raises, 4);
    assert_eq!(betting.bet_units_remaining(), 3);
    assert_eq!(betting.street_committed, [1, 2]);
    assert_eq!(betting.needs_to_act, [true, true]);

    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call, Action::Raise]
    );
    assert!(game.hand_result().is_none());
    assert!(game.result().is_none());
    assert_eq!(game.winner(), None);
    assert_eq!(game.winners(), [false, false]);
}

#[test]
fn golden_deals_seed_zero_and_seed_42() {
    let mut game = Game::new(Config::new(0)).unwrap();
    assert_eq!(game.rng_state(), 0x850D_3FF4_5BD6_B82F);
    assert_eq!(game.hole_cards(Seat::Zero), [card("JH"), card("5H")]);
    assert_eq!(game.hole_cards(Seat::One), [card("AC"), card("7D")]);

    game.apply(Action::Call).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.board(), cards(&["8H", "5C", "AS"]));
    assert_eq!(game.remaining_deck().len(), 44);

    game.apply(Action::Check).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.street(), Street::Turn);
    assert_eq!(game.board(), cards(&["8H", "5C", "AS", "QS"]));
    assert_eq!(game.remaining_deck().len(), 42);

    game.apply(Action::Check).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.street(), Street::River);
    assert_eq!(game.board(), cards(&["8H", "5C", "AS", "QS", "TS"]));
    assert_eq!(game.remaining_deck().len(), 40);

    // Burn cards are removed from the deck and never appear on the board.
    for burn in cards(&["6S", "7H", "8D"]) {
        assert!(!game.board().contains(&burn));
        assert!(!game.remaining_deck().contains(&burn));
    }

    // Check down the river: seat 1's pair of aces beats seat 0's pair of fives.
    game.apply(Action::Check).unwrap();
    let event = game.apply(Action::Check).unwrap();
    assert!(matches!(
        event,
        Event::Check {
            seat: Seat::Zero,
            street: Street::River,
            street_complete: true
        }
    ));
    let result = game.hand_result().unwrap();
    assert_eq!(result.pot, 4);
    assert_eq!(result.awards, [0, 4]);
    assert_eq!(result.winner(), Some(Seat::One));
    assert!(result.is_showdown());
    assert!(!result.is_split());
    let showdown = result.showdown.unwrap();
    assert_eq!(showdown.hands[0].value.category(), HandCategory::OnePair);
    assert_eq!(showdown.hands[0].value.kickers(), [3, 12, 10, 9, 0]);
    assert_eq!(showdown.hands[1].value.category(), HandCategory::OnePair);
    assert_eq!(showdown.hands[1].value.kickers(), [12, 10, 8, 6, 0]);
    assert_eq!(game.stacks(), [198, 202]);
    assert_eq!(game.winner(), Some(Seat::One));
    assert_eq!(game.winners(), [false, true]);
    assert_conserved(&game, 400);

    // Seed 42 is a separate golden deal.
    let mut game = Game::new(Config::new(42)).unwrap();
    assert_eq!(game.rng_state(), 0x850D_3FF4_5BD6_B859);
    assert_eq!(game.hole_cards(Seat::Zero), [card("JC"), card("TC")]);
    assert_eq!(game.hole_cards(Seat::One), [card("QC"), card("KH")]);
    game.apply(Action::Call).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.board(), cards(&["4C", "KC", "QD"]));
    game.apply(Action::Check).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.board(), cards(&["4C", "KC", "QD", "KS"]));
    game.apply(Action::Check).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.board(), cards(&["4C", "KC", "QD", "KS", "6H"]));
    assert_eq!(game.remaining_deck().len(), 40);
    for burn in cards(&["TH", "TD", "7C"]) {
        assert!(!game.board().contains(&burn));
        assert!(!game.remaining_deck().contains(&burn));
    }
}

#[test]
fn shuffled_deck_and_from_deck_reproduce_new_game() {
    for seed in [0u64, 7, 42, 0xDEAD_BEEF_CAFE_BABE] {
        let config = Config::new(seed);
        let fresh = Game::new(config).unwrap();

        let deck = shuffled_deck(seed);
        assert_eq!(deck.len(), 52);
        let from_deck = Game::from_deck(config, deck.clone()).unwrap();
        assert_eq!(from_deck, fresh);
        assert_eq!(from_deck.state_hash(), fresh.state_hash());

        let from_permutation = Game::from_permutation(config, deck.cards()).unwrap();
        assert_eq!(from_permutation, fresh);
        assert_eq!(from_permutation.state_hash(), fresh.state_hash());
    }

    let fresh_deck = shuffled_deck(0);
    assert_eq!(fresh_deck.cards().last(), Some(&card("JH")));
    assert_eq!(fresh_deck.len(), 52);
}

#[test]
fn setup_validation_errors() {
    assert_eq!(
        Game::new(Config::new(0).with_max_raises(0)).unwrap_err(),
        ConfigError::MaxRaisesZero
    );
    assert_eq!(
        Game::from_deck(Config::new(0), Deck::euchre()).unwrap_err(),
        SetupError::DeckLength { len: 24 }
    );
    let duplicate = [card("AS"); 52];
    assert_eq!(
        Game::from_permutation(Config::new(0), &duplicate).unwrap_err(),
        SetupError::DuplicateCard(card("AS"))
    );
    assert_eq!(
        Game::from_permutation(Config::new(0), &cards(&["AS", "KS"])).unwrap_err(),
        SetupError::DeckLength { len: 2 }
    );
    assert_eq!(
        Game::from_deck(Config::new(0).with_blinds(3, 2), Deck::standard()).unwrap_err(),
        SetupError::Config(ConfigError::SmallBlindExceedsBigBlind {
            small_blind: 3,
            big_blind: 2
        })
    );
}

#[test]
fn preflop_fold_returns_uncalled_blind_and_awards_matched_pot() {
    let mut game = Game::new(Config::new(0)).unwrap();
    let event = game.apply_as(Seat::Zero, Action::Fold).unwrap();
    let expected_result = game.hand_result().unwrap();
    assert_eq!(
        event,
        Event::Fold {
            seat: Seat::Zero,
            street: Street::Preflop,
            result: expected_result
        }
    );
    assert_eq!(expected_result.hand_number, 1);
    assert_eq!(expected_result.pot, 2);
    assert_eq!(expected_result.awards, [0, 2]);
    assert_eq!(expected_result.folded, Some(Seat::Zero));
    assert_eq!(expected_result.showdown, None);
    assert_eq!(expected_result.odd_chip, None);
    assert_eq!(expected_result.winner(), Some(Seat::One));
    assert_eq!(expected_result.winners(), [false, true]);
    assert!(!expected_result.is_split());
    assert!(expected_result.is_fold());
    assert!(!expected_result.is_showdown());

    // Seat 0 loses the 1-chip small blind; seat 1's uncalled extra blind chip
    // is returned before the 2-chip matched pot is awarded.
    assert_eq!(game.stacks(), [199, 201]);
    assert_eq!(game.pot(), 0);
    assert!(game.player(Seat::Zero).is_folded());
    assert!(!game.player(Seat::One).is_folded());
    assert_eq!(game.current_player(), None);
    assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
    assert_eq!(game.hand_result(), Some(expected_result));
    assert_eq!(game.winner(), Some(Seat::One));
    assert_eq!(game.winners(), [false, true]);
    assert!(!game.is_match_over());
    assert_conserved(&game, 400);
    check_hand_complete_and_showdown(&game);
}

#[test]
fn preflop_call_gives_big_blind_option_then_flop_order() {
    let mut game = game_with_top(Config::new(5), &sample_top());
    assert_eq!(game.hole_cards(Seat::Zero), [card("2C"), card("4H")]);
    assert_eq!(game.hole_cards(Seat::One), [card("3D"), card("5S")]);
    assert_eq!(game.to_call(), 1);

    let call = game.apply(Action::Call).unwrap();
    assert_eq!(
        call,
        Event::Call {
            seat: Seat::Zero,
            street: Street::Preflop,
            amount: 1,
            all_in: false,
            street_complete: false
        }
    );
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.to_call(), 0);
    assert_eq!(game.stacks(), [198, 198]);
    assert_eq!(game.pot(), 4);
    assert_eq!(game.street(), Street::Preflop);
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Check, Action::Raise]
    );
    assert_conserved(&game, 400);

    let check = game.apply_as(Seat::One, Action::Check).unwrap();
    assert_eq!(
        check,
        Event::Check {
            seat: Seat::One,
            street: Street::Preflop,
            street_complete: true
        }
    );
    assert_eq!(game.street(), Street::Flop);
    assert_eq!(game.phase(), Phase::Betting(Street::Flop));
    assert_eq!(game.board(), cards(&["7D", "8H", "9S"]));
    assert_eq!(game.hole_cards(Seat::Zero), [card("2C"), card("4H")]);
    assert_eq!(game.remaining_deck().len(), 44);
    // Big blind (seat 1) acts first postflop.
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.current_bet(), 0);
    assert_eq!(game.bet_units(), 0);
    assert_eq!(game.to_call(), 0);
    assert_eq!(game.player(Seat::Zero).street_committed(), 0);
    assert_eq!(game.player(Seat::One).street_committed(), 0);
    assert_eq!(game.player(Seat::Zero).committed(), 2);
    assert_eq!(game.betting_state().needs_to_act, [true, true]);
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Check, Action::Bet]
    );

    // Seat 1 checks; seat 0 (button) acts second postflop.
    game.apply(Action::Check).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    let flop_check = game.apply(Action::Check).unwrap();
    assert_eq!(
        flop_check,
        Event::Check {
            seat: Seat::Zero,
            street: Street::Flop,
            street_complete: true
        }
    );
    assert_eq!(game.street(), Street::Turn);
    assert_eq!(game.board(), cards(&["7D", "8H", "9S", "JD"]));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.remaining_deck().len(), 42);
}

#[test]
fn folding_when_check_is_available_awards_the_matched_pot() {
    let mut game = game_with_top(Config::new(5), &sample_top());
    game.apply(Action::Call).unwrap();
    assert_eq!(game.current_player(), Some(Seat::One));
    let event = game.apply(Action::Fold).unwrap();
    let result = game.hand_result().unwrap();
    assert_eq!(
        event,
        Event::Fold {
            seat: Seat::One,
            street: Street::Preflop,
            result
        }
    );
    assert_eq!(result.pot, 4);
    assert_eq!(result.awards, [4, 0]);
    assert_eq!(result.folded, Some(Seat::One));
    assert_eq!(game.stacks(), [202, 198]);
    assert_eq!(game.winner(), Some(Seat::Zero));
    assert_conserved(&game, 400);
}

#[test]
fn street_betting_progresses_through_turn_and_river_big_bets() {
    let mut game = game_with_top(Config::new(11), &sample_top());
    game.apply(Action::Call).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.bet_size(), 1);
    game.apply(Action::Check).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.street(), Street::Turn);
    assert_eq!(game.bet_size(), 2);
    assert_eq!(game.current_player(), Some(Seat::One));

    let bet = game.apply(Action::Bet).unwrap();
    assert_eq!(
        bet,
        Event::Bet {
            seat: Seat::One,
            street: Street::Turn,
            amount: 2,
            to: 2,
            all_in: false
        }
    );
    assert_eq!(game.current_bet(), 2);
    assert_eq!(game.bet_units(), 1);
    assert_eq!(game.pot(), 6);
    assert_eq!(game.stacks(), [198, 196]);
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call, Action::Raise]
    );
    let call = game.apply(Action::Call).unwrap();
    assert_eq!(
        call,
        Event::Call {
            seat: Seat::Zero,
            street: Street::Turn,
            amount: 2,
            all_in: false,
            street_complete: true
        }
    );
    assert_eq!(game.street(), Street::River);
    assert_eq!(game.board(), cards(&["7D", "8H", "9S", "JD", "KS"]));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.bet_size(), 2);
    assert_eq!(game.pot(), 8);
    assert_eq!(game.stacks(), [196, 196]);
    assert_eq!(game.remaining_deck().len(), 40);

    game.apply(Action::Bet).unwrap();
    assert_eq!(game.pot(), 10);
    game.apply(Action::Call).unwrap();
    let result = game.hand_result().unwrap();
    assert_eq!(result.pot, 12);
    assert_eq!(result.awards, [6, 6]);
    assert!(result.is_split());
    assert_eq!(result.winner(), None);
    assert_eq!(result.winners(), [true, true]);
    assert_eq!(result.odd_chip, None);
    assert_eq!(game.stacks(), [200, 200]);
    assert_eq!(game.street(), Street::River);
    assert_conserved(&game, 400);
}

#[test]
fn raise_cap_counts_total_bet_units_per_street() {
    let mut game = game_with_top(Config::new(3), &sample_top());
    let before = game.state_hash();

    let raise = game.apply(Action::Raise).unwrap();
    assert_eq!(
        raise,
        Event::Raise {
            seat: Seat::Zero,
            street: Street::Preflop,
            amount: 2,
            to: 3,
            all_in: false
        }
    );
    assert_eq!(game.current_bet(), 3);
    assert_eq!(game.bet_units(), 2);
    assert_eq!(game.stacks(), [197, 198]);
    assert_eq!(game.pot(), 5);

    game.apply(Action::Raise).unwrap(); // seat 1 raises to 4
    assert_eq!(game.current_bet(), 4);
    assert_eq!(game.bet_units(), 3);
    assert_eq!(game.stacks(), [197, 196]);

    game.apply(Action::Raise).unwrap(); // seat 0 raises to 5 (unit 4)
    assert_eq!(game.current_bet(), 5);
    assert_eq!(game.bet_units(), 4);
    assert_eq!(game.stacks(), [195, 196]);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call]
    );
    assert_eq!(game.betting_state().bet_units_remaining(), 0);

    let capped_hash = game.state_hash();
    assert_eq!(
        game.apply(Action::Raise),
        Err(Reject::IllegalAction {
            action: Action::Raise
        })
    );
    assert_eq!(game.state_hash(), capped_hash);

    game.apply(Action::Call).unwrap();
    assert_eq!(game.street(), Street::Flop);
    assert_eq!(game.pot(), 10);
    assert_eq!(game.stacks(), [195, 195]);
    assert_eq!(game.bet_units(), 0);
    assert_ne!(game.state_hash(), before);

    // Flop has its own fresh cap of four units (bet + three raises).
    game.apply(Action::Bet).unwrap(); // unit 1
    assert_eq!(game.bet_units(), 1);
    game.apply(Action::Raise).unwrap(); // unit 2
    assert_eq!(game.bet_units(), 2);
    game.apply(Action::Raise).unwrap(); // unit 3
    assert_eq!(game.bet_units(), 3);
    game.apply(Action::Raise).unwrap(); // unit 4
    assert_eq!(game.bet_units(), 4);
    assert_eq!(game.current_bet(), 4);
    assert_eq!(game.stacks(), [191, 192]);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call]
    );
    game.apply(Action::Call).unwrap();
    assert_eq!(game.street(), Street::Turn);
    assert_eq!(game.pot(), 18);
    assert_eq!(game.stacks(), [191, 191]);
    assert_eq!(game.bet_units(), 0);
    assert_eq!(game.betting_state().bet_units_remaining(), 4);
    assert_conserved(&game, 400);
}

#[test]
fn custom_cap_zero_and_one_are_validated_and_enforced() {
    // max_raises = 1 means only the opening blind/bet unit is allowed.
    let config = Config::new(2).with_max_raises(1);
    let mut game = game_with_top(config, &sample_top());
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call]
    );
    assert_eq!(
        game.apply(Action::Raise),
        Err(Reject::IllegalAction {
            action: Action::Raise
        })
    );
    game.apply(Action::Call).unwrap();
    game.apply(Action::Check).unwrap();
    // Postflop the opening bet is unit 1, so no raise is allowed after it.
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Check, Action::Bet]
    );
    game.apply(Action::Bet).unwrap();
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call]
    );
    assert_eq!(
        game.apply(Action::Raise),
        Err(Reject::IllegalAction {
            action: Action::Raise
        })
    );
}

#[test]
fn equal_blinds_preflop_check_and_raise_option() {
    let config = Config::new(4).with_starting_stack(20).with_blinds(1, 1);
    let mut game = game_with_top(config, &sample_top());
    assert_eq!(game.pot(), 2);
    assert_eq!(game.stacks(), [19, 19]);
    assert_eq!(game.to_call(), 0);
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Check, Action::Raise]
    );
    game.apply(Action::Check).unwrap();
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Check, Action::Raise]
    );
    let raise = game.apply(Action::Raise).unwrap();
    assert_eq!(
        raise,
        Event::Raise {
            seat: Seat::One,
            street: Street::Preflop,
            amount: 1,
            to: 2,
            all_in: false
        }
    );
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call, Action::Raise]
    );
    assert_eq!(game.to_call(), 1);
    game.apply(Action::Call).unwrap();
    assert_eq!(game.street(), Street::Flop);
    assert_eq!(game.pot(), 4);
    assert_eq!(game.stacks(), [18, 18]);
}

#[test]
fn all_in_full_raises_run_out_board_and_bust_opponent() {
    let config = Config::new(1)
        .with_starting_stack(6)
        .with_blinds(1, 2)
        .with_bets(2, 4);
    let mut game = game_with_top(config, &all_in_top());
    assert_eq!(game.hole_cards(Seat::Zero), [card("AS"), card("AC")]);
    assert_eq!(game.hole_cards(Seat::One), [card("KD"), card("KC")]);
    assert_eq!(game.stacks(), [5, 4]);
    assert_eq!(game.pot(), 3);
    assert_eq!(game.bet_size(), 2);

    let raise_zero = game.apply(Action::Raise).unwrap();
    assert_eq!(
        raise_zero,
        Event::Raise {
            seat: Seat::Zero,
            street: Street::Preflop,
            amount: 3,
            to: 4,
            all_in: false
        }
    );
    assert_eq!(game.stacks(), [2, 4]);
    assert_eq!(game.pot(), 6);

    let raise_one = game.apply(Action::Raise).unwrap();
    assert_eq!(
        raise_one,
        Event::Raise {
            seat: Seat::One,
            street: Street::Preflop,
            amount: 4,
            to: 6,
            all_in: true
        }
    );
    assert!(game.player(Seat::One).is_all_in());
    assert_eq!(game.stacks(), [2, 0]);
    assert_eq!(game.pot(), 10);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    // Opponent is all-in: no raise is legal, only fold or call.
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call]
    );
    assert_eq!(game.to_call(), 2);

    let call = game.apply(Action::Call).unwrap();
    assert_eq!(
        call,
        Event::Call {
            seat: Seat::Zero,
            street: Street::Preflop,
            amount: 2,
            all_in: true,
            street_complete: true
        }
    );
    assert!(game.is_hand_complete());
    assert_eq!(game.street(), Street::River);
    assert_eq!(game.board(), cards(&["2H", "3D", "4S", "7C", "9H"]));
    assert_eq!(game.remaining_deck().len(), 40);
    for burn in cards(&["2C", "5C", "6C"]) {
        assert!(!game.board().contains(&burn));
        assert!(!game.remaining_deck().contains(&burn));
    }

    let result = game.hand_result().unwrap();
    assert_eq!(result.pot, 12);
    assert_eq!(result.awards, [12, 0]);
    assert_eq!(result.folded, None);
    assert!(result.is_showdown());
    let showdown = result.showdown.unwrap();
    assert_eq!(
        showdown.board,
        [card("2H"), card("3D"), card("4S"), card("7C"), card("9H")]
    );
    assert_eq!(showdown.hands[0].seat, Seat::Zero);
    assert_eq!(showdown.hands[0].hole_cards, [card("AS"), card("AC")]);
    assert_eq!(showdown.hands[0].value.category(), HandCategory::OnePair);
    assert_eq!(showdown.hands[0].value.kickers(), [12, 7, 5, 2, 0]);
    assert_eq!(showdown.hands[1].seat, Seat::One);
    assert_eq!(showdown.hands[1].hole_cards, [card("KD"), card("KC")]);
    assert_eq!(showdown.hands[1].value.category(), HandCategory::OnePair);
    assert_eq!(showdown.hands[1].value.kickers(), [11, 7, 5, 2, 0]);

    assert_eq!(game.stacks(), [12, 0]);
    assert_eq!(game.winner(), Some(Seat::Zero));
    assert_eq!(game.winners(), [true, false]);
    assert_eq!(game.pot(), 0);
    assert!(game.is_match_over());
    assert!(game.is_match_complete());
    assert_eq!(game.match_winner(), Some(Seat::Zero));
    assert!(game.legal_actions().is_empty());
    assert_eq!(game.apply(Action::NextHand), Err(Reject::MatchOver));
    assert_eq!(game.apply(Action::Fold), Err(Reject::HandComplete));
    assert_eq!(game.start_next_hand(99), Err(Reject::MatchOver));
    assert_eq!(game.stacks(), [12, 0]);
    assert_eq!(game.hand_number(), 1);
}

#[test]
fn short_all_in_call_refunds_excess_and_runs_out() {
    let config = Config::new(8)
        .with_starting_stack(5)
        .with_blinds(1, 2)
        .with_bets(2, 4);
    let mut game = game_with_top(config, &sample_top());
    assert_conserved(&game, 10);

    // Hand 1: button folds the small blind, leaving stacks [4, 6].
    game.apply(Action::Fold).unwrap();
    assert_eq!(game.stacks(), [4, 6]);
    assert_eq!(game.hand_result().unwrap().pot, 2);

    // Hand 2: button rotates to seat 1 (stack 6); seat 0 has 4.
    let event = game.start_next_hand(9).unwrap();
    assert_eq!(
        event,
        Event::NextHand {
            hand_number: 2,
            button: Seat::One,
            seed: 9
        }
    );
    assert_eq!(game.button(), Seat::One);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.stacks(), [2, 5]);
    assert_eq!(game.pot(), 3);

    // Preflop: SB (seat 1) calls, BB (seat 0) checks.
    game.apply(Action::Call).unwrap();
    assert_eq!(game.stacks(), [2, 4]);
    assert_eq!(game.pot(), 4);
    game.apply(Action::Check).unwrap();
    assert_eq!(game.street(), Street::Flop);
    // Postflop order starts with seat 0 (big blind / non-button).
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Check, Action::Bet]
    );

    // Flop checks through.
    game.apply(Action::Check).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.street(), Street::Turn);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.stacks(), [2, 4]);
    assert_eq!(game.pot(), 4);
    // Seat 0 has only 2 chips, less than the 4-chip big bet: no bet is legal.
    assert_eq!(game.bet_size(), 4);
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Check]
    );
    game.apply(Action::Check).unwrap();

    // Seat 1 bets the full 4-chip big bet with their entire stack.
    let bet = game.apply(Action::Bet).unwrap();
    assert_eq!(
        bet,
        Event::Bet {
            seat: Seat::One,
            street: Street::Turn,
            amount: 4,
            to: 4,
            all_in: true
        }
    );
    assert_eq!(game.stacks(), [2, 0]);
    assert_eq!(game.pot(), 8);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call]
    );
    assert_eq!(game.to_call(), 4);

    // Seat 0 calls all-in for 2. Seat 1's uncalled 2-chip excess is returned.
    let call = game.apply(Action::Call).unwrap();
    assert_eq!(
        call,
        Event::Call {
            seat: Seat::Zero,
            street: Street::Turn,
            amount: 2,
            all_in: true,
            street_complete: true
        }
    );
    assert!(game.is_hand_complete());
    assert_eq!(game.street(), Street::River);
    assert_eq!(game.board().len(), 5);
    let result = game.hand_result().unwrap();
    assert_eq!(result.pot, 8);
    assert_eq!(result.awards[0] + result.awards[1], 8);
    assert_eq!(result.folded, None);
    assert!(result.is_showdown());
    assert_eq!(result.odd_chip, None);
    let showdown = result.showdown.unwrap();
    assert!(showdown.hands[0].value != showdown.hands[1].value || result.is_split());
    if showdown.hands[0].value == showdown.hands[1].value {
        assert_eq!(result.awards, [4, 4]);
        assert_eq!(game.stacks(), [4, 6]);
        assert!(!game.is_match_over());
    } else if showdown.hands[0].value > showdown.hands[1].value {
        assert_eq!(result.awards, [8, 0]);
        assert_eq!(game.stacks(), [8, 2]);
        assert!(!game.is_match_over());
    } else {
        assert_eq!(result.awards, [0, 8]);
        assert_eq!(game.stacks(), [0, 10]);
        assert!(game.is_match_over());
        assert_eq!(game.match_winner(), Some(Seat::One));
    }
    assert_eq!(game.pot(), 0);
    assert_conserved(&game, 10);
}

#[test]
fn showdown_split_pot_on_tie() {
    let top = cards(&[
        "2C", "4C", "3D", "5D", // hole: seat0 [2C,3D], seat1 [4C,5D]
        "6H", // burn 1
        "TC", "JD", "QH", // flop
        "7S", // burn 2
        "KS", // turn
        "8C", // burn 3
        "AC", // river
    ]);
    let mut game = game_with_top(Config::new(13), &top);
    assert_eq!(game.hole_cards(Seat::Zero), [card("2C"), card("3D")]);
    assert_eq!(game.hole_cards(Seat::One), [card("4C"), card("5D")]);

    game.apply(Action::Call).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.board(), cards(&["TC", "JD", "QH"]));
    for _ in 0..3 {
        game.apply(Action::Check).unwrap();
        game.apply(Action::Check).unwrap();
    }
    assert!(game.is_hand_complete());
    assert_eq!(game.board(), cards(&["TC", "JD", "QH", "KS", "AC"]));
    let result = game.hand_result().unwrap();
    assert_eq!(result.pot, 4);
    assert_eq!(result.awards, [2, 2]);
    assert!(result.is_split());
    assert_eq!(result.winner(), None);
    assert_eq!(result.winners(), [true, true]);
    assert_eq!(result.folded, None);
    assert_eq!(result.odd_chip, None);
    let showdown = result.showdown.unwrap();
    assert_eq!(showdown.hands[0].value.category(), HandCategory::Straight);
    assert_eq!(showdown.hands[0].value.kickers(), [12, 0, 0, 0, 0]);
    assert_eq!(showdown.hands[0].value, showdown.hands[1].value);
    assert_eq!(game.stacks(), [200, 200]);
    assert!(!game.is_match_over());
    assert_conserved(&game, 400);
}

#[test]
fn showdown_winner_with_best_five_and_revealed_hole_cards() {
    let mut game = game_with_top(Config::new(21), &royal_top());
    game.apply(Action::Call).unwrap();
    game.apply(Action::Check).unwrap();
    for _ in 0..3 {
        game.apply(Action::Check).unwrap();
        game.apply(Action::Check).unwrap();
    }
    let result = game.hand_result().unwrap();
    assert_eq!(result.pot, 4);
    assert_eq!(result.awards, [4, 0]);
    assert_eq!(result.winner(), Some(Seat::Zero));
    let Showdown { board, hands } = result.showdown.unwrap();
    assert_eq!(
        board,
        [card("QS"), card("JS"), card("TS"), card("7H"), card("8D")]
    );
    assert_eq!(hands[0].hole_cards, [card("AS"), card("KS")]);
    assert_eq!(hands[0].value.category(), HandCategory::StraightFlush);
    assert_eq!(hands[0].value.kickers(), [12, 0, 0, 0, 0]);
    assert_eq!(
        hands[0].best_five,
        [card("AS"), card("KS"), card("QS"), card("JS"), card("TS")]
    );
    assert_eq!(hands[1].hole_cards, [card("2C"), card("3D")]);
    assert_eq!(hands[1].value.category(), HandCategory::HighCard);
    assert_eq!(hands[1].value.kickers(), [10, 9, 8, 6, 5]);
    assert_eq!(game.stacks(), [202, 198]);
    assert_eq!(result.showdown_hand(Seat::Zero), Some(hands[0]));
    assert_eq!(result.showdown_hand(Seat::One), Some(hands[1]));
    assert_conserved(&game, 400);
}

#[test]
fn masked_view_redacts_opponent_hole_cards_and_hidden_state() {
    let seed = 0xDEAD_BEEF_CAFE_BABE;
    let config = Config::new(seed);
    let mut game = game_with_top(config, &royal_top());
    let zero_cards = game.hole_cards(Seat::Zero);
    let one_cards = game.hole_cards(Seat::One);
    assert_eq!(zero_cards, [card("AS"), card("KS")]);
    assert_eq!(one_cards, [card("2C"), card("3D")]);

    let view_zero = game.masked_view(Seat::Zero);
    assert_eq!(view_zero, game.masked_view(Seat::Zero));
    assert_eq!(view_zero.viewer, Seat::Zero);
    assert_eq!(view_zero.hand_number, 1);
    assert_eq!(view_zero.street, Street::Preflop);
    assert_eq!(view_zero.phase, Phase::Betting(Street::Preflop));
    assert_eq!(view_zero.button, Seat::Zero);
    assert_eq!(view_zero.small_blind, 1);
    assert_eq!(view_zero.big_blind, 2);
    assert_eq!(view_zero.small_bet, 1);
    assert_eq!(view_zero.big_bet, 2);
    assert_eq!(view_zero.max_raises, 4);
    assert_eq!(view_zero.board_len, 0);
    assert_eq!(view_zero.board, [None; 5]);
    assert_eq!(view_zero.board_cards(), [None; 5]);
    assert_eq!(view_zero.hole_cards(), zero_cards);
    assert_eq!(view_zero.viewer_hole_cards, zero_cards);
    assert_eq!(view_zero.opponent_hole_count, 2);
    assert_eq!(view_zero.opponent_seat(), Seat::One);
    assert_eq!(view_zero.stacks, [199, 198]);
    assert_eq!(view_zero.stack(Seat::One), 198);
    assert_eq!(view_zero.committed, [1, 2]);
    assert_eq!(view_zero.street_committed, [1, 2]);
    assert_eq!(view_zero.pot, 3);
    assert_eq!(view_zero.current_bet, 2);
    assert_eq!(view_zero.to_call, 1);
    assert_eq!(view_zero.bet_units, 1);
    assert_eq!(view_zero.current_player, Some(Seat::Zero));
    assert_eq!(
        view_zero.legal_actions.as_slice(),
        &[Action::Fold, Action::Call, Action::Raise]
    );
    assert_eq!(view_zero.legal_actions, game.legal_actions());
    assert_eq!(view_zero.viewer_legal_actions(), game.legal_actions());
    assert!(!view_zero.is_hand_complete);
    assert!(!view_zero.is_match_over);
    assert_eq!(view_zero.match_winner, None);
    assert_eq!(view_zero.hand_result, None);
    assert_eq!(view_zero.small_blind_seat(), Seat::Zero);
    assert_eq!(view_zero.big_blind_seat(), Seat::One);

    assert_eq!(
        view_zero.opponent_hole_cards(),
        [HoleCardView::Hidden, HoleCardView::Hidden]
    );
    assert_eq!(
        view_zero.seat_hole_cards(Seat::Zero),
        [
            HoleCardView::Visible(card("AS")),
            HoleCardView::Visible(card("KS"))
        ]
    );
    assert_eq!(
        view_zero.seat_hole_cards(Seat::One),
        [HoleCardView::Hidden, HoleCardView::Hidden]
    );

    let view_one = game.masked_view(Seat::One);
    assert_eq!(view_one.hole_cards(), one_cards);
    assert_eq!(
        view_one.opponent_hole_cards(),
        [HoleCardView::Hidden, HoleCardView::Hidden]
    );
    assert_eq!(
        view_one.seat_hole_cards(Seat::Zero),
        [HoleCardView::Hidden, HoleCardView::Hidden]
    );
    assert_eq!(
        view_one.seat_hole_cards(Seat::One),
        [
            HoleCardView::Visible(card("2C")),
            HoleCardView::Visible(card("3D"))
        ]
    );
    assert!(view_one.viewer_legal_actions().is_empty());
    assert_eq!(
        view_one.legal_actions.as_slice(),
        &[Action::Fold, Action::Call, Action::Raise]
    );

    // Neither Debug output contains the opponent's hole card values, nor the
    // seed, RNG state, or deck wording.
    let debug_zero = format!("{view_zero:?}");
    for hidden in one_cards {
        assert!(
            !debug_zero.contains(&format!("Card({})", hidden.index())),
            "seat 1 hole card leaked into seat 0 view: {debug_zero}"
        );
    }
    for forbidden in [
        "deck".to_owned(),
        format!("{seed}"),
        format!("0x{seed:x}"),
        format!("{}", game.rng_state()),
        format!("0x{:x}", game.rng_state()),
    ] {
        assert!(
            !debug_zero.contains(&forbidden),
            "hidden value {forbidden} leaked into masked view: {debug_zero}"
        );
    }
    let debug_one = format!("{view_one:?}");
    for hidden in zero_cards {
        assert!(
            !debug_one.contains(&format!("Card({})", hidden.index())),
            "seat 0 hole card leaked into seat 1 view: {debug_one}"
        );
    }

    // Play out the royal-flush showdown. The masked result still hides the
    // opponent's hole cards and opponent's hand value.
    game.apply(Action::Call).unwrap();
    game.apply(Action::Check).unwrap();
    assert_eq!(game.street(), Street::Flop);
    let flop_view = game.masked_view(Seat::Zero);
    assert_eq!(
        flop_view
            .board
            .iter()
            .flatten()
            .copied()
            .collect::<Vec<_>>(),
        cards(&["QS", "JS", "TS"])
    );
    assert_eq!(flop_view.board_len, 3);
    assert_eq!(flop_view.board[3..], [None, None]);
    assert_eq!(flop_view.small_blind_seat(), Seat::Zero);

    for _ in 0..3 {
        game.apply(Action::Check).unwrap();
        game.apply(Action::Check).unwrap();
    }
    assert!(game.is_hand_complete());

    let done_zero = game.masked_view(Seat::Zero);
    assert!(done_zero.is_hand_complete);
    assert_eq!(done_zero.current_player, None);
    assert_eq!(done_zero.pot, 0);
    assert_eq!(done_zero.legal_actions.as_slice(), &[Action::NextHand]);
    assert_eq!(
        done_zero.viewer_legal_actions().as_slice(),
        &[Action::NextHand]
    );
    assert_eq!(
        done_zero
            .board
            .iter()
            .flatten()
            .copied()
            .collect::<Vec<_>>(),
        cards(&["QS", "JS", "TS", "7H", "8D"])
    );
    let masked_zero = done_zero.hand_result.unwrap();
    assert_eq!(masked_zero.hand_number, 1);
    assert_eq!(masked_zero.pot, 4);
    assert_eq!(masked_zero.awards, [4, 0]);
    assert_eq!(masked_zero.folded, None);
    assert!(masked_zero.is_showdown);
    assert!(!masked_zero.is_split());
    assert_eq!(masked_zero.winners, [true, false]);
    assert_eq!(masked_zero.winner(), Some(Seat::Zero));
    assert!(masked_zero.won(Seat::Zero));
    assert!(!masked_zero.won(Seat::One));
    assert_eq!(
        masked_zero.viewer_hand_value.unwrap().category(),
        HandCategory::StraightFlush
    );
    assert_eq!(masked_zero.odd_chip, None);
    assert_eq!(
        done_zero.opponent_hole_cards(),
        [HoleCardView::Hidden, HoleCardView::Hidden]
    );
    assert_eq!(
        done_zero.seat_hole_cards(Seat::Zero),
        [
            HoleCardView::Visible(card("AS")),
            HoleCardView::Visible(card("KS"))
        ]
    );

    let done_one = game.masked_view(Seat::One);
    let masked_one = done_one.hand_result.unwrap();
    assert_eq!(masked_one.winner(), Some(Seat::Zero));
    assert_eq!(masked_one.winners, [true, false]);
    assert_eq!(
        masked_one.viewer_hand_value.unwrap().category(),
        HandCategory::HighCard
    );
    assert_eq!(
        done_one.opponent_hole_cards(),
        [HoleCardView::Hidden, HoleCardView::Hidden]
    );
    let debug_done_zero = format!("{done_zero:?}");
    for hidden in one_cards {
        assert!(!debug_done_zero.contains(&format!("Card({})", hidden.index())));
    }
    let debug_done_one = format!("{done_one:?}");
    for hidden in zero_cards {
        assert!(!debug_done_one.contains(&format!("Card({})", hidden.index())));
    }

    // The full game still exposes the revealed showdown hole cards.
    let full = game.hand_result().unwrap();
    let showdown = full.showdown.unwrap();
    assert_eq!(showdown.hands[0].hole_cards, zero_cards);
    assert_eq!(showdown.hands[1].hole_cards, one_cards);
}

#[test]
fn rejections_do_not_mutate_state() {
    let mut game = Game::new(Config::new(17)).unwrap();
    let initial = game.state_hash();

    assert_eq!(
        game.apply_as(Seat::One, Action::Call),
        Err(Reject::WrongPlayer {
            expected: Seat::Zero,
            actual: Seat::One
        })
    );
    assert_eq!(game.state_hash(), initial);
    assert_eq!(
        game.apply(Action::Bet),
        Err(Reject::IllegalAction {
            action: Action::Bet
        })
    );
    assert_eq!(game.state_hash(), initial);
    assert_eq!(
        game.apply(Action::Check),
        Err(Reject::IllegalAction {
            action: Action::Check
        })
    );
    assert_eq!(game.state_hash(), initial);
    assert_eq!(game.apply(Action::NextHand), Err(Reject::HandInProgress));
    assert_eq!(game.state_hash(), initial);
    assert_eq!(game.start_next_hand(55), Err(Reject::HandInProgress));
    assert_eq!(game.state_hash(), initial);
    assert_eq!(
        game.apply_as(Seat::One, Action::NextHand),
        Err(Reject::HandInProgress)
    );
    assert_eq!(game.state_hash(), initial);

    game.apply(Action::Call).unwrap();
    let after_call = game.state_hash();
    assert_eq!(
        game.apply_as(Seat::Zero, Action::Check),
        Err(Reject::WrongPlayer {
            expected: Seat::One,
            actual: Seat::Zero
        })
    );
    assert_eq!(game.state_hash(), after_call);
    assert_eq!(
        game.apply(Action::Bet),
        Err(Reject::IllegalAction {
            action: Action::Bet
        })
    );
    assert_eq!(game.state_hash(), after_call);
    game.apply(Action::Check).unwrap();

    // Postflop, facing no bet: call and raise are illegal.
    assert_eq!(
        game.apply(Action::Call),
        Err(Reject::IllegalAction {
            action: Action::Call
        })
    );
    assert_eq!(
        game.apply(Action::Raise),
        Err(Reject::IllegalAction {
            action: Action::Raise
        })
    );
    game.apply(Action::Bet).unwrap();
    let after_bet = game.state_hash();
    // Facing a bet: check and a second bet are illegal.
    assert_eq!(
        game.apply(Action::Check),
        Err(Reject::IllegalAction {
            action: Action::Check
        })
    );
    assert_eq!(
        game.apply(Action::Bet),
        Err(Reject::IllegalAction {
            action: Action::Bet
        })
    );
    assert_eq!(game.state_hash(), after_bet);

    // Fold settles the hand; betting actions are then rejected.
    game.apply(Action::Fold).unwrap();
    let finished = game.state_hash();
    assert_eq!(game.apply(Action::Check), Err(Reject::HandComplete));
    assert_eq!(
        game.apply_as(Seat::One, Action::Fold),
        Err(Reject::HandComplete)
    );
    assert_eq!(game.state_hash(), finished);
}

#[test]
fn blind_all_in_and_match_over_rejections() {
    let config = Config::new(6)
        .with_starting_stack(2)
        .with_blinds(1, 2)
        .with_bets(1, 2);
    let top = cards(&[
        "AS", "2C", "AC", "3D", // seat0 [AS,AC], seat1 [2C,3D]
        "4H", // burn 1
        "QH", "JH", "TH", // flop
        "5H", // burn 2
        "7S", // turn
        "6H", // burn 3
        "8D", // river
    ]);
    let mut game = game_with_top(config, &top);
    // Seat 0 posts 1 (stack 1); seat 1 posts 2 and is all-in immediately.
    assert_eq!(game.stacks(), [1, 0]);
    assert!(game.player(Seat::One).is_all_in());
    assert_eq!(game.pot(), 3);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.to_call(), 1);
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Fold, Action::Call]
    );
    assert!(!game.is_match_over());

    let call = game.apply(Action::Call).unwrap();
    assert_eq!(
        call,
        Event::Call {
            seat: Seat::Zero,
            street: Street::Preflop,
            amount: 1,
            all_in: true,
            street_complete: true
        }
    );
    assert!(game.is_hand_complete());
    assert_eq!(game.stacks(), [4, 0]);
    assert!(game.is_match_over());
    assert_eq!(game.match_winner(), Some(Seat::Zero));
    assert!(game.legal_actions().is_empty());
    assert_eq!(game.apply(Action::NextHand), Err(Reject::MatchOver));
    assert_eq!(game.start_next_hand(0), Err(Reject::MatchOver));
    assert_eq!(game.apply(Action::Fold), Err(Reject::HandComplete));
    assert_eq!(
        game.apply_as(Seat::One, Action::NextHand),
        Err(Reject::MatchOver)
    );
    assert_eq!(game.state_hash(), game.clone().state_hash());
    assert_conserved(&game, 4);
}

#[test]
fn next_hand_rotates_button_and_uses_explicit_or_derived_seeds() {
    let mut game = Game::new(Config::new(0)).unwrap();
    game.apply(Action::Fold).unwrap();
    assert_eq!(game.stacks(), [199, 201]);
    let hash_after_hand1 = game.state_hash();

    let event = game.start_next_hand(77).unwrap();
    assert_eq!(
        event,
        Event::NextHand {
            hand_number: 2,
            button: Seat::One,
            seed: 77
        }
    );
    assert_eq!(event.action(), Action::NextHand);
    assert_eq!(event.seat(), None);
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.hand_seed(), 77);
    assert_eq!(game.button(), Seat::One);
    assert_eq!(game.small_blind_seat(), Seat::One);
    assert_eq!(game.big_blind_seat(), Seat::Zero);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.stacks(), [197, 200]);
    assert_eq!(game.pot(), 3);
    assert_eq!(game.street(), Street::Preflop);
    assert!(!game.is_hand_complete());
    assert_ne!(game.state_hash(), hash_after_hand1);
    assert_conserved(&game, 400);

    let deck = shuffled_deck(77);
    let top: Vec<Card> = deck.cards().iter().rev().copied().take(4).collect();
    assert_eq!(game.hole_cards(Seat::One), [top[0], top[2]]);
    assert_eq!(game.hole_cards(Seat::Zero), [top[1], top[3]]);

    // Seat 1 (button) folds; seat 0 wins the matched pot and stacks even out.
    game.apply(Action::Fold).unwrap();
    assert_eq!(game.stacks(), [200, 200]);
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.hand_result().unwrap().hand_number, 2);
    assert_conserved(&game, 400);

    // Action::NextHand derives the seed for hand 3 from the base seed.
    let expected_seed = hand_seed_for(0, 3);
    assert_ne!(expected_seed, 0);
    let event = game.apply(Action::NextHand).unwrap();
    assert_eq!(
        event,
        Event::NextHand {
            hand_number: 3,
            button: Seat::Zero,
            seed: expected_seed
        }
    );
    assert_eq!(game.hand_number(), 3);
    assert_eq!(game.button(), Seat::Zero);
    assert_eq!(game.hand_seed(), expected_seed);
    assert_eq!(game.rng_state(), {
        let mut rng = SplitMix64::new(expected_seed);
        let mut deck = Deck::standard();
        deck.shuffle(&mut rng);
        rng.state()
    });
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_conserved(&game, 400);

    // apply_as forwards NextHand and ignores the seat argument.
    game.apply(Action::Fold).unwrap();
    let event = game.apply_as(Seat::Zero, Action::NextHand).unwrap();
    assert_eq!(
        event,
        Event::NextHand {
            hand_number: 4,
            button: Seat::One,
            seed: hand_seed_for(0, 4)
        }
    );
    assert_eq!(game.button(), Seat::One);
}

#[test]
fn deterministic_replay_produces_identical_state_and_hash() {
    let config = Config::new(1234);
    let mut first = Game::new(config).unwrap();
    let actions = [
        Action::Raise,
        Action::Call,
        Action::Check,
        Action::Bet,
        Action::Raise,
        Action::Call,
        Action::Check,
        Action::Check,
        Action::Bet,
        Action::Call,
        Action::NextHand,
        Action::Call,
        Action::Fold,
        Action::NextHand,
        Action::Fold,
    ];
    let mut hashes = Vec::new();
    for action in actions {
        assert!(first.apply(action).is_ok(), "action {action} failed");
        hashes.push(first.state_hash());
    }
    assert_eq!(first.hand_number(), 3);

    let mut second = Game::new(config).unwrap();
    for (action, expected_hash) in actions.into_iter().zip(hashes.iter()) {
        second.apply(action).unwrap();
        assert_eq!(second.state_hash(), *expected_hash);
    }
    assert_eq!(second.state_hash(), first.state_hash());
    let clone = first.clone();
    assert_eq!(clone, first);
    assert_eq!(clone.state_hash(), first.state_hash());
}

#[test]
fn deterministic_bots_conserve_chips_across_many_hands() {
    let mut total_hands = 0u32;
    let mut total_actions = 0u32;
    let mut showdowns = 0u32;
    let mut folds = 0u32;

    for run in 0u64..12 {
        let config = Config::new(100 + run)
            .with_starting_stack(20)
            .with_blinds(1, 2)
            .with_bets(2, 4)
            .with_max_raises(4);
        let total = config.starting_stack() * 2;
        let mut game = Game::new(config).unwrap();
        let mut chooser = SplitMix64::new(0xB07 ^ run);
        let mut hand_actions = 0u32;

        while game.hand_number() <= 25 {
            if game.is_hand_complete() {
                total_hands += 1;
                assert_eq!(game.pot(), 0);
                assert_eq!(total_chips(&game), total);
                let result = game.hand_result().unwrap();
                assert!(result.pot > 0);
                assert_eq!(result.awards[0] + result.awards[1], result.pot);
                if result.is_fold() {
                    folds += 1;
                    assert_eq!(result.showdown, None);
                    assert!(result.winner().is_some());
                } else {
                    showdowns += 1;
                    assert!(result.showdown.is_some());
                    let showdown = result.showdown.unwrap();
                    assert_eq!(showdown.board.len(), 5);
                    assert_eq!(game.board().len(), 5);
                }
                if game.is_match_over() {
                    assert!(game.legal_actions().is_empty());
                    assert!(game.match_winner().is_some());
                    assert_eq!(game.stacks().iter().sum::<u32>(), total);
                    break;
                }
                if game.hand_number() == 25 {
                    break;
                }
                let before = game.state_hash();
                let event = if run % 2 == 0 {
                    game.apply(Action::NextHand).unwrap()
                } else {
                    let seed = hand_seed_for(config.seed(), game.hand_number() + 1);
                    game.start_next_hand(seed).unwrap()
                };
                assert!(matches!(event, Event::NextHand { .. }));
                assert_ne!(game.state_hash(), before);
                hand_actions = 0;
                continue;
            }

            let before = game.state_hash();
            let legal = game.legal_actions();
            assert!(!legal.is_empty());
            assert!(game.current_player().is_some());
            let pick = chooser.next_bounded(legal.len() as u64) as usize;
            let action = legal.as_slice()[pick];
            let event = game.apply(action).unwrap();
            assert_eq!(event.action(), action);
            assert_ne!(game.state_hash(), before);
            total_actions += 1;
            hand_actions += 1;
            assert!(hand_actions < 200, "hand did not terminate");
            assert_eq!(total_chips(&game), total);
            assert!(game.stack(Seat::Zero) <= total);
            assert!(game.stack(Seat::One) <= total);
            assert!(game.pot() <= total);
            let view = game.masked_view(Seat::Zero);
            assert_eq!(view.legal_actions, game.legal_actions());
            assert!(view
                .opponent_hole_cards()
                .iter()
                .all(|card| card.is_hidden()));
        }
    }

    assert!(
        total_hands > 20,
        "expected many played hands, got {total_hands}"
    );
    assert!(total_actions > 100);
    assert!(showdowns > 0, "expected at least one showdown");
    assert!(folds > 0, "expected at least one fold");
}

#[test]
fn state_hash_changes_with_config_actions_and_is_deterministic() {
    let base = Game::new(Config::new(0)).unwrap();
    let again = Game::new(Config::new(0)).unwrap();
    assert_eq!(base.state_hash(), again.state_hash());
    assert_eq!(base, again);

    let other_seed = Game::new(Config::new(1)).unwrap();
    assert_ne!(base.state_hash(), other_seed.state_hash());

    let other_config = Game::new(Config::new(0).with_starting_stack(300)).unwrap();
    assert_ne!(base.state_hash(), other_config.state_hash());

    let mut game = Game::new(Config::new(0)).unwrap();
    let mut last_hash = game.state_hash();
    let mut seen = Vec::new();
    seen.push(last_hash);
    for action in [
        Action::Call,
        Action::Check,
        Action::Check,
        Action::Check,
        Action::Bet,
        Action::Raise,
        Action::Call,
        Action::Check,
        Action::Check,
    ] {
        game.apply(action).unwrap();
        let hash = game.state_hash();
        assert_ne!(hash, last_hash);
        assert!(!seen.contains(&hash));
        seen.push(hash);
        last_hash = hash;
    }

    // Hash is stable across clones and after rejects.
    let before_reject = game.state_hash();
    assert!(game.apply(Action::Bet).is_err());
    assert_eq!(game.state_hash(), before_reject);
    assert_eq!(game.clone().state_hash(), before_reject);
}

#[test]
fn legal_actions_type_helpers_and_phase_accessors() {
    let game = Game::new(Config::new(0)).unwrap();
    let legal = game.legal_actions();
    assert_eq!(legal.len(), 3);
    assert!(!legal.is_empty());
    assert!(legal.contains(Action::Fold));
    assert!(legal.contains(Action::Call));
    assert!(legal.contains(Action::Raise));
    assert!(!legal.contains(Action::Check));
    assert!(!legal.contains(Action::Bet));
    assert!(!legal.contains(Action::NextHand));
    let collected: Vec<Action> = (&legal).into_iter().copied().collect();
    assert_eq!(collected, vec![Action::Fold, Action::Call, Action::Raise]);
    assert_eq!(legal.iter().copied().collect::<Vec<_>>(), collected);

    assert_eq!(LegalActions::empty().len(), 0);
    assert!(LegalActions::empty().is_empty());
    assert_eq!(game.phase().street(), Some(Street::Preflop));
    assert!(!game.phase().is_complete());
    assert_eq!(Phase::HandComplete.street(), None);
    assert!(Phase::HandComplete.is_complete());
    assert_eq!(Seat::from_index(0), Some(Seat::Zero));
    assert_eq!(Seat::from_index(1), Some(Seat::One));
    assert_eq!(Seat::from_index(2), None);
    assert_eq!(Street::Turn.board_cards(), 4);
}
