//! Integration tests for the Hearts rules engine.

use ldlt_cards::{Card, Deck, Rank, Suit};
use ldlt_hearts::{
    is_heart, is_point_card, is_queen_of_spades, points_for_card, shuffled_permutation, Action,
    Config, DealError, Event, Game, HandResult, IllegalMove, MaskedView, MoonRule, PassDirection,
    Phase, Seat, TrickPlay, DECK_LEN, MAX_LEGAL_MOVES, QUEEN_OF_SPADES, TOTAL_HAND_POINTS,
};
use ldlt_rng::SplitMix64;

fn card(name: &str) -> Card {
    let bytes = name.as_bytes();
    assert_eq!(bytes.len(), 2, "bad card name {name}");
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
        _ => panic!("bad rank in {name}"),
    };
    let suit = match bytes[1] {
        b'C' => Suit::Clubs,
        b'D' => Suit::Diamonds,
        b'H' => Suit::Hearts,
        b'S' => Suit::Spades,
        _ => panic!("bad suit in {name}"),
    };
    Card::new(rank, suit)
}

/// Suit-block hands: seat 0 clubs, seat 1 diamonds, seat 2 hearts, seat 3
/// spades, each sorted from two through ace.
fn suit_block_hands() -> [[Card; 13]; 4] {
    core::array::from_fn(|seat| {
        let suit = Suit::ALL[seat];
        core::array::from_fn(|rank| Card::new(Rank::ALL[rank], suit))
    })
}

fn perm(hands: [[Card; 13]; 4]) -> [Card; 52] {
    let mut permutation = [card("2C"); 52];
    for (seat, hand) in hands.iter().enumerate() {
        for (round, &card) in hand.iter().enumerate() {
            permutation[round * 4 + seat] = card;
        }
    }
    permutation
}

fn swap_cards(hands: &mut [[Card; 13]; 4], a: (usize, Card), b: (usize, Card)) {
    let a_index = hands[a.0]
        .iter()
        .position(|&card| card == a.1)
        .unwrap_or_else(|| panic!("seat {} does not hold {}", a.0, a.1));
    let b_index = hands[b.0]
        .iter()
        .position(|&card| card == b.1)
        .unwrap_or_else(|| panic!("seat {} does not hold {}", b.0, b.1));
    hands[a.0][a_index] = b.1;
    hands[b.0][b_index] = a.1;
}

fn no_pass_config() -> Config {
    Config::new(0).with_passing_enabled(false)
}

fn game_from_hands(config: Config, hands: [[Card; 13]; 4]) -> Game {
    Game::new_with_permutation(config, perm(hands))
        .unwrap_or_else(|error| panic!("invalid test permutation: {error:?}"))
}

fn play_auto_until_hand_complete(game: &mut Game) -> Vec<Event> {
    let mut events = Vec::new();
    while matches!(game.phase(), Phase::Passing | Phase::Playing) {
        let moves = game.legal_moves();
        assert!(
            !moves.is_empty(),
            "no legal moves in phase {:?}",
            game.phase()
        );
        let action = moves.as_slice()[0];
        events.push(game.apply(action).unwrap());
    }
    events
}

fn pass_first_three(game: &mut Game) {
    while game.phase() == Phase::Passing {
        let seat = game.current_player().unwrap();
        let hand = *game.hand(seat);
        let cards = hand.as_slice();
        game.apply(Action::Pass([cards[0], cards[1], cards[2]]))
            .unwrap();
    }
}

fn public_view_cards(view: &MaskedView) -> Vec<Card> {
    let mut cards = Vec::new();
    cards.extend(view.viewer_hand.iter().copied());
    if let Some(pending) = view.viewer_pending_pass {
        cards.extend(pending);
    }
    if let Some(passed) = view.passed_cards {
        for seat in Seat::ALL {
            cards.extend(passed.for_seat(seat));
        }
    }
    cards.extend(view.current_trick.iter().map(|play| play.card));
    for record in view.trick_history.iter() {
        cards.extend(record.plays.iter().map(|play| play.card));
    }
    for action in view.legal_moves.iter() {
        match *action {
            Action::Pass(cards3) => cards.extend(cards3),
            Action::PlayCard(card) => cards.push(card),
        }
    }
    cards
}

fn check_masked_view(game: &Game, viewer: Seat) {
    let view = game.masked_view(viewer);
    assert_eq!(view.viewer, viewer);
    assert_eq!(view.phase, game.phase());
    assert_eq!(view.dealer, game.dealer());
    assert_eq!(view.leader, game.leader());
    assert_eq!(view.current_player, game.current_player());
    assert_eq!(view.hand_number, game.hand_number());
    assert_eq!(view.winning_score, game.config().winning_score);
    assert_eq!(view.max_hands, game.config().max_hands);
    assert_eq!(view.passing_enabled, game.config().passing_enabled);
    assert_eq!(view.pass_direction, game.pass_direction());
    assert_eq!(view.pass_submitted, game.pass_submitted());
    assert_eq!(view.scores, game.scores());
    assert_eq!(view.tricks_won, game.tricks_won());
    assert_eq!(view.points_taken, game.points_taken());
    assert_eq!(view.hearts_broken, game.hearts_broken());
    assert_eq!(view.viewer_hand, *game.hand(viewer));
    assert_eq!(view.passed_cards, game.passed_cards());
    assert_eq!(view.legal_moves, game.legal_moves_for(viewer));
    assert_eq!(view.current_trick, *game.current_trick());
    assert_eq!(view.trick_history, *game.trick_history());
    assert_eq!(view.hand_result, game.hand_result());
    assert_eq!(view.is_match_over, game.is_match_over());
    assert_eq!(view.winner, game.winner());
    for seat in Seat::ALL {
        assert_eq!(view.hand_count(seat), game.hand(seat).len() as u8);
        assert_eq!(view.hand_is_visible(seat), seat == viewer);
    }

    let debug = format!("{view:?}");
    assert!(!debug.contains("seed"));
    assert!(!debug.contains("rng"));

    let public_cards = public_view_cards(&view);
    let public_passed: Vec<Card> = match view.passed_cards {
        Some(passed) => Seat::ALL
            .into_iter()
            .flat_map(|seat| passed.for_seat(seat))
            .collect(),
        None => Vec::new(),
    };

    let mut hidden_cards = Vec::new();
    for seat in Seat::ALL {
        if seat != viewer {
            hidden_cards.extend_from_slice(game.hand(seat).as_slice());
            if let Some(pending) = game.pending_pass(seat) {
                hidden_cards.extend(pending);
            }
        }
    }
    for hidden in hidden_cards {
        if public_passed.contains(&hidden) {
            // Completed pass selections are public after transfer.
            continue;
        }
        assert!(
            !public_cards.contains(&hidden),
            "hidden card {hidden} exposed to viewer {viewer:?} in phase {:?}",
            game.phase()
        );
        let token = format!("{hidden:?}");
        assert!(
            !debug.contains(&token),
            "hidden card {hidden} leaked in Debug for viewer {viewer:?} in phase {:?}: {debug}",
            game.phase()
        );
    }
}

fn check_all_views(game: &Game) {
    for viewer in Seat::ALL {
        check_masked_view(game, viewer);
    }
}

fn lowest_expected_winner(scores: [u16; 4]) -> Seat {
    let mut best = Seat::Zero;
    for seat in Seat::ALL {
        if scores[seat.index() as usize] < scores[best.index() as usize] {
            best = seat;
        }
    }
    best
}

#[test]
fn helpers_directions_and_constants() {
    assert_eq!(DECK_LEN, 52);
    assert_eq!(MAX_LEGAL_MOVES, 286);
    assert_eq!(TOTAL_HAND_POINTS, 26);
    assert_eq!(QUEEN_OF_SPADES, card("QS"));

    assert_eq!(Seat::Zero.next(), Seat::One);
    assert_eq!(Seat::Three.next(), Seat::Zero);
    assert_eq!(Seat::Zero.previous(), Seat::Three);
    assert_eq!(Seat::Two.previous(), Seat::One);
    assert_eq!(Seat::Zero.across(), Seat::Two);
    assert_eq!(Seat::One.across(), Seat::Three);
    for (index, seat) in Seat::ALL.into_iter().enumerate() {
        assert_eq!(seat.index(), index as u8);
        assert_eq!(Seat::from_index(index as u8), Some(seat));
    }
    assert_eq!(Seat::from_index(4), None);

    assert_eq!(PassDirection::Left.next(), PassDirection::Right);
    assert_eq!(PassDirection::Right.next(), PassDirection::Across);
    assert_eq!(PassDirection::Across.next(), PassDirection::Hold);
    assert_eq!(PassDirection::Hold.next(), PassDirection::Left);
    assert_eq!(PassDirection::Left.recipient(Seat::Zero), Some(Seat::One));
    assert_eq!(
        PassDirection::Right.recipient(Seat::Zero),
        Some(Seat::Three)
    );
    assert_eq!(PassDirection::Across.recipient(Seat::Zero), Some(Seat::Two));
    assert_eq!(PassDirection::Hold.recipient(Seat::Zero), None);
    assert!(PassDirection::Hold.is_hold());
    assert!(!PassDirection::Left.is_hold());

    assert!(is_heart(card("2H")));
    assert!(!is_heart(card("QS")));
    assert!(is_queen_of_spades(card("QS")));
    assert!(!is_queen_of_spades(card("QH")));
    assert!(is_point_card(card("AH")));
    assert!(is_point_card(card("QS")));
    assert!(!is_point_card(card("AS")));
    assert_eq!(points_for_card(card("2H")), 1);
    assert_eq!(points_for_card(card("QS")), 13);
    assert_eq!(points_for_card(card("AS")), 0);
}

#[test]
fn golden_deal_seed_42_and_seed_0() {
    // These shuffle prefixes/suffixes are the ldlt-cards standard-deck golden
    // vectors for descending Fisher-Yates.
    let seed0 = shuffled_permutation(0);
    let first0: Vec<u8> = seed0[..8].iter().map(|card| card.index()).collect();
    let last0: Vec<u8> = seed0[44..].iter().map(|card| card.index()).collect();
    assert_eq!(first0, vec![46, 36, 8, 40, 14, 24, 44, 9]);
    assert_eq!(last0, vec![51, 3, 32, 43, 18, 29, 12, 35]);

    let seed42 = shuffled_permutation(42);
    let first42: Vec<u8> = seed42[..8].iter().map(|card| card.index()).collect();
    let last42: Vec<u8> = seed42[44..].iter().map(|card| card.index()).collect();
    assert_eq!(first42, vec![6, 28, 12, 39, 40, 0, 26, 25]);
    assert_eq!(last42, vec![23, 11, 2, 34, 37, 8, 10, 9]);

    let mut deck = Deck::standard();
    let mut rng = SplitMix64::new(42);
    deck.shuffle(&mut rng);
    assert_eq!(deck.cards(), &seed42);

    let config = Config::new(42);
    let game = Game::new(config);
    assert_eq!(game.phase(), Phase::Passing);
    assert_eq!(game.pass_direction(), PassDirection::Left);
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.seed(), 42);
    assert_eq!(game.scores(), [0, 0, 0, 0]);
    assert!(game.hand_result().is_none());
    assert!(!game.is_match_over());
    assert_eq!(game.winner(), None);

    for (seat_index, seat) in Seat::ALL.into_iter().enumerate() {
        let mut expected: Vec<Card> = seed42.iter().skip(seat_index).step_by(4).copied().collect();
        expected.sort();
        assert_eq!(game.hand(seat).as_slice(), expected.as_slice());
        assert_eq!(game.hand(seat).len(), 13);
        assert!(game.hand(seat).as_slice().windows(2).all(|w| w[0] < w[1]));
    }

    let from_perm = Game::new_with_permutation(config, seed42).unwrap();
    assert_eq!(game, from_perm);
    assert_eq!(game.state_hash(), from_perm.state_hash());
    let alias = Game::from_permutation(config, seed42).unwrap();
    assert_eq!(game, alias);
    assert_eq!(Game::new(config), game);
    assert_ne!(Game::new(Config::new(43)).state_hash(), game.state_hash());

    // Golden initial state hash for the default config with seed 42.
    assert_eq!(game.state_hash(), 0xa91c_1c59_33b2_3031);
}

#[test]
fn explicit_deals_from_deck_and_validation() {
    let mut deck = Deck::standard();
    let mut rng = SplitMix64::new(9);
    deck.shuffle(&mut rng);
    let config = Config::new(9);
    let from_deck = Game::from_deck(config, &deck).unwrap();
    let from_new = Game::new(config);
    assert_eq!(from_deck, from_new);
    assert_eq!(from_deck.state_hash(), from_new.state_hash());

    let mut short_deck = Deck::standard();
    assert!(short_deck.remove(card("2C")));
    let config_no_pass = no_pass_config();
    assert_eq!(
        Game::from_deck(config_no_pass, &short_deck).unwrap_err(),
        DealError::WrongCardCount { count: 51 }
    );

    let mut duplicated = perm(suit_block_hands());
    let duplicate_card = duplicated[1];
    duplicated[0] = duplicate_card;
    assert_eq!(
        Game::new_with_permutation(config_no_pass, duplicated).unwrap_err(),
        DealError::DuplicateCard(duplicate_card)
    );
    assert_eq!(
        Game::from_permutation(config_no_pass, duplicated).unwrap_err(),
        DealError::DuplicateCard(duplicate_card)
    );

    let mut game = game_from_hands(no_pass_config(), suit_block_hands());
    assert_eq!(game.hand_number(), 1);
    let before = game.clone();
    assert_eq!(
        game.deal_with_permutation(duplicated),
        Err(DealError::DuplicateCard(duplicate_card))
    );
    assert_eq!(game, before);
    assert_eq!(game.state_hash(), before.state_hash());
    assert_eq!(
        game.deal_with_deck(&short_deck),
        Err(DealError::WrongCardCount { count: 51 })
    );
    assert_eq!(game, before);

    // Redeal at the same dealer advances the hand number and pass rotation,
    // while preserving the recorded seed and scores.
    let mut redeal = Game::new(Config::new(5));
    let initial_seed = redeal.seed();
    redeal
        .deal_with_permutation(perm(suit_block_hands()))
        .unwrap();
    assert_eq!(redeal.dealer(), Seat::Zero);
    assert_eq!(redeal.seed(), initial_seed);
    assert_eq!(redeal.hand_number(), 2);
    assert_eq!(redeal.pass_direction(), PassDirection::Right);
    assert_eq!(redeal.phase(), Phase::Passing);

    let before = redeal.clone();
    assert_eq!(
        redeal.start_next_hand_with_permutation(perm(suit_block_hands())),
        Err(DealError::HandInProgress)
    );
    assert_eq!(redeal, before);

    let mut advancer = game_from_hands(no_pass_config(), suit_block_hands());
    play_auto_until_hand_complete(&mut advancer);
    let initial_seed = advancer.seed();
    advancer
        .start_next_hand_with_permutation(perm(suit_block_hands()))
        .unwrap();
    assert_eq!(advancer.dealer(), Seat::One);
    assert_eq!(advancer.seed(), initial_seed);
    assert_eq!(advancer.hand_number(), 2);
    assert_eq!(advancer.phase(), Phase::Playing);
    assert_eq!(advancer.current_player(), Some(Seat::Two));

    let mut deck_game = game_from_hands(Config::new(0), suit_block_hands());
    deck_game.deal_with_deck(&deck).unwrap();
    assert_eq!(deck_game.hand_number(), 2);
    assert_eq!(deck_game.dealer(), Seat::Zero);
    assert_eq!(deck_game.pass_direction(), PassDirection::Right);
    assert_eq!(deck_game.phase(), Phase::Passing);
}

#[test]
fn pass_rotation_hold_disabled_and_initial_dealer() {
    let mut game = game_from_hands(Config::new(0), suit_block_hands());
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.pass_direction(), PassDirection::Left);
    assert_eq!(game.phase(), Phase::Passing);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.pass_submitted(), [false; 4]);

    let expected = [
        (2, PassDirection::Right, Phase::Passing),
        (3, PassDirection::Across, Phase::Passing),
        (4, PassDirection::Hold, Phase::Playing),
        (5, PassDirection::Left, Phase::Passing),
    ];
    for (hand_number, direction, phase) in expected {
        game.deal_with_permutation(perm(suit_block_hands()))
            .unwrap();
        assert_eq!(game.hand_number(), hand_number);
        assert_eq!(game.pass_direction(), direction);
        assert_eq!(game.phase(), phase);
        assert_eq!(game.current_player(), Some(Seat::One));
        assert_eq!(game.leader(), Some(Seat::One));
        assert_eq!(game.passed_cards(), None);
        assert_eq!(game.pass_submitted(), [false; 4]);
        assert_eq!(game.dealer(), Seat::Zero);
        if direction == PassDirection::Hold {
            assert!(game
                .legal_moves()
                .as_slice()
                .iter()
                .all(|action| matches!(action, Action::PlayCard(_))));
            assert_eq!(game.legal_moves().len(), 13);
        } else {
            assert!(game
                .legal_moves()
                .as_slice()
                .iter()
                .all(|action| matches!(action, Action::Pass(_))));
        }
    }

    // Passing disabled: every hand is Hold and starts in Playing.
    let mut disabled = game_from_hands(
        Config::new(0).with_passing_enabled(false),
        suit_block_hands(),
    );
    for _ in 0..4 {
        assert_eq!(disabled.phase(), Phase::Playing);
        assert_eq!(disabled.pass_direction(), PassDirection::Hold);
        assert_eq!(disabled.passed_cards(), None);
        assert_eq!(disabled.legal_moves().len(), 13);
        disabled
            .deal_with_permutation(perm(suit_block_hands()))
            .unwrap();
    }

    // Configurable first pass direction rotates from there.
    let rotations = [
        (PassDirection::Left, PassDirection::Right),
        (PassDirection::Right, PassDirection::Across),
        (PassDirection::Across, PassDirection::Hold),
        (PassDirection::Hold, PassDirection::Left),
    ];
    for (first, second) in rotations {
        let mut game = game_from_hands(
            Config::new(0).with_first_pass_direction(first),
            suit_block_hands(),
        );
        assert_eq!(game.pass_direction(), first);
        game.deal_with_permutation(perm(suit_block_hands()))
            .unwrap();
        assert_eq!(game.pass_direction(), second);
    }

    // Non-zero initial dealer: passing order starts left of the dealer.
    let mut dealt = game_from_hands(Config::new(0).with_dealer(Seat::Two), suit_block_hands());
    assert_eq!(dealt.dealer(), Seat::Two);
    assert_eq!(dealt.leader(), Some(Seat::Three));
    for expected_actor in [Seat::Three, Seat::Zero, Seat::One, Seat::Two] {
        assert_eq!(dealt.current_player(), Some(expected_actor));
        let hand = *dealt.hand(expected_actor);
        let cards = hand.as_slice();
        dealt
            .apply(Action::Pass([cards[0], cards[1], cards[2]]))
            .unwrap();
    }
    assert_eq!(dealt.phase(), Phase::Playing);
    assert_eq!(dealt.current_player(), Some(Seat::Three));
    assert_eq!(dealt.leader(), Some(Seat::Three));
}

#[test]
fn passing_left_transfers_simultaneously_and_hides_pending_selections() {
    let mut game = game_from_hands(Config::new(0), suit_block_hands());
    assert_eq!(game.phase(), Phase::Passing);
    assert_eq!(game.current_player(), Some(Seat::One));

    // Every 3-card selection is a legal pass option.
    let legal = game.legal_moves();
    assert_eq!(legal.len(), 286);
    assert_eq!(
        legal.as_slice()[0],
        Action::Pass([card("2D"), card("3D"), card("4D")])
    );
    assert_eq!(
        legal.as_slice()[285],
        Action::Pass([card("QD"), card("KD"), card("AD")])
    );
    assert!(game.legal_moves_for(Seat::Zero).is_empty());

    let before = game.state_hash();
    assert_eq!(
        game.apply_as(
            Seat::Zero,
            Action::Pass([card("2C"), card("3C"), card("4C")])
        ),
        Err(IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Zero,
        })
    );
    assert_eq!(game.state_hash(), before);

    // Unsorted input is accepted and normalized to sorted order.
    let event = game
        .apply(Action::Pass([card("4D"), card("2D"), card("3D")]))
        .unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.phase_before, Phase::Passing);
    assert_eq!(event.phase_after, Phase::Passing);
    assert!(!event.match_over);
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(
        game.pending_pass(Seat::One),
        Some([card("2D"), card("3D"), card("4D")])
    );
    assert_eq!(game.passed_cards(), None);
    assert_eq!(game.hand(Seat::One).len(), 13);
    assert!(game.hand(Seat::One).contains(card("2D")));
    assert_eq!(game.pass_submitted(), [false, true, false, false]);

    // Masked views leak no other seat's pending selection.
    let own_view = game.masked_view(Seat::One);
    assert_eq!(
        own_view.viewer_pending_pass,
        Some([card("2D"), card("3D"), card("4D")])
    );
    let other_view = game.masked_view(Seat::Two);
    assert_eq!(other_view.viewer_pending_pass, None);
    assert_eq!(other_view.passed_cards, None);
    let debug = format!("{other_view:?}");
    for hidden in [card("2D"), card("3D"), card("4D")] {
        assert!(!debug.contains(&format!("{hidden:?}")));
    }
    check_all_views(&game);

    // Seat 2 cannot pass a diamond received from seat 1: transfers happen
    // only after all four seats have chosen.
    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::Pass([card("2D"), card("2H"), card("3H")])),
        Err(IllegalMove::CardNotInHand {
            seat: Seat::Two,
            card: card("2D"),
        })
    );
    assert_eq!(game.state_hash(), before);

    game.apply(Action::Pass([card("2H"), card("3H"), card("4H")]))
        .unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    check_all_views(&game);
    game.apply(Action::Pass([card("2S"), card("3S"), card("4S")]))
        .unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.pass_submitted(), [false, true, true, true]);
    check_all_views(&game);

    let final_event = game
        .apply(Action::Pass([card("2C"), card("3C"), card("4C")]))
        .unwrap();
    assert_eq!(final_event.actor, Seat::Zero);
    assert_eq!(final_event.phase_before, Phase::Passing);
    assert_eq!(final_event.phase_after, Phase::Playing);
    assert_eq!(final_event.trick_winner, None);
    assert_eq!(game.phase(), Phase::Playing);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.pass_submitted(), [true; 4]);
    assert_eq!(game.pending_pass(Seat::One), None);

    let passed = game.passed_cards().unwrap();
    assert_eq!(
        passed.for_seat(Seat::Zero),
        [card("2C"), card("3C"), card("4C")]
    );
    assert_eq!(
        passed.for_seat(Seat::One),
        [card("2D"), card("3D"), card("4D")]
    );
    assert_eq!(
        passed.for_seat(Seat::Two),
        [card("2H"), card("3H"), card("4H")]
    );
    assert_eq!(
        passed.for_seat(Seat::Three),
        [card("2S"), card("3S"), card("4S")]
    );

    // Left: source seat s sends to s.next().
    for card in [card("2S"), card("3S"), card("4S")] {
        assert!(game.hand(Seat::Zero).contains(card));
    }
    for card in [card("2C"), card("3C"), card("4C")] {
        assert!(game.hand(Seat::One).contains(card));
    }
    for card in [card("2D"), card("3D"), card("4D")] {
        assert!(game.hand(Seat::Two).contains(card));
    }
    for card in [card("2H"), card("3H"), card("4H")] {
        assert!(game.hand(Seat::Three).contains(card));
    }
    for seat in Seat::ALL {
        assert_eq!(game.hand(seat).len(), 13);
        assert!(game.hand(seat).as_slice().windows(2).all(|w| w[0] < w[1]));
    }
    assert!(!game.hand(Seat::Zero).contains(card("2C")));
    assert!(!game.hand(Seat::One).contains(card("2D")));
    assert!(!game.hand(Seat::Two).contains(card("2H")));
    assert!(!game.hand(Seat::Three).contains(card("2S")));

    check_all_views(&game);
}

#[test]
fn passing_right_and_across_recipients() {
    // Right: source seat s sends to s.previous().
    let mut right = game_from_hands(
        Config::new(0).with_first_pass_direction(PassDirection::Right),
        suit_block_hands(),
    );
    assert_eq!(right.pass_direction(), PassDirection::Right);
    pass_first_three(&mut right);
    assert_eq!(right.phase(), Phase::Playing);
    for card in [card("2C"), card("3C"), card("4C")] {
        assert!(right.hand(Seat::Three).contains(card));
    }
    for card in [card("2D"), card("3D"), card("4D")] {
        assert!(right.hand(Seat::Zero).contains(card));
    }
    for card in [card("2H"), card("3H"), card("4H")] {
        assert!(right.hand(Seat::One).contains(card));
    }
    for card in [card("2S"), card("3S"), card("4S")] {
        assert!(right.hand(Seat::Two).contains(card));
    }

    // Across: source seat s sends to s.across().
    let mut across = game_from_hands(
        Config::new(0).with_first_pass_direction(PassDirection::Across),
        suit_block_hands(),
    );
    assert_eq!(across.pass_direction(), PassDirection::Across);
    pass_first_three(&mut across);
    assert_eq!(across.phase(), Phase::Playing);
    for card in [card("2C"), card("3C"), card("4C")] {
        assert!(across.hand(Seat::Two).contains(card));
    }
    for card in [card("2D"), card("3D"), card("4D")] {
        assert!(across.hand(Seat::Three).contains(card));
    }
    for card in [card("2H"), card("3H"), card("4H")] {
        assert!(across.hand(Seat::Zero).contains(card));
    }
    for card in [card("2S"), card("3S"), card("4S")] {
        assert!(across.hand(Seat::One).contains(card));
    }
    for game in [right, across] {
        for seat in Seat::ALL {
            assert_eq!(game.hand(seat).len(), 13);
        }
    }
}

#[test]
fn first_trick_point_restrictions_lead_and_discard() {
    // Seat 1 (leader) holds AH and QS alongside diamonds. Seat 2 has a
    // diamond, seat 3 has a diamond.
    let mut hands = suit_block_hands();
    swap_cards(&mut hands, (1, card("2D")), (2, card("AH")));
    swap_cards(&mut hands, (1, card("3D")), (3, card("QS")));
    let mut game = game_from_hands(no_pass_config(), hands);
    assert_eq!(game.phase(), Phase::Playing);
    assert_eq!(game.current_player(), Some(Seat::One));

    // Leader cannot lead a heart before hearts are broken, and cannot lead QS
    // on the first trick while holding non-point diamonds.
    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("AH"))),
        Err(IllegalMove::HeartsNotBroken {
            seat: Seat::One,
            card: card("AH"),
        })
    );
    assert_eq!(
        game.apply(Action::PlayCard(card("QS"))),
        Err(IllegalMove::FirstTrickPointCard {
            seat: Seat::One,
            card: card("QS"),
        })
    );
    assert_eq!(game.state_hash(), before);
    let legal = game.legal_moves();
    assert_eq!(legal.len(), 11);
    assert!(!legal.contains(Action::PlayCard(card("AH"))));
    assert!(!legal.contains(Action::PlayCard(card("QS"))));
    for rank in [
        Rank::Four,
        Rank::Five,
        Rank::Six,
        Rank::Seven,
        Rank::Eight,
        Rank::Nine,
        Rank::Ten,
        Rank::Jack,
        Rank::Queen,
        Rank::King,
        Rank::Ace,
    ] {
        assert!(legal.contains(Action::PlayCard(Card::new(rank, Suit::Diamonds))));
    }

    // Follow suit: seats 2 and 3 hold a diamond and must play it.
    game.apply(Action::PlayCard(card("4D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(
        game.legal_moves().as_slice(),
        &[Action::PlayCard(card("2D"))]
    );
    assert_eq!(
        game.apply(Action::PlayCard(card("2H"))),
        Err(IllegalMove::MustFollowSuit {
            seat: Seat::Two,
            card: card("2H"),
            led_suit: Suit::Diamonds,
        })
    );
    game.apply(Action::PlayCard(card("2D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    assert_eq!(
        game.legal_moves().as_slice(),
        &[Action::PlayCard(card("3D"))]
    );
    game.apply(Action::PlayCard(card("3D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    // Seat 0 is void in diamonds and holds non-point clubs.
    assert_eq!(game.legal_moves().len(), 13);
    let event = game.apply(Action::PlayCard(card("2C"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::One));
    assert_eq!(event.trick_points, Some(0));
    assert_eq!(event.phase_after, Phase::Playing);
    assert_eq!(game.tricks_won(), [0, 1, 0, 0]);
    assert_eq!(game.points_taken(), [0, 0, 0, 0]);
    assert!(!game.hearts_broken());
    assert_eq!(game.current_player(), Some(Seat::One));

    // On trick two QS is legal (first-trick ban is over), but hearts are
    // still unbroken so AH still cannot be led.
    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("AH"))),
        Err(IllegalMove::HeartsNotBroken {
            seat: Seat::One,
            card: card("AH"),
        })
    );
    assert_eq!(game.state_hash(), before);
    let legal = game.legal_moves();
    assert!(legal.contains(Action::PlayCard(card("QS"))));
    assert!(!legal.contains(Action::PlayCard(card("AH"))));
    let event = game.apply(Action::PlayCard(card("QS"))).unwrap();
    assert_eq!(event.trick_winner, None);
    assert_eq!(game.current_player(), Some(Seat::Two));

    // Off-suit discards on the first trick cannot be hearts or QS when the
    // player holds a non-point card. Seat 2 holds 2C plus hearts; seat 0
    // holds clubs plus AH.
    let mut hands = suit_block_hands();
    swap_cards(&mut hands, (0, card("2C")), (2, card("AH")));
    let mut game = game_from_hands(no_pass_config(), hands);
    game.apply(Action::PlayCard(card("2D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    // Seat 2 is void in diamonds and holds non-point 2C plus hearts.
    let legal = game.legal_moves();
    assert_eq!(legal.as_slice(), &[Action::PlayCard(card("2C"))]);
    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("2H"))),
        Err(IllegalMove::FirstTrickPointCard {
            seat: Seat::Two,
            card: card("2H"),
        })
    );
    assert_eq!(game.state_hash(), before);
    game.apply(Action::PlayCard(card("2C"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    // Seat 3 is void in diamonds and holds non-point spades, so QS is banned.
    let legal = game.legal_moves();
    assert_eq!(legal.len(), 12);
    assert!(!legal.contains(Action::PlayCard(card("QS"))));
    game.apply(Action::PlayCard(card("2S"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    // Seat 0 is void in diamonds and holds non-point clubs plus AH.
    let legal = game.legal_moves();
    assert_eq!(legal.len(), 12);
    assert!(!legal.contains(Action::PlayCard(card("AH"))));
    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("AH"))),
        Err(IllegalMove::FirstTrickPointCard {
            seat: Seat::Zero,
            card: card("AH"),
        })
    );
    assert_eq!(game.state_hash(), before);
    let event = game.apply(Action::PlayCard(card("3C"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::One));
    assert_eq!(event.trick_points, Some(0));
}

#[test]
fn first_trick_follow_suit_overrides_point_ban_and_qs_scores() {
    // Seat 1 has 2S plus diamonds; seat 3 has 2D plus all spades including QS.
    let mut hands = suit_block_hands();
    swap_cards(&mut hands, (1, card("2D")), (3, card("2S")));
    let mut game = game_from_hands(no_pass_config(), hands);

    game.apply(Action::PlayCard(card("2S"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    // Seat 2 holds only hearts, so discarding a heart on the first trick is
    // allowed and immediately breaks hearts.
    assert_eq!(game.legal_moves().len(), 13);
    game.apply(Action::PlayCard(card("2H"))).unwrap();
    assert!(game.hearts_broken());
    assert_eq!(game.current_player(), Some(Seat::Three));

    // Seat 3 must follow spades; QS is legal despite the first-trick point
    // restriction because follow-suit takes precedence.
    let legal = game.legal_moves();
    assert_eq!(legal.len(), 12);
    assert!(legal.contains(Action::PlayCard(card("QS"))));
    assert!(!legal.contains(Action::PlayCard(card("2D"))));
    game.apply(Action::PlayCard(card("QS"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.legal_moves().len(), 13);
    let event = game.apply(Action::PlayCard(card("2C"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::Three));
    assert_eq!(event.trick_points, Some(14));
    assert_eq!(game.tricks_won(), [0, 0, 0, 1]);
    assert_eq!(game.points_taken(), [0, 0, 0, 14]);
    let record = game.trick_history().get(0).unwrap();
    assert_eq!(record.leader, Seat::One);
    assert_eq!(record.winner, Seat::Three);
    assert_eq!(record.led_suit, Suit::Spades);
    assert_eq!(record.points, 14);
    assert_eq!(
        record.plays,
        [
            TrickPlay {
                player: Seat::One,
                card: card("2S"),
            },
            TrickPlay {
                player: Seat::Two,
                card: card("2H"),
            },
            TrickPlay {
                player: Seat::Three,
                card: card("QS"),
            },
            TrickPlay {
                player: Seat::Zero,
                card: card("2C"),
            },
        ]
    );
}

#[test]
fn hearts_only_lead_allowed_and_hearts_broken_on_play() {
    // Seat 1 holds all hearts; leading a heart is allowed when holding only
    // hearts even though hearts are not broken yet.
    let base = suit_block_hands();
    let hands = [base[0], base[2], base[3], base[1]];
    let mut game = game_from_hands(no_pass_config(), hands);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.hand(Seat::One).len(), 13);
    assert!(game
        .hand(Seat::One)
        .iter()
        .all(|&held| held.suit() == Suit::Hearts));
    assert!(!game.hearts_broken());
    assert_eq!(game.legal_moves().len(), 13);
    let event = game.apply(Action::PlayCard(card("2H"))).unwrap();
    assert!(game.hearts_broken());
    assert_eq!(event.trick_winner, None);
    assert_eq!(game.current_player(), Some(Seat::Two));

    // First trick: the other seats are void in hearts. Non-point cards are
    // legal discards; QS is not.
    assert_eq!(game.legal_moves().len(), 12);
    assert!(!game.legal_moves().contains(Action::PlayCard(card("QS"))));
    game.apply(Action::PlayCard(card("2S"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    assert_eq!(game.legal_moves().len(), 13);
    game.apply(Action::PlayCard(card("2D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.legal_moves().len(), 13);
    let event = game.apply(Action::PlayCard(card("2C"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::One));
    assert_eq!(event.trick_points, Some(1));
    assert_eq!(game.points_taken(), [0, 1, 0, 0]);

    // A heart discarded by a void player breaks hearts immediately.
    let mut game = game_from_hands(no_pass_config(), suit_block_hands());
    game.apply(Action::PlayCard(card("2D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert!(!game.hearts_broken());
    game.apply(Action::PlayCard(card("2H"))).unwrap();
    assert!(game.hearts_broken());
    assert_eq!(game.current_player(), Some(Seat::Three));
}

#[test]
fn follow_suit_and_highest_led_suit_wins_trick() {
    // Seat 1 has 2C plus diamonds; seat 0 has 2D plus clubs.
    let mut hands = suit_block_hands();
    swap_cards(&mut hands, (1, card("2D")), (0, card("2C")));
    let mut game = game_from_hands(no_pass_config(), hands);
    assert_eq!(game.current_player(), Some(Seat::One));

    game.apply(Action::PlayCard(card("2C"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    // Seat 2 (only hearts) may discard any heart on the first trick.
    game.apply(Action::PlayCard(card("2H"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    // Seat 3 is void in clubs and holds non-point spades, so QS is banned.
    let legal = game.legal_moves();
    assert_eq!(legal.len(), 12);
    assert!(!legal.contains(Action::PlayCard(card("QS"))));
    game.apply(Action::PlayCard(card("AS"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    // Seat 0 holds clubs and must follow clubs.
    let legal = game.legal_moves();
    assert_eq!(legal.len(), 12);
    assert!(!legal.contains(Action::PlayCard(card("2D"))));
    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("2D"))),
        Err(IllegalMove::MustFollowSuit {
            seat: Seat::Zero,
            card: card("2D"),
            led_suit: Suit::Clubs,
        })
    );
    assert_eq!(game.state_hash(), before);
    let event = game.apply(Action::PlayCard(card("AC"))).unwrap();
    // Off-suit AS does not beat the led-suit AC.
    assert_eq!(event.trick_winner, Some(Seat::Zero));
    assert_eq!(event.trick_points, Some(1));
    assert_eq!(game.tricks_won(), [1, 0, 0, 0]);
    assert_eq!(game.points_taken(), [1, 0, 0, 0]);
    assert_eq!(game.leader(), Some(Seat::Zero));
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert!(game.hearts_broken());
    let record = game.trick_history().get(0).unwrap();
    assert_eq!(record.leader, Seat::One);
    assert_eq!(record.winner, Seat::Zero);
    assert_eq!(record.led_suit, Suit::Clubs);
    assert_eq!(record.points, 1);
    assert_eq!(
        record.plays,
        [
            TrickPlay {
                player: Seat::One,
                card: card("2C"),
            },
            TrickPlay {
                player: Seat::Two,
                card: card("2H"),
            },
            TrickPlay {
                player: Seat::Three,
                card: card("AS"),
            },
            TrickPlay {
                player: Seat::Zero,
                card: card("AC"),
            },
        ]
    );
}

#[test]
fn trick_points_hearts_and_queen_of_spades() {
    let mut game = game_from_hands(no_pass_config(), suit_block_hands());
    // Trick 1: AD, AH, 2S, 2C -> seat 1 wins 1 point (AH).
    game.apply(Action::PlayCard(card("AD"))).unwrap();
    assert!(!game.hearts_broken());
    assert_eq!(game.current_player(), Some(Seat::Two));
    game.apply(Action::PlayCard(card("AH"))).unwrap();
    assert!(game.hearts_broken());
    assert_eq!(game.current_player(), Some(Seat::Three));
    game.apply(Action::PlayCard(card("2S"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    let event = game.apply(Action::PlayCard(card("2C"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::One));
    assert_eq!(event.trick_points, Some(1));
    assert_eq!(game.tricks_won(), [0, 1, 0, 0]);
    assert_eq!(game.points_taken(), [0, 1, 0, 0]);
    assert_eq!(game.current_player(), Some(Seat::One));

    // Trick 2: KD, 2H, QS, 3C -> seat 1 wins 14 points (QS 13 + heart 1).
    game.apply(Action::PlayCard(card("KD"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    game.apply(Action::PlayCard(card("2H"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    game.apply(Action::PlayCard(card("QS"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    let event = game.apply(Action::PlayCard(card("3C"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::One));
    assert_eq!(event.trick_points, Some(14));
    assert_eq!(game.tricks_won(), [0, 2, 0, 0]);
    assert_eq!(game.points_taken(), [0, 15, 0, 0]);
    assert_eq!(game.trick_history().len(), 2);
    assert_eq!(game.trick_history().get(0).unwrap().points, 1);
    assert_eq!(game.trick_history().get(1).unwrap().points, 14);
    assert!(game.current_trick().is_empty());
    // Total remaining cards: 52 - 8 = 44, 11 per seat.
    for seat in Seat::ALL {
        assert_eq!(game.hand(seat).len(), 11);
    }
}

#[test]
fn full_hand_shoot_the_moon_default_and_shooter_variant() {
    // Suit-block hands with seat 1 (diamonds) leading: seat 1 wins every
    // trick because nobody else holds a diamond.
    let mut game = game_from_hands(no_pass_config(), suit_block_hands());
    let events = play_auto_until_hand_complete(&mut game);
    assert_eq!(events.len(), 52);
    let last = events.last().unwrap();
    assert_eq!(last.phase_before, Phase::Playing);
    assert_eq!(last.phase_after, Phase::HandComplete);
    assert!(last.hand_result.is_some());
    assert!(!last.match_over);
    assert_eq!(last.winner, None);

    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert_eq!(game.legal_moves().len(), 0);
    assert_eq!(game.trick_history().len(), 13);
    assert_eq!(game.tricks_won(), [0, 13, 0, 0]);
    assert_eq!(game.points_taken(), [0, 26, 0, 0]);
    assert_eq!(game.scores(), [26, 0, 26, 26]);
    assert!(game.hearts_broken());
    for seat in Seat::ALL {
        assert!(game.hand(seat).is_empty());
    }
    let result = game.hand_result().unwrap();
    assert_eq!(
        result,
        HandResult {
            hand_number: 1,
            points_taken: [0, 26, 0, 0],
            score_deltas: [26, 0, 26, 26],
            shooter: Some(Seat::One),
            scores: [26, 0, 26, 26],
            match_over: false,
            winner: None,
        }
    );
    assert!(result.is_shoot_the_moon());
    assert!(!game.is_match_over());
    assert_eq!(game.winner(), None);
    let total_points: u16 = game
        .trick_history()
        .iter()
        .map(|r| u16::from(r.points))
        .sum();
    assert_eq!(total_points, 26);

    // AddToShooter variant with winning_score 26 ends the match. Seats 0, 2,
    // and 3 tie at 0; the lowest seat index (Seat::Zero) wins.
    let config = Config::new(0)
        .with_passing_enabled(false)
        .with_winning_score(26)
        .with_moon_rule(MoonRule::AddToShooter);
    let mut variant = game_from_hands(config, suit_block_hands());
    play_auto_until_hand_complete(&mut variant);
    assert_eq!(variant.scores(), [0, 26, 0, 0]);
    let result = variant.hand_result().unwrap();
    assert_eq!(
        result,
        HandResult {
            hand_number: 1,
            points_taken: [0, 26, 0, 0],
            score_deltas: [0, 26, 0, 0],
            shooter: Some(Seat::One),
            scores: [0, 26, 0, 0],
            match_over: true,
            winner: Some(Seat::Zero),
        }
    );
    assert!(variant.is_match_over());
    assert_eq!(variant.winner(), Some(Seat::Zero));
    check_all_views(&variant);
}

#[test]
fn full_hand_normal_scoring_and_replay_determinism() {
    // Passing disabled, seeded deal; auto-play first legal moves produces a
    // non-moon hand. Find a deterministic seed whose hand is not a moon.
    let mut chosen = None;
    for seed in 0..32u64 {
        let config = Config::new(seed)
            .with_passing_enabled(false)
            .with_winning_score(100);
        let mut game = Game::new(config);
        play_auto_until_hand_complete(&mut game);
        let result = game.hand_result().unwrap();
        if result.shooter.is_none() {
            chosen = Some((seed, game, result));
            break;
        }
    }
    let (seed, game, result) = chosen.expect("a non-moon seed should exist in 0..32");
    assert_eq!(result.hand_number, 1);
    assert_eq!(
        result
            .points_taken
            .iter()
            .map(|&points| u16::from(points))
            .sum::<u16>(),
        26
    );
    assert_eq!(
        game.tricks_won()
            .iter()
            .map(|&tricks| u16::from(tricks))
            .sum::<u16>(),
        13
    );
    assert!(result.shooter.is_none());
    for index in 0..4 {
        assert_eq!(
            result.score_deltas[index],
            u16::from(result.points_taken[index])
        );
    }
    assert_eq!(result.scores, result.score_deltas);
    assert_eq!(game.scores(), result.score_deltas);
    assert_eq!(game.points_taken(), result.points_taken);
    assert!(!result.match_over);
    assert_eq!(result.winner, None);
    assert!(!game.is_match_over());
    assert_eq!(game.winner(), None);

    // Replaying the same seed and legal-move policy matches state and hash at
    // every step.
    let config = Config::new(seed)
        .with_passing_enabled(false)
        .with_winning_score(100);
    let mut a = Game::new(config);
    let mut b = Game::new(config);
    assert_eq!(a, b);
    assert_eq!(a.state_hash(), b.state_hash());
    let mut previous_hash = a.state_hash();
    let mut steps = 0;
    while a.phase() != Phase::HandComplete {
        let action = a.legal_moves().as_slice()[0];
        let event_a = a.apply(action).unwrap();
        let event_b = b.apply(action).unwrap();
        assert_eq!(event_a, event_b);
        assert_eq!(a, b);
        assert_eq!(a.state_hash(), b.state_hash());
        assert_ne!(a.state_hash(), previous_hash);
        previous_hash = a.state_hash();
        steps += 1;
    }
    assert_eq!(steps, 52);
    assert_eq!(a.state_hash(), game.state_hash());
    assert_eq!(b.state_hash(), game.state_hash());

    // A clone can be replayed identically from an intermediate checkpoint.
    let mut checkpoint = Game::new(config);
    for _ in 0..10 {
        let action = checkpoint.legal_moves().as_slice()[0];
        checkpoint.apply(action).unwrap();
    }
    let mut replayed = checkpoint.clone();
    for _ in 0..10 {
        let action = checkpoint.legal_moves().as_slice()[0];
        checkpoint.apply(action).unwrap();
        replayed.apply(action).unwrap();
    }
    assert_eq!(checkpoint, replayed);
    assert_eq!(checkpoint.state_hash(), replayed.state_hash());

    // A winning_score equal to the highest score ends the match and picks the
    // lowest score with the lowest-index tie break.
    let highest = *result.scores.iter().max().unwrap();
    let end_config = Config::new(seed)
        .with_passing_enabled(false)
        .with_winning_score(highest);
    let mut ended = Game::new(end_config);
    play_auto_until_hand_complete(&mut ended);
    assert!(ended.is_match_over());
    assert_eq!(ended.winner(), Some(lowest_expected_winner(ended.scores())));
    let end_result = ended.hand_result().unwrap();
    assert!(end_result.match_over);
    assert_eq!(end_result.winner, ended.winner());
}

#[test]
fn multi_hand_cumulative_scoring_and_match_end() {
    // Hand 1: seat 1 (diamonds) shoots the moon -> [26, 0, 26, 26]. Winning
    // score 30 means the match is not over yet.
    let config = Config::new(0)
        .with_passing_enabled(false)
        .with_winning_score(30);
    let mut game = game_from_hands(config, suit_block_hands());
    play_auto_until_hand_complete(&mut game);
    assert_eq!(game.scores(), [26, 0, 26, 26]);
    assert!(!game.is_match_over());
    assert_eq!(game.winner(), None);

    // Rotate the dealer to seat 1; seat 2 (hearts) leads and shoots the moon.
    game.start_next_hand_with_permutation(perm(suit_block_hands()))
        .unwrap();
    assert_eq!(game.dealer(), Seat::One);
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.scores(), [26, 0, 26, 26]);
    play_auto_until_hand_complete(&mut game);
    assert_eq!(game.points_taken(), [0, 0, 26, 0]);
    // Seat 2 scores 0 as shooter; seats 0, 1, 3 each gain 26.
    assert_eq!(game.scores(), [52, 26, 26, 52]);
    assert!(game.is_match_over());
    // Seats 1 and 2 tie at 26; the lowest seat index wins.
    assert_eq!(game.winner(), Some(Seat::One));
    let result = game.hand_result().unwrap();
    assert_eq!(result.hand_number, 2);
    assert_eq!(result.shooter, Some(Seat::Two));
    assert_eq!(result.score_deltas, [26, 26, 0, 26]);
    assert!(result.match_over);
    assert_eq!(result.winner, Some(Seat::One));

    // Finished match rejects all transitions without changing state.
    let before = game.clone();
    let hash_before = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("2D"))),
        Err(IllegalMove::MatchOver)
    );
    assert_eq!(
        game.apply_as(Seat::Zero, Action::PlayCard(card("2C"))),
        Err(IllegalMove::MatchOver)
    );
    assert_eq!(game.start_next_hand(99), Err(IllegalMove::MatchOver));
    assert_eq!(
        game.start_next_hand_with_permutation(perm(suit_block_hands())),
        Err(DealError::MatchOver)
    );
    assert_eq!(
        game.deal_with_permutation(perm(suit_block_hands())),
        Err(DealError::MatchOver)
    );
    assert_eq!(game, before);
    assert_eq!(game.state_hash(), hash_before);
    assert!(game.legal_moves().is_empty());

    // max_hands limit ends the match after that hand even below the score.
    let config = Config::new(0)
        .with_passing_enabled(false)
        .with_winning_score(100)
        .with_max_hands(1);
    let mut limited = game_from_hands(config, suit_block_hands());
    play_auto_until_hand_complete(&mut limited);
    assert!(limited.is_match_over());
    assert_eq!(limited.winner(), Some(Seat::One));
    assert!(limited.hand_result().unwrap().match_over);
    assert_eq!(limited.hand_result().unwrap().winner, Some(Seat::One));

    let config = Config::new(0)
        .with_passing_enabled(false)
        .with_winning_score(100)
        .with_max_hands(2);
    let mut limited = game_from_hands(config, suit_block_hands());
    play_auto_until_hand_complete(&mut limited);
    assert!(!limited.is_match_over());
    assert_eq!(limited.winner(), None);
    limited
        .start_next_hand_with_permutation(perm(suit_block_hands()))
        .unwrap();
    play_auto_until_hand_complete(&mut limited);
    assert!(limited.is_match_over());
    assert_eq!(limited.winner(), Some(Seat::One));
    assert_eq!(limited.scores(), [52, 26, 26, 52]);
}

#[test]
fn rejections_leave_state_unchanged() {
    let mut game = game_from_hands(Config::new(0), suit_block_hands());
    let before = game.clone();
    let hash = game.state_hash();

    assert_eq!(
        game.apply(Action::PlayCard(card("2D"))),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::Passing,
            action: Action::PlayCard(card("2D")),
        })
    );
    assert_eq!(
        game.apply_as(
            Seat::Zero,
            Action::Pass([card("2C"), card("3C"), card("4C")])
        ),
        Err(IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Zero,
        })
    );
    assert_eq!(
        game.apply(Action::Pass([card("2D"), card("2D"), card("3D")])),
        Err(IllegalMove::DuplicatePassCard {
            seat: Seat::One,
            card: card("2D"),
        })
    );
    assert_eq!(
        game.apply(Action::Pass([card("2D"), card("3D"), card("2C")])),
        Err(IllegalMove::CardNotInHand {
            seat: Seat::One,
            card: card("2C"),
        })
    );
    assert_eq!(game.start_next_hand(1), Err(IllegalMove::HandInProgress));
    assert_eq!(
        game.start_next_hand_with_permutation(perm(suit_block_hands())),
        Err(DealError::HandInProgress)
    );
    assert_eq!(game, before);
    assert_eq!(game.state_hash(), hash);
    assert!(game.legal_moves_for(Seat::One).len() == 286);
    assert!(game.legal_moves_for(Seat::Two).is_empty());

    // Complete passing, then test playing-phase rejections.
    while game.phase() == Phase::Passing {
        let seat = game.current_player().unwrap();
        let hand = *game.hand(seat);
        let cards = hand.as_slice();
        game.apply(Action::Pass([cards[0], cards[1], cards[2]]))
            .unwrap();
    }
    let playing_before = game.clone();
    let playing_hash = game.state_hash();
    assert_eq!(
        game.apply(Action::Pass([card("2S"), card("3S"), card("4S")])),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::Playing,
            action: Action::Pass([card("2S"), card("3S"), card("4S")]),
        })
    );
    assert_eq!(
        game.apply_as(Seat::Two, Action::PlayCard(card("2D"))),
        Err(IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Two,
        })
    );
    assert_eq!(
        game.apply(Action::PlayCard(card("AH"))),
        Err(IllegalMove::CardNotInHand {
            seat: Seat::One,
            card: card("AH"),
        })
    );
    assert_eq!(game, playing_before);
    assert_eq!(game.state_hash(), playing_hash);

    // Playing all the way to hand completion without ending the match leaves
    // only start_next_hand legal; apply rejects with HandComplete.
    play_auto_until_hand_complete(&mut game);
    let complete_before = game.clone();
    let complete_hash = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("2D"))),
        Err(IllegalMove::HandComplete)
    );
    assert_eq!(
        game.apply_as(
            Seat::Zero,
            Action::Pass([card("2C"), card("3C"), card("4C")])
        ),
        Err(IllegalMove::HandComplete)
    );
    assert_eq!(game, complete_before);
    assert_eq!(game.state_hash(), complete_hash);
    assert_eq!(game.start_next_hand(7).map(|_| ()), Ok(()));
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.phase(), Phase::Passing);
    assert_eq!(game.dealer(), Seat::One);

    // Invalid redeals leave state unchanged.
    let mut duplicated = perm(suit_block_hands());
    let duplicate_card = duplicated[1];
    duplicated[0] = duplicate_card;
    let before = game.clone();
    assert_eq!(
        game.deal_with_permutation(duplicated),
        Err(DealError::DuplicateCard(duplicate_card))
    );
    assert_eq!(game, before);
    assert_eq!(game.state_hash(), before.state_hash());

    // Display strings are descriptive.
    assert!(IllegalMove::MatchOver.to_string().contains("match"));
    assert!(IllegalMove::HeartsNotBroken {
        seat: Seat::One,
        card: card("AH"),
    }
    .to_string()
    .contains("AH"));
    assert!(DealError::WrongCardCount { count: 51 }
        .to_string()
        .contains("51"));
}

#[test]
fn masked_views_never_leak_hidden_cards_across_phases() {
    let mut game = Game::new(Config::new(7).with_winning_score(1000).with_max_hands(0));
    check_all_views(&game);
    let mut steps = 0;
    while game.phase() != Phase::HandComplete && !game.is_match_over() {
        let actor = game.current_player().unwrap();
        let action = game.legal_moves().as_slice()[0];
        let event = game.apply(action).unwrap();
        assert_eq!(event.actor, actor);
        steps += 1;
        check_all_views(&game);
    }
    assert_eq!(steps, 4 + 52);
    assert_eq!(game.phase(), Phase::HandComplete);
    check_all_views(&game);

    // During passing, a viewer sees only their own pending selection.
    let mut passing = Game::new(Config::new(11));
    let hand = *passing.hand(Seat::One);
    let selection = [hand.as_slice()[0], hand.as_slice()[1], hand.as_slice()[2]];
    passing.apply(Action::Pass(selection)).unwrap();
    let actor_view = passing.masked_view(Seat::One);
    assert_eq!(actor_view.viewer_pending_pass, Some(selection));
    assert_eq!(actor_view.passed_cards, None);
    for viewer in [Seat::Zero, Seat::Two, Seat::Three] {
        let view = passing.masked_view(viewer);
        assert_eq!(view.viewer_pending_pass, None);
        assert_eq!(view.passed_cards, None);
        let debug = format!("{view:?}");
        for card in selection {
            assert!(
                !debug.contains(&format!("{card:?}")),
                "pending pass card leaked to viewer {viewer:?}: {debug}"
            );
        }
    }
    check_all_views(&passing);
}

#[test]
fn legal_move_ordering_for_passing_and_playing() {
    let game = game_from_hands(Config::new(0), suit_block_hands());
    let hand = *game.hand(Seat::One);
    let cards = hand.as_slice();
    let mut expected = Vec::new();
    for i in 0..cards.len() {
        for j in (i + 1)..cards.len() {
            for k in (j + 1)..cards.len() {
                expected.push(Action::Pass([cards[i], cards[j], cards[k]]));
            }
        }
    }
    assert_eq!(expected.len(), MAX_LEGAL_MOVES);
    let legal = game.legal_moves();
    assert_eq!(legal.len(), MAX_LEGAL_MOVES);
    assert_eq!(legal.as_slice(), expected.as_slice());
    assert_eq!(game.legal_actions(), legal);
    assert!(!legal.is_empty());
    assert_eq!(legal.iter().count(), MAX_LEGAL_MOVES);
    assert!(legal.contains(Action::Pass([card("2D"), card("3D"), card("4D")])));
    assert_eq!((&legal).into_iter().count(), MAX_LEGAL_MOVES);
    let real = legal.as_slice()[123];
    assert!(matches!(real, Action::Pass(selected) if selected.windows(2).all(|w| w[0] < w[1])));
    for seat in [Seat::Zero, Seat::Two, Seat::Three] {
        assert!(game.legal_moves_for(seat).is_empty());
    }

    // Playing: legal moves are in ascending canonical hand order.
    let mut game = game_from_hands(no_pass_config(), suit_block_hands());
    let hand = *game.hand(Seat::One);
    let expected_play: Vec<Action> = hand
        .as_slice()
        .iter()
        .copied()
        .map(Action::PlayCard)
        .collect();
    assert_eq!(game.legal_moves().as_slice(), expected_play.as_slice());
    assert_eq!(game.legal_actions().as_slice(), expected_play.as_slice());
    game.apply(Action::PlayCard(card("2D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    // Seat 2 holds only hearts, so all 13 hearts are legal first-trick
    // discards in ascending canonical order.
    let hand2 = *game.hand(Seat::Two);
    let expected_discards: Vec<Action> = hand2
        .as_slice()
        .iter()
        .copied()
        .map(Action::PlayCard)
        .collect();
    assert_eq!(game.legal_moves().as_slice(), expected_discards.as_slice());
}

#[test]
fn state_hash_covers_config_and_state() {
    // Config variants produce distinct initial hashes.
    let base = Game::new(Config::new(0));
    let seed_changed = Game::new(Config::new(1));
    let dealer_changed = Game::new(Config::new(0).with_dealer(Seat::One));
    let score_changed = Game::new(Config::new(0).with_winning_score(50));
    let pass_disabled = Game::new(Config::new(0).with_passing_enabled(false));
    let direction_changed =
        Game::new(Config::new(0).with_first_pass_direction(PassDirection::Right));
    let hold_first = Game::new(Config::new(0).with_first_pass_direction(PassDirection::Hold));
    let limit_changed = Game::new(Config::new(0).with_max_hands(5));
    let moon_changed = Game::new(Config::new(0).with_moon_rule(MoonRule::AddToShooter));
    for game in [
        seed_changed,
        dealer_changed,
        score_changed,
        pass_disabled,
        direction_changed,
        hold_first,
        limit_changed,
        moon_changed,
    ] {
        assert_ne!(game.state_hash(), base.state_hash());
    }

    // winning_score 0 normalizes to 1.
    let normalized = Game::new(Config::new(0).with_winning_score(0));
    let explicit = Game::new(Config::new(0).with_winning_score(1));
    assert_eq!(normalized.config().winning_score, 1);
    assert_eq!(normalized.state_hash(), explicit.state_hash());

    // Different hidden pending-pass choices change the full-state hash.
    let mut a = Game::new(Config::new(0));
    let mut b = Game::new(Config::new(0));
    let hand = *a.hand(Seat::One);
    let cards = hand.as_slice();
    a.apply(Action::Pass([cards[0], cards[1], cards[2]]))
        .unwrap();
    b.apply(Action::Pass([cards[0], cards[1], cards[3]]))
        .unwrap();
    assert_eq!(a.current_player(), Some(Seat::Two));
    assert_eq!(b.current_player(), Some(Seat::Two));
    assert_eq!(a.passed_cards(), None);
    assert_eq!(b.passed_cards(), None);
    assert_ne!(a.state_hash(), b.state_hash());

    // Same hands, different recorded seeds differ.
    let permutation = perm(suit_block_hands());
    let mut c = Game::new_with_permutation(
        Config::new(99).with_first_pass_direction(PassDirection::Left),
        permutation,
    )
    .unwrap();
    let mut d = Game::new_with_permutation(
        Config::new(100).with_first_pass_direction(PassDirection::Left),
        permutation,
    )
    .unwrap();
    assert_eq!(c.hands(), d.hands());
    assert_ne!(c.state_hash(), d.state_hash());
    let c_hand = *c.hand(Seat::One);
    let d_hand = *d.hand(Seat::One);
    c.apply(Action::Pass([
        c_hand.as_slice()[0],
        c_hand.as_slice()[1],
        c_hand.as_slice()[2],
    ]))
    .unwrap();
    d.apply(Action::Pass([
        d_hand.as_slice()[0],
        d_hand.as_slice()[1],
        d_hand.as_slice()[2],
    ]))
    .unwrap();
    assert_ne!(c.state_hash(), d.state_hash());
}
