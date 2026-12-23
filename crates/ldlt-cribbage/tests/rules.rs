use ldlt_cards::{Card, CardSet, Deck, Rank, Suit};
use ldlt_cribbage::{
    score_crib, score_hand, Action, Config, DealError, Game, HandScore, IllegalMove, Phase, Seat,
    ShowStage, MAX_LEGAL_MOVES,
};

const C: Suit = Suit::Clubs;
const D: Suit = Suit::Diamonds;
const H: Suit = Suit::Hearts;
const S: Suit = Suit::Spades;

fn c(rank: Rank, suit: Suit) -> Card {
    Card::new(rank, suit)
}

fn permutation(non_dealer: [Card; 6], dealer: [Card; 6], starter: Card) -> [Card; 52] {
    let mut used = CardSet::empty();
    let mut perm = [Card::from_index(0).unwrap(); 52];
    for i in 0..6 {
        assert!(used.insert(non_dealer[i]), "duplicate non-dealer card");
        perm[2 * i] = non_dealer[i];
        assert!(used.insert(dealer[i]), "duplicate dealer card");
        perm[2 * i + 1] = dealer[i];
    }
    assert!(used.insert(starter), "duplicate starter");
    perm[12] = starter;
    let mut slot = 13;
    for idx in 0..52u8 {
        let card = Card::from_index(idx).unwrap();
        if !used.contains(card) {
            perm[slot] = card;
            slot += 1;
        }
    }
    assert_eq!(slot, 52);
    perm
}

fn rig_game(non_dealer: [Card; 6], dealer: [Card; 6], starter: Card, config: Config) -> Game {
    Game::from_permutation(config, permutation(non_dealer, dealer, starter)).unwrap()
}

/// Rigs a game with dealer `Seat::Zero`, non-dealer `Seat::One`, discards two
/// unused filler cards per player, and returns the game in pegging (or earlier
/// if the starter is a jack and ends the match).
fn rig_pegging(dealer: [Card; 4], non_dealer: [Card; 4], starter: Card, config: Config) -> Game {
    let mut used = CardSet::empty();
    for &card in dealer.iter().chain(non_dealer.iter()) {
        assert!(used.insert(card), "duplicate kept card");
    }
    assert!(used.insert(starter), "duplicate starter");
    let remaining: Vec<Card> = CardSet::full().difference(used).iter().collect();
    let nd = [
        non_dealer[0],
        non_dealer[1],
        non_dealer[2],
        non_dealer[3],
        remaining[0],
        remaining[1],
    ];
    let d = [
        dealer[0],
        dealer[1],
        dealer[2],
        dealer[3],
        remaining[2],
        remaining[3],
    ];
    let perm = permutation(nd, d, starter);
    let mut game = Game::from_permutation(config, perm).unwrap();
    game.apply_as(Seat::One, Action::Discard(remaining[0], remaining[1]))
        .unwrap();
    game.apply_as(Seat::Zero, Action::Discard(remaining[2], remaining[3]))
        .unwrap();
    game
}

fn assert_reject(game: &mut Game, seat: Option<Seat>, action: Action, expected: IllegalMove) {
    let before = game.clone();
    let before_hash = game.state_hash();
    let result = match seat {
        Some(seat) => game.apply_as(seat, action),
        None => game.apply(action),
    };
    assert_eq!(result, Err(expected));
    assert_eq!(*game, before);
    assert_eq!(game.state_hash(), before_hash);
}

fn play_first_legal_hand(game: &mut Game) {
    let mut guard = 0;
    while game.phase() != Phase::HandComplete {
        let action = game.legal_moves().as_slice()[0];
        game.apply(action).unwrap();
        guard += 1;
        assert!(guard < 200, "hand did not terminate");
    }
}

fn go_scenario_game(config: Config) -> Game {
    rig_pegging(
        [
            c(Rank::Ten, S),
            c(Rank::Nine, D),
            c(Rank::Nine, H),
            c(Rank::Eight, C),
        ],
        [
            c(Rank::Ten, C),
            c(Rank::Six, D),
            c(Rank::Seven, H),
            c(Rank::Eight, S),
        ],
        c(Rank::Two, C),
        config,
    )
}

fn play_go_scenario(game: &mut Game) {
    let actions = [
        (Seat::One, Action::PlayCard(c(Rank::Ten, C))),
        (Seat::Zero, Action::PlayCard(c(Rank::Ten, S))),
        (Seat::One, Action::PlayCard(c(Rank::Six, D))),
        (Seat::Zero, Action::Go),
        (Seat::One, Action::Go),
        (Seat::One, Action::PlayCard(c(Rank::Eight, S))),
        (Seat::Zero, Action::PlayCard(c(Rank::Eight, C))),
        (Seat::One, Action::PlayCard(c(Rank::Seven, H))),
        (Seat::Zero, Action::Go),
        (Seat::Zero, Action::PlayCard(c(Rank::Nine, D))),
        (Seat::Zero, Action::PlayCard(c(Rank::Nine, H))),
    ];
    for (seat, action) in actions {
        game.apply_as(seat, action).unwrap();
    }
}

#[test]
fn seeded_deal_is_golden_and_deterministic() {
    let perm0 = ldlt_cribbage::shuffled_permutation(0);
    let first: Vec<u8> = perm0[..13].iter().map(|card| card.index()).collect();
    assert_eq!(first, vec![46, 36, 8, 40, 14, 24, 44, 9, 15, 0, 10, 6, 34]);

    let game = Game::new(Config::new(0));
    assert_eq!(game.phase(), Phase::Discard);
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.non_dealer(), Seat::One);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.seed(), 0);
    assert_eq!(game.scores(), [0, 0]);
    assert_eq!(game.hand(Seat::One).len(), 6);
    assert_eq!(game.hand(Seat::Zero).len(), 6);
    assert_eq!(game.kept_hand(Seat::One).len(), 0);
    assert!(game.crib().is_empty());
    assert_eq!(game.starter(), None);
    assert_eq!(game.running_count(), 0);
    assert!(game.pegging_sequence().is_empty());
    assert_eq!(game.hand_result(), None);
    assert_eq!(game.winner(), None);
    assert!(!game.is_match_over());

    let non_dealer: Vec<u8> = game
        .hand(Seat::One)
        .iter()
        .map(|card| card.index())
        .collect();
    let dealer: Vec<u8> = game
        .hand(Seat::Zero)
        .iter()
        .map(|card| card.index())
        .collect();
    assert_eq!(non_dealer, vec![8, 10, 14, 15, 44, 46]);
    assert_eq!(dealer, vec![0, 6, 9, 24, 36, 40]);
    assert_eq!(game.state_hash(), 0x7ed0_db18_86fb_0d01);

    let same = Game::new(Config::new(0));
    assert_eq!(same, game);
    assert_eq!(same.state_hash(), game.state_hash());

    let perm42 = ldlt_cribbage::shuffled_permutation(42);
    let first42: Vec<u8> = perm42[..13].iter().map(|card| card.index()).collect();
    assert_eq!(
        first42,
        vec![6, 28, 12, 39, 40, 0, 26, 25, 22, 4, 46, 36, 27]
    );
    let game42 = Game::new(Config::new(42));
    assert_eq!(game42.state_hash(), 0x7706_3ed2_2d06_5886);
    assert_ne!(game42.state_hash(), game.state_hash());

    let config = Config::new(0).with_first_dealer(Seat::One);
    let swapped = Game::new(config);
    assert_eq!(swapped.dealer(), Seat::One);
    assert_eq!(swapped.non_dealer(), Seat::Zero);
    assert_eq!(swapped.current_player(), Some(Seat::Zero));
    let nd: Vec<u8> = swapped
        .hand(Seat::Zero)
        .iter()
        .map(|card| card.index())
        .collect();
    let d: Vec<u8> = swapped
        .hand(Seat::One)
        .iter()
        .map(|card| card.index())
        .collect();
    assert_eq!(nd, vec![8, 10, 14, 15, 44, 46]);
    assert_eq!(d, vec![0, 6, 9, 24, 36, 40]);

    assert_eq!(Config::default(), Config::new(0));
    assert_eq!(Config::new(0).winning_score, 121);
    assert_eq!(Config::new(0).first_dealer, Seat::Zero);
    assert_eq!(Config::new(1).with_winning_score(0).winning_score, 0);
    assert_eq!(
        Game::new(Config::new(1).with_winning_score(0))
            .config()
            .winning_score,
        1
    );
}

#[test]
fn permutation_and_deck_sources_agree_and_validate() {
    let perm = ldlt_cribbage::shuffled_permutation(5);
    let config = Config::new(5);
    let from_perm = Game::from_permutation(config, perm).unwrap();
    let from_new = Game::new_with_permutation(config, perm).unwrap();
    let deck = Deck::from_cards(&perm).unwrap();
    let from_deck = Game::from_deck(config, &deck).unwrap();
    assert_eq!(from_perm, from_new);
    assert_eq!(from_perm, from_deck);
    assert_eq!(from_perm.state_hash(), from_deck.state_hash());

    let mut duplicate = perm;
    duplicate[51] = duplicate[0];
    assert_eq!(
        Game::from_permutation(config, duplicate),
        Err(DealError::DuplicateCard(duplicate[0]))
    );
    let short = Deck::from_cards(&perm[..51]).unwrap();
    assert_eq!(
        Game::from_deck(config, &short),
        Err(DealError::WrongDeckSize { count: 51 })
    );
    assert!(DealError::WrongDeckSize { count: 51 }
        .to_string()
        .contains("52"));
    assert!(DealError::DuplicateCard(duplicate[0])
        .to_string()
        .contains("duplicate"));

    // Re-dealing at the same dealer keeps the recorded seed and scores but
    // resets the hand state and advances the hand number.
    let mut game = Game::new(Config::new(0));
    game.deal_with_permutation(perm).unwrap();
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.seed(), 0);
    assert_eq!(game.phase(), Phase::Discard);
    assert_eq!(game.current_player(), Some(Seat::One));
}

#[test]
fn dealer_rotates_between_hands_and_requires_complete_hand() {
    let mut game = Game::new(Config::new(11));
    let before = game.clone();
    let hash_before = game.state_hash();
    assert_eq!(
        game.apply(Action::Go),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::Discard,
            action: Action::Go
        })
    );
    assert_eq!(game, before);
    assert_eq!(
        game.start_next_hand(12),
        Err(IllegalMove::HandInProgress {
            phase: Phase::Discard
        })
    );
    assert_eq!(game, before);
    assert_eq!(game.state_hash(), hash_before);

    play_first_legal_hand(&mut game);
    let scores = game.scores();
    assert_eq!(game.phase(), Phase::HandComplete);
    assert!(game.hand_result().is_some());

    // A permutation deal cannot jump the gun either.
    let perm = ldlt_cribbage::shuffled_permutation(99);
    assert_eq!(game.start_next_hand_with_permutation(perm), Ok(()));
    assert_eq!(game.seed(), 11);
    assert_eq!(game.dealer(), Seat::One);
    assert_eq!(game.non_dealer(), Seat::Zero);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.scores(), scores);
    assert_eq!(game.phase(), Phase::Discard);
    assert_eq!(game.hand_result(), None);
    assert_eq!(game.hand(Seat::Zero).len(), 6);
    assert_eq!(game.hand(Seat::One).len(), 6);
    assert_eq!(game.starter(), None);

    // Starting from an in-progress hand with a permutation is rejected.
    let before = game.clone();
    assert_eq!(
        game.start_next_hand_with_permutation(perm),
        Err(DealError::HandInProgress {
            phase: Phase::Discard
        })
    );
    assert_eq!(game, before);

    play_first_legal_hand(&mut game);
    game.start_next_hand(13).unwrap();
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.non_dealer(), Seat::One);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.hand_number(), 3);
    assert_eq!(game.seed(), 13);
    assert_eq!(game.phase(), Phase::Discard);
}

#[test]
fn discard_phase_validation_and_crib_ownership() {
    let non_dealer = [
        c(Rank::Two, C),
        c(Rank::Five, D),
        c(Rank::Seven, H),
        c(Rank::Nine, S),
        c(Rank::Jack, C),
        c(Rank::King, D),
    ];
    let dealer = [
        c(Rank::Three, C),
        c(Rank::Four, D),
        c(Rank::Six, H),
        c(Rank::Eight, S),
        c(Rank::Ten, C),
        c(Rank::Queen, D),
    ];
    let starter = c(Rank::Two, S);
    let mut game = rig_game(non_dealer, dealer, starter, Config::new(0));
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.current_player(), Some(Seat::One));

    // Canonical legal action ordering: every unordered pair of the sorted
    // six-card hand, first card outer, second card inner.
    let sorted = game.hand(Seat::One).as_slice().to_vec();
    let mut expected = Vec::new();
    for i in 0..6 {
        for j in i + 1..6 {
            expected.push(Action::Discard(sorted[i], sorted[j]));
        }
    }
    assert_eq!(expected.len(), 15);
    assert_eq!(expected.len(), MAX_LEGAL_MOVES);
    let moves = game.legal_moves();
    assert_eq!(moves.as_slice(), expected.as_slice());
    assert_eq!(game.legal_actions(), moves);
    assert_eq!(moves.len(), 15);
    assert!(!moves.is_empty());
    assert!(moves.contains(expected[0]));
    assert!(game.legal_moves_for(Seat::Zero).is_empty());
    assert_eq!(game.legal_moves().iter().count(), 15);

    let rejected_card = c(Rank::Three, C);
    assert_reject(
        &mut game,
        Some(Seat::Zero),
        Action::Discard(sorted[0], sorted[1]),
        IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Zero,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::PlayCard(sorted[0]),
        IllegalMove::ActionNotAllowed {
            phase: Phase::Discard,
            action: Action::PlayCard(sorted[0]),
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::Go,
        IllegalMove::ActionNotAllowed {
            phase: Phase::Discard,
            action: Action::Go,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::CountNext,
        IllegalMove::ActionNotAllowed {
            phase: Phase::Discard,
            action: Action::CountNext,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::Discard(sorted[0], rejected_card),
        IllegalMove::CardNotInHand {
            seat: Seat::One,
            card: rejected_card,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::Discard(sorted[0], sorted[0]),
        IllegalMove::CannotDiscardSameCard {
            seat: Seat::One,
            card: sorted[0],
        },
    );

    // Non-dealer discards first.
    let discard_one = [non_dealer[0], non_dealer[1]];
    let event = game
        .apply(Action::Discard(discard_one[0], discard_one[1]))
        .unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.phase_before, Phase::Discard);
    assert_eq!(event.phase_after, Phase::Discard);
    assert_eq!(event.points, [0, 0]);
    assert_eq!(event.revealed_starter, None);
    assert_eq!(event.counted_stage, None);
    assert_eq!(event.hand_result, None);
    assert!(!event.match_over);
    assert_eq!(game.hand(Seat::One).len(), 4);
    assert_eq!(game.kept_hand(Seat::One).len(), 4);
    assert_eq!(game.kept_hand(Seat::Zero).len(), 0);
    assert_eq!(game.crib().len(), 2);
    assert!(game.crib().contains(discard_one[0]));
    assert!(game.crib().contains(discard_one[1]));
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.phase(), Phase::Discard);
    assert_eq!(game.starter(), None);
    assert_eq!(game.crib_owner(), Seat::Zero);

    // Dealer's legal moves are now the 15 pairs from the dealer's hand.
    assert_eq!(game.legal_moves().len(), 15);
    assert!(game.legal_moves_for(Seat::One).is_empty());
    // Rejected: dealer tries to discard a non-dealer card.
    let stale = sorted[2];
    assert_reject(
        &mut game,
        None,
        Action::Discard(dealer[0], stale),
        IllegalMove::CardNotInHand {
            seat: Seat::Zero,
            card: stale,
        },
    );

    let discard_zero = [dealer[0], dealer[1]];
    let event = game
        .apply(Action::Discard(discard_zero[0], discard_zero[1]))
        .unwrap();
    assert_eq!(event.actor, Seat::Zero);
    assert_eq!(event.phase_before, Phase::Discard);
    assert_eq!(event.phase_after, Phase::Pegging);
    assert_eq!(event.points, [0, 0]);
    assert_eq!(event.revealed_starter, Some(starter));
    assert_eq!(event.hand_result, None);
    assert!(!event.match_over);
    assert_eq!(game.phase(), Phase::Pegging);
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.crib_owner(), Seat::Zero);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.starter(), Some(starter));
    assert_eq!(game.crib().len(), 4);
    for card in [
        discard_one[0],
        discard_one[1],
        discard_zero[0],
        discard_zero[1],
    ] {
        assert!(game.crib().contains(card));
    }
    assert_eq!(game.kept_hand(Seat::One).len(), 4);
    assert_eq!(game.kept_hand(Seat::Zero).len(), 4);
    assert_eq!(game.running_count(), 0);
    assert_eq!(game.hand(Seat::One).len(), 4);
    assert_eq!(game.hand(Seat::Zero).len(), 4);
    // Non-dealer leads with every card legal at count zero, sorted order.
    let expected_plays: Vec<Action> = game
        .hand(Seat::One)
        .as_slice()
        .iter()
        .map(|&card| Action::PlayCard(card))
        .collect();
    assert_eq!(game.legal_moves().as_slice(), expected_plays.as_slice());

    play_first_legal_hand(&mut game);
    let result = game.hand_result().unwrap();
    assert_eq!(result.crib_owner, Seat::Zero);
    assert_eq!(result.dealer, Seat::Zero);
    assert_eq!(result.starter, starter);
    assert_eq!(result.heels, 0);
    assert_eq!(result.stages_counted, 3);
    assert_eq!(game.winner(), None);
}

#[test]
fn heels_scores_two_for_dealer() {
    let non_dealer = [
        c(Rank::Two, C),
        c(Rank::Three, D),
        c(Rank::Four, H),
        c(Rank::Five, S),
        c(Rank::Six, C),
        c(Rank::Seven, D),
    ];
    let dealer = [
        c(Rank::Eight, H),
        c(Rank::Nine, S),
        c(Rank::Ten, C),
        c(Rank::Jack, D),
        c(Rank::Queen, H),
        c(Rank::King, S),
    ];
    let starter = c(Rank::Jack, C);
    let mut game = rig_game(non_dealer, dealer, starter, Config::new(0));
    game.apply(Action::Discard(non_dealer[0], non_dealer[1]))
        .unwrap();
    let event = game.apply(Action::Discard(dealer[0], dealer[1])).unwrap();
    assert_eq!(event.points, [2, 0]);
    assert_eq!(event.revealed_starter, Some(starter));
    assert_eq!(game.scores(), [2, 0]);
    assert_eq!(game.phase(), Phase::Pegging);
    assert_eq!(game.starter(), Some(starter));
    assert_eq!(game.hand_result(), None);
    assert!(!game.is_match_over());

    play_first_legal_hand(&mut game);
    let result = game.hand_result().unwrap();
    assert_eq!(result.heels, 2);
    assert_eq!(result.starter, starter);
    assert_eq!(result.stages_counted, 3);
    let dealer_expected = u16::from(result.heels)
        + u16::from(result.pegging_points[0])
        + u16::from(result.hand_scores[0].total)
        + u16::from(result.crib_score.total);
    let non_dealer_expected =
        u16::from(result.pegging_points[1]) + u16::from(result.hand_scores[1].total);
    assert_eq!(
        result.points_this_hand,
        [dealer_expected, non_dealer_expected]
    );
    assert_eq!(result.points_this_hand, game.scores());
    assert_eq!(game.winner(), None);
}

#[test]
fn heels_can_end_the_match_immediately() {
    let non_dealer = [
        c(Rank::Two, C),
        c(Rank::Three, D),
        c(Rank::Four, H),
        c(Rank::Five, S),
        c(Rank::Six, C),
        c(Rank::Seven, D),
    ];
    let dealer = [
        c(Rank::Eight, H),
        c(Rank::Nine, S),
        c(Rank::Ten, C),
        c(Rank::Jack, D),
        c(Rank::Queen, H),
        c(Rank::King, S),
    ];
    let starter = c(Rank::Jack, C);
    let config = Config::new(0).with_winning_score(2);
    let mut game = rig_game(non_dealer, dealer, starter, config);
    game.apply(Action::Discard(non_dealer[0], non_dealer[1]))
        .unwrap();
    let event = game.apply(Action::Discard(dealer[0], dealer[1])).unwrap();
    assert_eq!(event.points, [2, 0]);
    assert_eq!(event.revealed_starter, Some(starter));
    assert_eq!(event.phase_after, Phase::HandComplete);
    assert!(event.match_over);
    let result = event.hand_result.unwrap();
    assert_eq!(result.heels, 2);
    assert_eq!(result.stages_counted, 0);
    assert_eq!(result.pegging_points, [0, 0]);
    assert_eq!(result.hand_scores, [HandScore::default(); 2]);
    assert_eq!(result.crib_score, HandScore::default());
    assert_eq!(result.points_this_hand, [2, 0]);
    assert_eq!(result.final_scores, [2, 0]);
    assert_eq!(result.winner, Some(Seat::Zero));
    assert!(result.game_over);
    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert_eq!(game.show_stage(), None);
    assert!(game.legal_moves().is_empty());
    assert_eq!(game.winner(), Some(Seat::Zero));
    assert!(game.is_match_over());

    let before = game.clone();
    assert_eq!(game.apply(Action::Go), Err(IllegalMove::MatchOver));
    assert_eq!(
        game.apply_as(Seat::One, Action::Go),
        Err(IllegalMove::MatchOver)
    );
    assert_eq!(game.start_next_hand(1), Err(IllegalMove::MatchOver));
    assert_eq!(game, before);
    assert_eq!(
        game.start_next_hand_with_permutation(ldlt_cribbage::shuffled_permutation(1)),
        Err(DealError::MatchOver)
    );
    assert_eq!(
        game.deal_with_permutation(ldlt_cribbage::shuffled_permutation(1)),
        Err(DealError::MatchOver)
    );
    assert_eq!(game, before);
}

#[test]
fn pegging_fifteens_thirty_ones_pairs_runs_and_reset() {
    let mut game = rig_pegging(
        [
            c(Rank::Ten, C),
            c(Rank::Six, D),
            c(Rank::Four, H),
            c(Rank::Five, D),
        ],
        [
            c(Rank::Five, C),
            c(Rank::Six, H),
            c(Rank::Ten, D),
            c(Rank::Five, S),
        ],
        c(Rank::Nine, C),
        Config::new(0),
    );
    assert_eq!(game.phase(), Phase::Pegging);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.running_count(), 0);
    assert_eq!(game.starter(), Some(c(Rank::Nine, C)));

    let expected_plays: Vec<Action> = game
        .hand(Seat::One)
        .as_slice()
        .iter()
        .map(|&card| Action::PlayCard(card))
        .collect();
    assert_eq!(game.legal_moves().as_slice(), expected_plays.as_slice());

    // Non-dealer: 5C -> count 5.
    let event = game.apply(Action::PlayCard(c(Rank::Five, C))).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.running_count(), 5);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    let last = game.pegging_sequence().last().unwrap();
    assert_eq!((last.count, last.points, last.fifteen), (5, 0, false));

    // Dealer: 10C -> count 15, two for fifteen.
    let event = game.apply(Action::PlayCard(c(Rank::Ten, C))).unwrap();
    assert_eq!(event.points, [2, 0]);
    assert_eq!(game.running_count(), 15);
    let last = game.pegging_sequence().last().unwrap();
    assert_eq!((last.count, last.points, last.fifteen), (15, 2, true));

    // Non-dealer: 10D -> count 25, pair of tens.
    let event = game.apply(Action::PlayCard(c(Rank::Ten, D))).unwrap();
    assert_eq!(event.points, [0, 2]);
    let last = game.pegging_sequence().last().unwrap();
    assert_eq!((last.count, last.pairs, last.points), (25, 2, 2));

    // Dealer: 6D -> count 31, two for thirty-one; count resets and the dealer
    // (last to play) leads the next count.
    let event = game.apply(Action::PlayCard(c(Rank::Six, D))).unwrap();
    assert_eq!(event.points, [2, 0]);
    let last = game.pegging_sequence().last().unwrap();
    assert_eq!(
        (last.count, last.thirty_one, last.last_card, last.points),
        (31, true, 0, 2)
    );
    assert_eq!(game.scores(), [4, 2]);
    assert_eq!(game.running_count(), 0);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert!(!game.has_said_go(Seat::Zero));
    assert!(!game.has_said_go(Seat::One));
    assert_eq!(game.round_last_player(), None);
    assert_eq!(game.phase(), Phase::Pegging);

    // Dealer leads: 5D -> count 5.
    let event = game.apply(Action::PlayCard(c(Rank::Five, D))).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.running_count(), 5);
    assert_eq!(game.current_player(), Some(Seat::One));

    // Non-dealer: 5S -> count 10, pair of fives.
    let event = game.apply(Action::PlayCard(c(Rank::Five, S))).unwrap();
    assert_eq!(event.points, [0, 2]);
    assert_eq!(game.pegging_sequence().last().unwrap().pairs, 2);

    // Dealer: 4H -> count 14. The suffix 5,5,4 has a duplicate, no run.
    let event = game.apply(Action::PlayCard(c(Rank::Four, H))).unwrap();
    assert_eq!(event.points, [0, 0]);
    let last = game.pegging_sequence().last().unwrap();
    assert_eq!(
        (last.count, last.pairs, last.runs, last.points),
        (14, 0, 0, 0)
    );

    // Non-dealer: 6H -> count 20. The longest trailing run is 5,4,6 for 3;
    // all cards are now played, so the same play also earns last card.
    let event = game.apply(Action::PlayCard(c(Rank::Six, H))).unwrap();
    assert_eq!(event.points, [0, 4]);
    let last = game.pegging_sequence().last().unwrap();
    assert_eq!(
        (last.count, last.runs, last.last_card, last.points),
        (20, 3, 1, 4)
    );
    assert_eq!(game.scores(), [4, 8]);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.show_stage(), Some(ShowStage::NonDealerHand));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.running_count(), 0);
    assert!(game.hand(Seat::Zero).is_empty());
    assert!(game.hand(Seat::One).is_empty());

    let sequence = game.pegging_sequence();
    assert_eq!(sequence.len(), 8);
    let counts: Vec<u8> = sequence.iter().map(|play| play.count).collect();
    assert_eq!(counts, vec![5, 15, 25, 31, 5, 10, 14, 20]);
    let points: Vec<u8> = sequence.iter().map(|play| play.points).collect();
    assert_eq!(points, vec![0, 2, 2, 2, 0, 2, 0, 4]);
    let players: Vec<Seat> = sequence.iter().map(|play| play.player).collect();
    assert_eq!(
        players,
        vec![
            Seat::One,
            Seat::Zero,
            Seat::One,
            Seat::Zero,
            Seat::Zero,
            Seat::One,
            Seat::Zero,
            Seat::One
        ]
    );
}

#[test]
fn pegging_go_rules_and_last_card_reset() {
    let mut game = go_scenario_game(Config::new(0));
    assert_eq!(game.current_player(), Some(Seat::One));

    // Saying go while holding a playable card is illegal.
    assert_reject(
        &mut game,
        None,
        Action::Go,
        IllegalMove::MustPlay { seat: Seat::One },
    );

    let event = game.apply(Action::PlayCard(c(Rank::Ten, C))).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.running_count(), 10);
    assert_eq!(game.current_player(), Some(Seat::Zero));

    let event = game.apply(Action::PlayCard(c(Rank::Ten, S))).unwrap();
    assert_eq!(event.points, [2, 0]);
    assert_eq!(game.running_count(), 20);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.pegging_sequence().last().unwrap().pairs, 2);

    let event = game.apply(Action::PlayCard(c(Rank::Six, D))).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.running_count(), 26);
    assert_eq!(game.current_player(), Some(Seat::Zero));

    // Dealer holds 9D, 9H, 8C: none fit under 31.
    assert_eq!(game.legal_moves().as_slice(), &[Action::Go]);
    assert!(game.legal_moves_for(Seat::One).is_empty());
    assert_reject(
        &mut game,
        None,
        Action::PlayCard(c(Rank::Eight, C)),
        IllegalMove::ExceedsThirtyOne {
            card: c(Rank::Eight, C),
            count: 26,
        },
    );

    // Dealer says go; the non-dealer is skipped back in and must also go.
    let event = game.apply(Action::Go).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert!(game.has_said_go(Seat::Zero));
    assert!(!game.has_said_go(Seat::One));
    assert_eq!(game.running_count(), 26);
    assert_eq!(game.legal_moves().as_slice(), &[Action::Go]);
    assert_reject(
        &mut game,
        None,
        Action::PlayCard(c(Rank::Seven, H)),
        IllegalMove::ExceedsThirtyOne {
            card: c(Rank::Seven, H),
            count: 26,
        },
    );

    // Non-dealer also says go: count ends below 31, non-dealer (last to lay a
    // card) scores 1 for last card, resets to 0, and leads the next count.
    let event = game.apply(Action::Go).unwrap();
    assert_eq!(event.points, [0, 1]);
    assert_eq!(game.scores(), [2, 1]);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.running_count(), 0);
    assert_eq!(game.round_last_player(), None);
    assert!(!game.has_said_go(Seat::Zero));
    assert!(!game.has_said_go(Seat::One));
    let third = game.pegging_sequence()[2];
    assert_eq!(
        (third.player, third.count, third.last_card, third.points),
        (Seat::One, 26, 1, 1)
    );
    // Both still hold cards, so pegging continues.
    assert_eq!(
        game.legal_moves().as_slice(),
        &[
            Action::PlayCard(c(Rank::Seven, H)),
            Action::PlayCard(c(Rank::Eight, S))
        ]
    );

    let event = game.apply(Action::PlayCard(c(Rank::Eight, S))).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.running_count(), 8);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.legal_moves().len(), 3);

    let event = game.apply(Action::PlayCard(c(Rank::Eight, C))).unwrap();
    assert_eq!(event.points, [2, 0]);
    assert_eq!(game.running_count(), 16);
    assert_eq!(game.pegging_sequence().last().unwrap().pairs, 2);

    let event = game.apply(Action::PlayCard(c(Rank::Seven, H))).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.running_count(), 23);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert!(game.hand(Seat::One).is_empty());

    // Dealer cannot fit a nine, says go; the non-dealer is out of cards so
    // the count ends immediately and the non-dealer (last card) scores 1.
    assert_eq!(game.legal_moves().as_slice(), &[Action::Go]);
    let event = game.apply(Action::Go).unwrap();
    assert_eq!(event.points, [0, 1]);
    assert_eq!(game.scores(), [4, 2]);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.running_count(), 0);
    assert_eq!(game.round_last_player(), None);
    assert_eq!(game.pegging_sequence()[5].last_card, 1);
    assert_eq!(game.pegging_sequence()[5].points, 1);

    // Dealer plays out the last two cards alone (both fit from count 0).
    assert_eq!(
        game.legal_moves().as_slice(),
        &[
            Action::PlayCard(c(Rank::Nine, D)),
            Action::PlayCard(c(Rank::Nine, H)),
        ]
    );
    let event = game.apply(Action::PlayCard(c(Rank::Nine, D))).unwrap();
    assert_eq!(event.points, [0, 0]);
    assert_eq!(game.running_count(), 9);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(
        game.legal_moves().as_slice(),
        &[Action::PlayCard(c(Rank::Nine, H))]
    );

    let event = game.apply(Action::PlayCard(c(Rank::Nine, H))).unwrap();
    // 9 plus 9 = 18: pair (2) plus last card (1).
    assert_eq!(event.points, [3, 0]);
    assert_eq!(game.scores(), [7, 2]);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.show_stage(), Some(ShowStage::NonDealerHand));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.running_count(), 0);

    let sequence = game.pegging_sequence();
    assert_eq!(sequence.len(), 8);
    let counts: Vec<u8> = sequence.iter().map(|play| play.count).collect();
    assert_eq!(counts, vec![10, 20, 26, 8, 16, 23, 9, 18]);
    let points: Vec<u8> = sequence.iter().map(|play| play.points).collect();
    assert_eq!(points, vec![0, 2, 1, 0, 2, 1, 0, 3]);
    let pairs: Vec<u8> = sequence.iter().map(|play| play.pairs).collect();
    assert_eq!(pairs, vec![0, 2, 0, 0, 2, 0, 0, 2]);
    let last_cards: Vec<u8> = sequence.iter().map(|play| play.last_card).collect();
    assert_eq!(last_cards, vec![0, 0, 1, 0, 0, 1, 0, 1]);
}

#[test]
fn pegging_pair_royal_four_of_a_kind_and_consecutive_runs() {
    let mut game = rig_pegging(
        [
            c(Rank::Five, H),
            c(Rank::Five, S),
            c(Rank::Two, H),
            c(Rank::Two, S),
        ],
        [
            c(Rank::Five, C),
            c(Rank::Five, D),
            c(Rank::Two, C),
            c(Rank::Two, D),
        ],
        c(Rank::Nine, H),
        Config::new(0),
    );
    let sequence = [
        (Seat::One, c(Rank::Five, C), [0, 0]),
        (Seat::Zero, c(Rank::Five, H), [2, 0]),
        (Seat::One, c(Rank::Five, D), [0, 8]),
        (Seat::Zero, c(Rank::Five, S), [12, 0]),
        (Seat::One, c(Rank::Two, C), [0, 0]),
        (Seat::Zero, c(Rank::Two, H), [2, 0]),
        (Seat::One, c(Rank::Two, D), [0, 6]),
        (Seat::Zero, c(Rank::Two, S), [13, 0]),
    ];
    for (seat, card, expected_points) in sequence {
        let event = game.apply_as(seat, Action::PlayCard(card)).unwrap();
        assert_eq!(event.points, expected_points);
    }
    assert_eq!(game.scores(), [29, 14]);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.legal_moves().as_slice(), &[Action::CountNext]);
    let plays: Vec<u8> = game
        .pegging_sequence()
        .iter()
        .map(|play| play.points)
        .collect();
    assert_eq!(plays, vec![0, 2, 8, 12, 0, 2, 6, 13]);
    let pairs: Vec<u8> = game
        .pegging_sequence()
        .iter()
        .map(|play| play.pairs)
        .collect();
    assert_eq!(pairs, vec![0, 2, 6, 12, 0, 2, 6, 12]);
    assert_eq!(game.pegging_sequence()[7].last_card, 1);

    // Consecutive runs: 3,4,5,6,7 score 3, 4, and 5 as each card arrives.
    let mut game = rig_pegging(
        [
            c(Rank::Four, D),
            c(Rank::Six, S),
            c(Rank::Eight, H),
            c(Rank::Ten, C),
        ],
        [
            c(Rank::Three, C),
            c(Rank::Five, H),
            c(Rank::Seven, D),
            c(Rank::Nine, S),
        ],
        c(Rank::Two, S),
        Config::new(0),
    );
    let run_plays = [
        (Seat::One, c(Rank::Three, C), [0, 0]),
        (Seat::Zero, c(Rank::Four, D), [0, 0]),
        (Seat::One, c(Rank::Five, H), [0, 3]),
        (Seat::Zero, c(Rank::Six, S), [4, 0]),
        (Seat::One, c(Rank::Seven, D), [0, 5]),
    ];
    for (seat, card, expected_points) in run_plays {
        let event = game.apply_as(seat, Action::PlayCard(card)).unwrap();
        assert_eq!(event.points, expected_points);
    }
    assert_eq!(game.running_count(), 25);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.legal_moves().as_slice(), &[Action::Go]);
    let runs: Vec<u8> = game
        .pegging_sequence()
        .iter()
        .map(|play| play.runs)
        .collect();
    assert_eq!(runs, vec![0, 0, 3, 4, 5]);
    let points: Vec<u8> = game
        .pegging_sequence()
        .iter()
        .map(|play| play.points)
        .collect();
    assert_eq!(points, vec![0, 0, 3, 4, 5]);
}

#[test]
fn show_order_and_hand_result_components() {
    let config = Config::new(0);
    let mut game = go_scenario_game(config);
    play_go_scenario(&mut game);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.show_stage(), Some(ShowStage::NonDealerHand));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.scores(), [7, 2]);
    assert_eq!(game.hand_result(), None);
    assert_eq!(game.legal_moves().as_slice(), &[Action::CountNext]);
    assert!(game.legal_moves_for(Seat::Zero).is_empty());

    assert_reject(
        &mut game,
        Some(Seat::Zero),
        Action::CountNext,
        IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Zero,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::PlayCard(c(Rank::Nine, S)),
        IllegalMove::ActionNotAllowed {
            phase: Phase::Show,
            action: Action::PlayCard(c(Rank::Nine, S)),
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::Go,
        IllegalMove::ActionNotAllowed {
            phase: Phase::Show,
            action: Action::Go,
        },
    );

    // Non-dealer's hand scores first: 7 points.
    let event = game.apply(Action::CountNext).unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.phase_before, Phase::Show);
    assert_eq!(event.phase_after, Phase::Show);
    assert_eq!(event.points, [0, 7]);
    assert_eq!(event.counted_stage, Some(ShowStage::NonDealerHand));
    assert_eq!(event.revealed_starter, None);
    assert_eq!(event.hand_result, None);
    assert!(!event.match_over);
    assert_eq!(game.scores(), [7, 9]);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.show_stage(), Some(ShowStage::DealerHand));
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.hand_result(), None);

    // Dealer's hand scores second: 8 points.
    let event = game.apply(Action::CountNext).unwrap();
    assert_eq!(event.actor, Seat::Zero);
    assert_eq!(event.points, [8, 0]);
    assert_eq!(event.counted_stage, Some(ShowStage::DealerHand));
    assert_eq!(event.hand_result, None);
    assert_eq!(game.scores(), [15, 9]);
    assert_eq!(game.show_stage(), Some(ShowStage::Crib));
    assert_eq!(game.current_player(), Some(Seat::Zero));

    // Crib scores last: 14 points and completes the hand.
    let event = game.apply(Action::CountNext).unwrap();
    assert_eq!(event.actor, Seat::Zero);
    assert_eq!(event.phase_before, Phase::Show);
    assert_eq!(event.phase_after, Phase::HandComplete);
    assert_eq!(event.points, [14, 0]);
    assert_eq!(event.counted_stage, Some(ShowStage::Crib));
    assert_eq!(event.hand_result, Some(game.hand_result().unwrap()));
    assert!(!event.match_over);
    assert_eq!(game.scores(), [29, 9]);
    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.show_stage(), None);
    assert_eq!(game.current_player(), None);
    assert!(game.legal_moves().is_empty());

    let result = game.hand_result().unwrap();
    assert_eq!(result.dealer, Seat::Zero);
    assert_eq!(result.starter, c(Rank::Two, C));
    assert_eq!(result.heels, 0);
    assert_eq!(result.pegging_points, [7, 2]);
    assert_eq!(result.pegging_fifteens, [0, 0]);
    assert_eq!(result.pegging_thirty_ones, [0, 0]);
    assert_eq!(result.pegging_pairs, [6, 0]);
    assert_eq!(result.pegging_runs, [0, 0]);
    assert_eq!(result.pegging_last_card, [1, 2]);
    assert_eq!(
        result.hand_scores[Seat::Zero.index() as usize],
        HandScore::new(0, 2, 6, 0, 0)
    );
    assert_eq!(
        result.hand_scores[Seat::One.index() as usize],
        HandScore::new(4, 0, 3, 0, 0)
    );
    assert_eq!(result.crib_score, HandScore::new(4, 0, 5, 5, 0));
    assert_eq!(result.crib_owner, Seat::Zero);
    assert_eq!(result.stages_counted, 3);
    assert_eq!(result.points_this_hand, [29, 9]);
    assert_eq!(result.final_scores, [29, 9]);
    assert_eq!(result.winner, None);
    assert!(!result.game_over);

    // Cross-check the recorded components against the public scoring
    // functions and verify every pegging component adds up.
    for seat in Seat::ALL {
        let index = seat.index() as usize;
        let mut cards = [c(Rank::Two, C); 5];
        for (slot, &card) in cards[..4]
            .iter_mut()
            .zip(game.kept_hand(seat).as_slice().iter())
        {
            *slot = card;
        }
        cards[4] = c(Rank::Two, C);
        assert_eq!(result.hand_scores[index], score_hand(&cards));
    }
    let mut crib_cards = [c(Rank::Two, C); 5];
    for (slot, &card) in crib_cards[..4]
        .iter_mut()
        .zip(game.crib().as_slice().iter())
    {
        *slot = card;
    }
    crib_cards[4] = c(Rank::Two, C);
    assert_eq!(result.crib_score, score_crib(&crib_cards));
    for index in 0..2 {
        let pegging_sum = result.pegging_fifteens[index]
            + result.pegging_thirty_ones[index]
            + result.pegging_pairs[index]
            + result.pegging_runs[index]
            + result.pegging_last_card[index];
        assert_eq!(pegging_sum, result.pegging_points[index]);
        let expected_total =
            u16::from(result.pegging_points[index]) + u16::from(result.hand_scores[index].total);
        assert_eq!(
            result.points_this_hand[index],
            expected_total
                + if index == result.dealer.index() as usize {
                    u16::from(result.heels) + u16::from(result.crib_score.total)
                } else {
                    0
                }
        );
    }

    assert_reject(
        &mut game,
        None,
        Action::CountNext,
        IllegalMove::HandComplete,
    );
}

#[test]
fn show_scores_the_twenty_nine_hand() {
    let mut game = rig_pegging(
        [
            c(Rank::Ace, C),
            c(Rank::Three, D),
            c(Rank::Seven, H),
            c(Rank::Nine, S),
        ],
        [
            c(Rank::Five, C),
            c(Rank::Five, D),
            c(Rank::Five, H),
            c(Rank::Jack, S),
        ],
        c(Rank::Five, S),
        Config::new(0),
    );
    while game.phase() == Phase::Pegging {
        let action = game.legal_moves().as_slice()[0];
        game.apply(action).unwrap();
    }
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.show_stage(), Some(ShowStage::NonDealerHand));
    let event = game.apply(Action::CountNext).unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.points, [0, 29]);
    assert_eq!(event.counted_stage, Some(ShowStage::NonDealerHand));
    assert_eq!(game.show_stage(), Some(ShowStage::DealerHand));

    while game.phase() == Phase::Show {
        game.apply(Action::CountNext).unwrap();
    }
    let result = game.hand_result().unwrap();
    assert_eq!(
        result.hand_scores[Seat::One.index() as usize],
        HandScore::new(16, 12, 0, 0, 1)
    );
    assert_eq!(result.hand_scores[Seat::One.index() as usize].total, 29);
    assert_eq!(result.stages_counted, 3);
}

#[test]
fn match_ends_immediately_during_pegging() {
    let config = Config::new(0).with_winning_score(2);
    let mut game = rig_pegging(
        [
            c(Rank::Four, H),
            c(Rank::Two, C),
            c(Rank::Seven, S),
            c(Rank::Eight, D),
        ],
        [
            c(Rank::Five, C),
            c(Rank::Six, D),
            c(Rank::Nine, H),
            c(Rank::King, S),
        ],
        c(Rank::Three, C),
        config,
    );
    assert_eq!(game.phase(), Phase::Pegging);
    assert_eq!(
        game.apply(Action::PlayCard(c(Rank::Five, C)))
            .unwrap()
            .points,
        [0, 0]
    );
    assert_eq!(
        game.apply(Action::PlayCard(c(Rank::Four, H)))
            .unwrap()
            .points,
        [0, 0]
    );

    // Non-dealer makes 15 with 5-4-6: fifteen (2) + run of three (3) = 5,
    // crossing the winning score of 2. Play stops immediately.
    let event = game.apply(Action::PlayCard(c(Rank::Six, D))).unwrap();
    assert_eq!(event.points, [0, 5]);
    assert_eq!(event.phase_before, Phase::Pegging);
    assert_eq!(event.phase_after, Phase::HandComplete);
    assert!(event.match_over);
    let result = event.hand_result.unwrap();
    assert_eq!(result.stages_counted, 0);
    assert_eq!(result.heels, 0);
    assert_eq!(result.pegging_points, [0, 5]);
    assert_eq!(result.pegging_fifteens, [0, 2]);
    assert_eq!(result.pegging_runs, [0, 3]);
    assert_eq!(result.pegging_pairs, [0, 0]);
    assert_eq!(result.pegging_last_card, [0, 0]);
    assert_eq!(result.hand_scores, [HandScore::default(); 2]);
    assert_eq!(result.crib_score, HandScore::default());
    assert_eq!(result.points_this_hand, [0, 5]);
    assert_eq!(result.final_scores, [0, 5]);
    assert_eq!(result.winner, Some(Seat::One));
    assert!(result.game_over);
    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert_eq!(game.show_stage(), None);
    assert!(game.legal_moves().is_empty());
    assert_eq!(game.hand(Seat::One).len(), 2);
    assert_eq!(game.hand(Seat::Zero).len(), 3);
    assert_eq!(game.kept_hand(Seat::One).len(), 4);
    assert_eq!(game.kept_hand(Seat::Zero).len(), 4);
    assert_eq!(game.pegging_sequence().len(), 3);
    assert_eq!(game.winner(), Some(Seat::One));
    assert!(game.is_match_over());

    let before = game.clone();
    assert_eq!(game.apply(Action::Go), Err(IllegalMove::MatchOver));
    assert_eq!(game.start_next_hand(1), Err(IllegalMove::MatchOver));
    assert_eq!(game, before);
}

#[test]
fn match_ends_immediately_during_show() {
    // In the go scenario the pegging totals are dealer 7, non-dealer 2, and
    // the non-dealer hand scores 7. A target of 9 lets the non-dealer win on
    // the very first show stage before the dealer hand or crib is counted.
    let config = Config::new(0).with_winning_score(9);
    let mut game = go_scenario_game(config);
    play_go_scenario(&mut game);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.scores(), [7, 2]);

    let event = game.apply(Action::CountNext).unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.points, [0, 7]);
    assert_eq!(event.counted_stage, Some(ShowStage::NonDealerHand));
    assert_eq!(event.phase_after, Phase::HandComplete);
    assert!(event.match_over);
    let result = event.hand_result.unwrap();
    assert_eq!(result.stages_counted, 1);
    assert_eq!(result.pegging_points, [7, 2]);
    assert_eq!(
        result.hand_scores[Seat::One.index() as usize],
        HandScore::new(4, 0, 3, 0, 0)
    );
    // The dealer hand would score 8, but it was never counted.
    assert_eq!(
        result.hand_scores[Seat::Zero.index() as usize],
        HandScore::default()
    );
    assert_eq!(result.crib_score, HandScore::default());
    assert_eq!(result.points_this_hand, [7, 9]);
    assert_eq!(result.final_scores, [7, 9]);
    assert_eq!(result.winner, Some(Seat::One));
    assert!(result.game_over);
    assert_eq!(game.scores(), [7, 9]);
    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert_eq!(game.show_stage(), None);
    assert!(game.legal_moves().is_empty());
    assert_eq!(game.winner(), Some(Seat::One));
    assert!(game.is_match_over());
    assert_eq!(game.start_next_hand(1), Err(IllegalMove::MatchOver));
}

#[test]
fn default_match_ends_at_121() {
    let mut game = Game::new(Config::new(7));
    assert_eq!(game.config().winning_score, 121);
    let mut hands = 1u32;
    let mut guard = 0;
    while !game.is_match_over() {
        if game.phase() == Phase::HandComplete {
            game.start_next_hand(7 + u64::from(hands)).unwrap();
            hands += 1;
        } else {
            let action = game.legal_moves().as_slice()[0];
            game.apply(action).unwrap();
        }
        guard += 1;
        assert!(guard < 5000, "match did not terminate");
    }
    assert_eq!(hands, 13);
    assert_eq!(game.hand_number(), 13);
    assert_eq!(game.scores(), [129, 114]);
    assert_eq!(game.winner(), Some(Seat::Zero));
    assert!(game.is_match_over());
    let result = game.hand_result().unwrap();
    assert_eq!(result.winner, Some(Seat::Zero));
    assert!(result.game_over);
    assert_eq!(result.final_scores, [129, 114]);
    assert!(game.scores()[0] >= 121);
    assert!(game.scores()[1] < 121);
    assert_eq!(game.state_hash(), 0x2966_77bf_e52f_ee79);
    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert!(game.legal_moves().is_empty());
    assert_eq!(game.apply(Action::Go), Err(IllegalMove::MatchOver));
    assert_eq!(game.start_next_hand(100), Err(IllegalMove::MatchOver));
}

#[test]
fn masked_view_redacts_discard_crib_and_opponent_cards() {
    let non_dealer = [
        c(Rank::Two, C),
        c(Rank::Three, D),
        c(Rank::Four, H),
        c(Rank::Five, S),
        c(Rank::Six, C),
        c(Rank::Seven, D),
    ];
    let dealer = [
        c(Rank::Eight, H),
        c(Rank::Nine, S),
        c(Rank::Ten, C),
        c(Rank::Jack, D),
        c(Rank::Queen, H),
        c(Rank::King, S),
    ];
    let starter = c(Rank::Two, S);
    let config = Config::new(0);
    let mut game = rig_game(non_dealer, dealer, starter, config);

    // Discard, before anyone has acted.
    let view_one = game.masked_view(Seat::One);
    assert_eq!(view_one.viewer, Seat::One);
    assert_eq!(view_one.phase, Phase::Discard);
    assert_eq!(view_one.dealer, Seat::Zero);
    assert_eq!(view_one.current_player, Some(Seat::One));
    assert_eq!(view_one.hand_number, 1);
    assert_eq!(view_one.winning_score, 121);
    assert_eq!(view_one.scores, [0, 0]);
    assert_eq!(view_one.viewer_hand, *game.hand(Seat::One));
    assert_eq!(view_one.viewer_hand.len(), 6);
    assert_eq!(view_one.viewer_kept_hand.len(), 0);
    assert_eq!(view_one.opponent_hand, None);
    assert_eq!(view_one.opponent_hand_count, 6);
    assert_eq!(view_one.crib, None);
    assert_eq!(view_one.crib_count, 0);
    assert_eq!(view_one.starter, None);
    assert_eq!(view_one.hand_result, None);
    assert!(view_one.pegging_sequence().is_empty());
    assert_eq!(view_one.legal_moves.len(), 15);
    assert!(view_one.hand_is_visible(Seat::One));
    assert!(!view_one.hand_is_visible(Seat::Zero));
    assert!(!view_one.crib_is_revealed());
    assert_eq!(view_one.hand_count(Seat::One), 6);
    assert_eq!(view_one.hand_count(Seat::Zero), 6);
    // Hidden dealer card 8H (index 32) never appears in the view debug output.
    let debug = format!("{view_one:?}");
    assert!(!debug.contains("Card(32)"));
    assert!(!debug.contains("seed"));

    let view_zero = game.masked_view(Seat::Zero);
    assert_eq!(view_zero.viewer_hand, *game.hand(Seat::Zero));
    assert_eq!(view_zero.opponent_hand, None);
    assert_eq!(view_zero.opponent_hand_count, 6);
    assert_eq!(view_zero.crib, None);
    assert_eq!(view_zero.starter, None);
    assert!(view_zero.legal_moves.is_empty());

    // Non-dealer discards: the dealer owns the crib but cannot see its cards.
    game.apply_as(Seat::One, Action::Discard(non_dealer[0], non_dealer[1]))
        .unwrap();
    let view_zero = game.masked_view(Seat::Zero);
    assert_eq!(view_zero.current_player, Some(Seat::Zero));
    assert_eq!(view_zero.viewer_hand.len(), 6);
    assert_eq!(view_zero.opponent_hand, None);
    assert_eq!(view_zero.opponent_hand_count, 4);
    assert_eq!(view_zero.crib, None);
    assert_eq!(view_zero.crib_count, 2);
    assert!(!view_zero.crib_is_revealed());
    assert_eq!(view_zero.starter, None);
    assert_eq!(view_zero.legal_moves.len(), 15);

    let view_one = game.masked_view(Seat::One);
    assert_eq!(view_one.viewer_hand.len(), 4);
    assert_eq!(view_one.viewer_kept_hand.len(), 4);
    assert_eq!(view_one.viewer_kept_hand, *game.kept_hand(Seat::One));
    assert_eq!(view_one.opponent_hand, None);
    assert_eq!(view_one.opponent_hand_count, 6);
    assert_eq!(view_one.crib, None);
    assert_eq!(view_one.crib_count, 2);
    assert!(view_one.legal_moves.is_empty());

    // Dealer discards: starter turns up, crib still hidden from both.
    game.apply_as(Seat::Zero, Action::Discard(dealer[0], dealer[1]))
        .unwrap();
    for seat in Seat::ALL {
        let view = game.masked_view(seat);
        assert_eq!(view.phase, Phase::Pegging);
        assert_eq!(view.starter, Some(starter));
        assert_eq!(view.crib, None);
        assert_eq!(view.crib_count, 4);
        assert!(!view.crib_is_revealed());
        assert_eq!(view.opponent_hand, None);
        assert!(!view.hand_is_visible(seat.other()));
        assert_eq!(view.opponent_hand_count, 4);
        assert_eq!(view.viewer_hand.len(), 4);
    }
    let view_one = game.masked_view(Seat::One);
    assert_eq!(view_one.legal_moves.len(), 4);
    assert_eq!(view_one.current_player, Some(Seat::One));
    let view_zero = game.masked_view(Seat::Zero);
    assert!(view_zero.legal_moves.is_empty());

    // Crib cards never appear in a hidden masked view.
    let hidden_crib_card = *game.crib().as_slice().first().unwrap();
    let debug = format!("{view_one:?}");
    if !game.hand(Seat::One).contains(hidden_crib_card)
        && !game.hand(Seat::Zero).contains(hidden_crib_card)
        && hidden_crib_card != starter
    {
        assert!(!debug.contains(&format!("Card({})", hidden_crib_card.index())));
    }
}

#[test]
fn masked_view_during_pegging_and_go_hides_hands() {
    let mut game = go_scenario_game(Config::new(0));
    game.apply(Action::PlayCard(c(Rank::Ten, C))).unwrap();
    game.apply(Action::PlayCard(c(Rank::Ten, S))).unwrap();
    game.apply(Action::PlayCard(c(Rank::Six, D))).unwrap();

    assert_eq!(game.running_count(), 26);
    assert_eq!(game.current_player(), Some(Seat::Zero));

    let view_zero = game.masked_view(Seat::Zero);
    assert_eq!(view_zero.phase, Phase::Pegging);
    assert_eq!(view_zero.current_player, Some(Seat::Zero));
    assert_eq!(view_zero.starter, Some(c(Rank::Two, C)));
    assert_eq!(view_zero.viewer_hand, *game.hand(Seat::Zero));
    assert_eq!(view_zero.viewer_hand.len(), 3);
    assert_eq!(view_zero.opponent_hand, None);
    assert_eq!(view_zero.opponent_hand_count, 2);
    assert_eq!(view_zero.crib, None);
    assert_eq!(view_zero.crib_count, 4);
    assert_eq!(view_zero.running_count, 26);
    assert_eq!(view_zero.pegging_sequence().len(), 3);
    assert_eq!(view_zero.legal_moves.as_slice(), &[Action::Go]);
    assert!(!view_zero.hand_is_visible(Seat::One));
    assert_eq!(view_zero.hand_count(Seat::One), 2);
    let debug = format!("{view_zero:?}");
    assert!(!debug.contains("Card(45)")); // non-dealer's hidden 8S
    assert!(!debug.contains("seed"));

    let view_one = game.masked_view(Seat::One);
    assert_eq!(view_one.current_player, Some(Seat::Zero));
    assert_eq!(view_one.viewer_hand, *game.hand(Seat::One));
    assert_eq!(view_one.viewer_hand.len(), 2);
    assert_eq!(view_one.opponent_hand, None);
    assert_eq!(view_one.opponent_hand_count, 3);
    assert_eq!(view_one.crib, None);
    assert!(view_one.legal_moves.is_empty());

    // After the dealer says go, the non-dealer must also go, but still sees
    // only their own hand and public pegging history.
    game.apply(Action::Go).unwrap();
    let view_one = game.masked_view(Seat::One);
    assert_eq!(view_one.current_player, Some(Seat::One));
    assert_eq!(view_one.opponent_hand, None);
    assert_eq!(view_one.opponent_hand_count, 3);
    assert_eq!(view_one.crib, None);
    assert_eq!(view_one.legal_moves.as_slice(), &[Action::Go]);
    assert_eq!(view_one.hand_count(Seat::One), 2);
    assert_eq!(view_one.hand_count(Seat::Zero), 3);
    let debug = format!("{view_one:?}");
    assert!(!debug.contains("Card(20)")); // dealer's hidden 9D
    assert!(!debug.contains("seed"));
}

#[test]
fn masked_view_reveals_hands_in_show_and_crib_at_crib_stage() {
    let mut game = go_scenario_game(Config::new(0));
    play_go_scenario(&mut game);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.show_stage(), Some(ShowStage::NonDealerHand));

    // Show begins: both four-card kept hands are revealed, crib stays hidden.
    for seat in Seat::ALL {
        let view = game.masked_view(seat);
        assert_eq!(view.phase, Phase::Show);
        assert_eq!(view.show_stage, Some(ShowStage::NonDealerHand));
        assert_eq!(view.viewer_hand, *game.kept_hand(seat));
        assert_eq!(view.viewer_hand.len(), 4);
        assert_eq!(view.viewer_kept_hand, *game.kept_hand(seat));
        assert_eq!(view.opponent_hand, Some(*game.kept_hand(seat.other())));
        assert!(view.hand_is_visible(Seat::Zero));
        assert!(view.hand_is_visible(Seat::One));
        assert_eq!(view.crib, None);
        assert_eq!(view.crib_count, 4);
        assert!(!view.crib_is_revealed());
        assert_eq!(view.hand_result, None);
        assert_eq!(view.starter, Some(c(Rank::Two, C)));
        assert_eq!(view.hand_count(Seat::One), 4);
        assert_eq!(view.hand_count(Seat::Zero), 4);
    }
    assert_eq!(
        game.masked_view(Seat::One).legal_moves.as_slice(),
        &[Action::CountNext]
    );
    assert!(game.masked_view(Seat::Zero).legal_moves.is_empty());

    game.apply(Action::CountNext).unwrap();
    assert_eq!(game.show_stage(), Some(ShowStage::DealerHand));
    let view = game.masked_view(Seat::One);
    assert_eq!(view.show_stage, Some(ShowStage::DealerHand));
    assert_eq!(view.crib, None);
    assert_eq!(view.hand_result, None);
    assert_eq!(view.legal_moves.len(), 0);
    assert_eq!(
        game.masked_view(Seat::Zero).legal_moves.as_slice(),
        &[Action::CountNext]
    );

    // Crib stage: crib cards are revealed to both viewers.
    game.apply(Action::CountNext).unwrap();
    assert_eq!(game.show_stage(), Some(ShowStage::Crib));
    for seat in Seat::ALL {
        let view = game.masked_view(seat);
        assert_eq!(view.show_stage, Some(ShowStage::Crib));
        assert_eq!(view.crib, Some(*game.crib()));
        assert_eq!(view.crib_count, 4);
        assert!(view.crib_is_revealed());
        assert_eq!(view.opponent_hand, Some(*game.kept_hand(seat.other())));
        assert_eq!(view.hand_result, None);
    }
    assert_eq!(
        game.masked_view(Seat::Zero).legal_moves.as_slice(),
        &[Action::CountNext]
    );
    assert!(game.masked_view(Seat::One).legal_moves.is_empty());

    // Complete: all cards stay revealed, result is published, no moves.
    game.apply(Action::CountNext).unwrap();
    assert_eq!(game.phase(), Phase::HandComplete);
    for seat in Seat::ALL {
        let view = game.masked_view(seat);
        assert_eq!(view.phase, Phase::HandComplete);
        assert_eq!(view.show_stage, None);
        assert_eq!(view.crib, Some(*game.crib()));
        assert_eq!(view.opponent_hand, Some(*game.kept_hand(seat.other())));
        assert_eq!(view.viewer_hand, *game.kept_hand(seat));
        assert_eq!(view.hand_result, game.hand_result());
        assert!(view.legal_moves.is_empty());
        assert_eq!(view.scores, [29, 9]);
        assert_eq!(view.winner, None);
        assert!(!view.is_match_over);
    }
}

#[test]
fn replay_hash_determinism_and_clone() {
    let config = Config::new(123);
    let mut a = Game::new(config);
    let mut b = Game::new(config);
    let initial_hash = a.state_hash();
    assert_eq!(a, b);
    assert_eq!(a.state_hash(), b.state_hash());

    let mut transcript = Vec::new();
    let mut steps = 0;
    while a.phase() != Phase::HandComplete {
        let actor = a.current_player().unwrap();
        let action = a.legal_moves().as_slice()[0];
        transcript.push((actor, action));
        let event_a = a.apply(action).unwrap();
        let event_b = b.apply_as(actor, action).unwrap();
        assert_eq!(event_a, event_b);
        assert_eq!(a, b);
        assert_eq!(a.state_hash(), b.state_hash());
        steps += 1;
        assert!(steps < 200);
    }
    assert!(steps >= 10);
    assert_ne!(a.state_hash(), initial_hash);
    assert!(a.hand_result().is_some());

    // Clones are full snapshot round-trips.
    let clone = a.clone();
    assert_eq!(clone, a);
    assert_eq!(clone.state_hash(), a.state_hash());

    // Replaying the recorded transcript reproduces the exact final state.
    let mut replay = Game::new(config);
    for (actor, action) in &transcript {
        replay.apply_as(*actor, *action).unwrap();
    }
    assert_eq!(replay, a);
    assert_eq!(replay.state_hash(), a.state_hash());

    // A different first discard produces a different state and hash.
    let mut different = Game::new(config);
    let alternative = different.legal_moves().as_slice()[1];
    different.apply(alternative).unwrap();
    let mut same = Game::new(config);
    same.apply(transcript[0].1).unwrap();
    assert_ne!(different.state_hash(), same.state_hash());
    assert_ne!(different, same);
}

#[test]
fn legal_moves_and_rejections_leave_state_unchanged() {
    let mut game = go_scenario_game(Config::new(0));

    // Legal move ordering during pegging: playable cards in sorted hand
    // order, never Go while a card fits.
    let sorted_one: Vec<Action> = game
        .hand(Seat::One)
        .as_slice()
        .iter()
        .map(|&card| Action::PlayCard(card))
        .collect();
    assert_eq!(game.legal_moves().as_slice(), sorted_one.as_slice());
    assert_eq!(game.legal_actions(), game.legal_moves());
    assert!(game.legal_moves().contains(sorted_one[0]));
    assert!(game.legal_moves_for(Seat::Zero).is_empty());

    assert_reject(
        &mut game,
        Some(Seat::Zero),
        Action::PlayCard(c(Rank::Ten, S)),
        IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Zero,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::PlayCard(c(Rank::Ten, S)),
        IllegalMove::CardNotInHand {
            seat: Seat::One,
            card: c(Rank::Ten, S),
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::Discard(c(Rank::Ten, C), c(Rank::Six, D)),
        IllegalMove::ActionNotAllowed {
            phase: Phase::Pegging,
            action: Action::Discard(c(Rank::Ten, C), c(Rank::Six, D)),
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::CountNext,
        IllegalMove::ActionNotAllowed {
            phase: Phase::Pegging,
            action: Action::CountNext,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::Go,
        IllegalMove::MustPlay { seat: Seat::One },
    );

    // Advance to a count where only Go is legal and verify the ordering there.
    game.apply(Action::PlayCard(c(Rank::Ten, C))).unwrap();
    game.apply(Action::PlayCard(c(Rank::Ten, S))).unwrap();
    game.apply(Action::PlayCard(c(Rank::Six, D))).unwrap();
    assert_eq!(game.legal_moves().as_slice(), &[Action::Go]);
    assert_eq!(game.legal_moves().len(), 1);
    assert!(game.legal_moves().contains(Action::Go));

    play_go_scenario_tail(&mut game);
    assert_eq!(game.phase(), Phase::Show);
    assert_eq!(game.legal_moves().as_slice(), &[Action::CountNext]);
    assert!(game.legal_moves_for(Seat::Zero).is_empty());
    assert_reject(
        &mut game,
        Some(Seat::Zero),
        Action::CountNext,
        IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Zero,
        },
    );
    assert_reject(
        &mut game,
        None,
        Action::Discard(c(Rank::Ten, C), c(Rank::Six, D)),
        IllegalMove::ActionNotAllowed {
            phase: Phase::Show,
            action: Action::Discard(c(Rank::Ten, C), c(Rank::Six, D)),
        },
    );
    while game.phase() != Phase::HandComplete {
        game.apply(Action::CountNext).unwrap();
    }
    assert!(game.legal_moves().is_empty());
    assert!(game.legal_moves_for(Seat::Zero).is_empty());
    assert!(game.legal_moves_for(Seat::One).is_empty());
    assert_reject(
        &mut game,
        None,
        Action::CountNext,
        IllegalMove::HandComplete,
    );
    assert_reject(
        &mut game,
        Some(Seat::One),
        Action::Go,
        IllegalMove::HandComplete,
    );
}

fn play_go_scenario_tail(game: &mut Game) {
    // The first three plays of the go scenario (10C, 10S, 6D) have already
    // been applied.
    let actions = [
        (Seat::Zero, Action::Go),
        (Seat::One, Action::Go),
        (Seat::One, Action::PlayCard(c(Rank::Eight, S))),
        (Seat::Zero, Action::PlayCard(c(Rank::Eight, C))),
        (Seat::One, Action::PlayCard(c(Rank::Seven, H))),
        (Seat::Zero, Action::Go),
        (Seat::Zero, Action::PlayCard(c(Rank::Nine, D))),
        (Seat::Zero, Action::PlayCard(c(Rank::Nine, H))),
    ];
    for (seat, action) in actions {
        game.apply_as(seat, action).unwrap();
    }
}
