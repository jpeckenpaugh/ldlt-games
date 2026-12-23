//! Golden deal, determinism, and state-hash tests for `ldlt-solitaire`.

use ldlt_cards::{Card, Deck};
use ldlt_rng::SplitMix64;
use ldlt_solitaire::{
    Action, ActionList, CardSet, Config, DealError, DrawMode, Game, GameStatus, PileRef, Suit,
};

fn card_index(card: Card) -> u8 {
    card.index()
}

fn tableau_indices(game: &Game, column: u8) -> Vec<(u8, bool)> {
    game.tableau(column)
        .expect("valid column")
        .iter()
        .map(|slot| (slot.card().index(), slot.is_face_up()))
        .collect()
}

fn stock_indices(game: &Game) -> Vec<u8> {
    game.stock().iter().copied().map(card_index).collect()
}

fn waste_indices(game: &Game) -> Vec<u8> {
    game.waste().iter().copied().map(card_index).collect()
}

#[test]
fn initial_deal_golden_seed_zero_draw_one() {
    let config = Config::new(0, DrawMode::One);
    let game = Game::new(config);

    assert_eq!(game.config(), config);
    assert_eq!(game.seed(), 0);
    assert_eq!(game.draw_mode(), DrawMode::One);
    assert_eq!(game.draw_mode().count(), 1);

    assert_eq!(tableau_indices(&game, 0), vec![(35, true)]);
    assert_eq!(tableau_indices(&game, 1), vec![(12, false), (29, true)]);
    assert_eq!(
        tableau_indices(&game, 2),
        vec![(18, false), (43, false), (32, true)]
    );
    assert_eq!(
        tableau_indices(&game, 3),
        vec![(3, false), (51, false), (31, false), (49, true)]
    );
    assert_eq!(
        tableau_indices(&game, 4),
        vec![
            (19, false),
            (47, false),
            (45, false),
            (39, false),
            (25, true)
        ]
    );
    assert_eq!(
        tableau_indices(&game, 5),
        vec![
            (2, false),
            (21, false),
            (27, false),
            (16, false),
            (41, false),
            (23, true)
        ]
    );
    assert_eq!(
        tableau_indices(&game, 6),
        vec![
            (11, false),
            (48, false),
            (37, false),
            (13, false),
            (20, false),
            (33, false),
            (17, true)
        ]
    );

    assert_eq!(game.stock_len(), 24);
    assert_eq!(
        stock_indices(&game),
        vec![
            46, 36, 8, 40, 14, 24, 44, 9, 15, 0, 10, 6, 34, 7, 50, 38, 30, 1, 28, 4, 26, 5, 42, 22
        ]
    );
    assert_eq!(game.waste_len(), 0);
    assert!(game.waste().is_empty());
    assert_eq!(game.waste_top(), None);

    for suit in Suit::ALL {
        assert!(game.foundation(suit).is_empty());
        assert_eq!(game.foundation_top(suit), None);
    }
    let foundations = game.foundations();
    assert_eq!(foundations.len(), 4);
    assert!(foundations.iter().all(|pile| pile.is_empty()));

    assert_eq!(game.remaining(), 52);
    assert!(!game.is_won());
    assert_eq!(game.status(), GameStatus::InProgress);
    assert_eq!(game.state_hash(), 0xE264_835F_B8F2_9391);

    // Every card is present exactly once across all piles, face-down included.
    let mut seen = CardSet::empty();
    for column in 0..7u8 {
        for slot in game.tableau(column).unwrap() {
            assert!(seen.insert(slot.card()));
        }
    }
    for &card in game.stock() {
        assert!(seen.insert(card));
    }
    for &card in game.waste() {
        assert!(seen.insert(card));
    }
    for suit in Suit::ALL {
        for &card in game.foundation(suit) {
            assert!(seen.insert(card));
        }
    }
    assert_eq!(seen, CardSet::full());

    assert!(game.tableau(7).is_none());
    assert_eq!(game.tableau_top(7), None);
}

#[test]
fn initial_deal_golden_seed_42_draw_three() {
    let config = Config::new(42, DrawMode::Three);
    let game = Game::new(config);

    assert_eq!(tableau_indices(&game, 0), vec![(9, true)]);
    assert_eq!(tableau_indices(&game, 1), vec![(10, false), (8, true)]);
    assert_eq!(
        tableau_indices(&game, 2),
        vec![(37, false), (34, false), (2, true)]
    );
    assert_eq!(
        tableau_indices(&game, 3),
        vec![(11, false), (23, false), (21, false), (50, true)]
    );
    assert_eq!(
        tableau_indices(&game, 4),
        vec![
            (5, false),
            (30, false),
            (38, false),
            (47, false),
            (24, true)
        ]
    );
    assert_eq!(
        tableau_indices(&game, 5),
        vec![
            (20, false),
            (41, false),
            (45, false),
            (44, false),
            (3, false),
            (49, true)
        ]
    );
    assert_eq!(
        tableau_indices(&game, 6),
        vec![
            (35, false),
            (15, false),
            (29, false),
            (48, false),
            (51, false),
            (32, false),
            (16, true)
        ]
    );
    assert_eq!(
        stock_indices(&game),
        vec![
            6, 28, 12, 39, 40, 0, 26, 25, 22, 4, 46, 36, 27, 42, 31, 17, 14, 43, 18, 13, 19, 1, 33,
            7
        ]
    );
    assert_eq!(game.stock_len(), 24);
    assert_eq!(game.draw_mode().count(), 3);
    assert_eq!(game.state_hash(), 0x31AF_578E_F5CB_5EBB);
}

#[test]
fn same_seed_deals_identical_state_and_different_config_changes_hash() {
    let config = Config::new(0, DrawMode::One);
    let a = Game::new(config);
    let b = Game::new(config);
    assert_eq!(a, b);
    assert_eq!(a.state_hash(), b.state_hash());

    let seeded_differently = Game::new(Config::new(1, DrawMode::One));
    assert_ne!(a, seeded_differently);

    // The draw count is hashed even while the board layout is the same.
    let draw_three = Game::new(Config::new(0, DrawMode::Three));
    assert_eq!(a.tableau(0), draw_three.tableau(0));
    assert_eq!(stock_indices(&a), stock_indices(&draw_three));
    assert_ne!(a.state_hash(), draw_three.state_hash());

    // The hash also includes hidden face-down card identities; the dedicated
    // internal test mutates only a face-down card and checks the hash moves.
    assert_eq!(
        Game::new(config).state_hash(),
        0xE264_835F_B8F2_9391,
        "state hash must be deterministic across calls"
    );
}

#[test]
fn seeded_deal_matches_manual_shuffle_of_standard_deck() {
    for (seed, mode) in [
        (0u64, DrawMode::One),
        (42, DrawMode::Three),
        (u64::MAX, DrawMode::One),
    ] {
        let config = Config::new(seed, mode);
        let mut deck = Deck::standard();
        deck.shuffle(&mut SplitMix64::new(seed));
        let manual = Game::from_deck(config, deck).unwrap();
        let seeded = Game::new(config);
        assert_eq!(seeded, manual);
        assert_eq!(seeded.state_hash(), manual.state_hash());
    }
}

#[test]
fn draw_history_hashes_are_deterministic() {
    let mut one = Game::new(Config::new(0, DrawMode::One));
    assert_eq!(
        one.apply(Action::Draw),
        Ok(ldlt_solitaire::Event::Drew { count: 1 })
    );
    assert_eq!(one.waste_top().map(card_index), Some(22));
    assert_eq!(one.state_hash(), 0x02F2_A206_3A49_4B5B);

    let mut three = Game::new(Config::new(42, DrawMode::Three));
    assert_eq!(
        three.apply(Action::Draw),
        Ok(ldlt_solitaire::Event::Drew { count: 3 })
    );
    assert_eq!(waste_indices(&three), vec![7, 33, 1]);
    assert_eq!(three.waste_top().map(card_index), Some(1));
    assert_eq!(three.stock_len(), 21);
    assert_eq!(three.state_hash(), 0xEC96_D548_5CD5_E607);

    // Repeating the same transcript from a fresh game gives the same hash.
    let mut replay = Game::new(Config::new(42, DrawMode::Three));
    replay.apply(Action::Draw).unwrap();
    assert_eq!(three, replay);
    assert_eq!(three.state_hash(), replay.state_hash());
}

#[test]
fn full_pass_recycle_restores_stock_and_hash() {
    let config = Config::new(42, DrawMode::Three);
    let mut game = Game::new(config);
    let initial_stock = stock_indices(&game);
    let initial_hash = game.state_hash();

    for _ in 0..8 {
        assert_eq!(
            game.apply(Action::Draw),
            Ok(ldlt_solitaire::Event::Drew { count: 3 })
        );
    }
    assert_eq!(game.stock_len(), 0);
    assert_eq!(game.waste_len(), 24);
    assert!(game.waste_top().is_some());
    assert_ne!(game.state_hash(), initial_hash);

    assert_eq!(
        game.apply(Action::Recycle),
        Ok(ldlt_solitaire::Event::Recycled { count: 24 })
    );
    assert_eq!(game.stock_len(), 24);
    assert_eq!(game.waste_len(), 0);
    assert_eq!(stock_indices(&game), initial_stock);
    assert_eq!(game.state_hash(), initial_hash);

    // The next draw repeats the first pass's first draw.
    assert_eq!(
        game.apply(Action::Draw),
        Ok(ldlt_solitaire::Event::Drew { count: 3 })
    );
    assert_eq!(waste_indices(&game), vec![7, 33, 1]);
}

#[test]
fn initial_legal_actions_match_golden_and_each_applies() {
    let game = Game::new(Config::new(0, DrawMode::One));
    let actions = game.legal_actions();
    assert_eq!(
        actions.as_slice(),
        &[
            Action::Draw,
            Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Tableau(3),
                count: 1,
            },
            Action::Move {
                from: PileRef::Tableau(4),
                to: PileRef::Foundation(Suit::Diamonds),
                count: 1,
            },
        ]
    );
    assert_eq!(actions.len(), 3);
    assert!(!actions.is_empty());
    assert!(actions.contains(Action::Draw));
    assert!(!actions.contains(Action::Recycle));
    assert_eq!(actions.iter().count(), 3);
    assert_eq!((&actions).into_iter().count(), 3);
    assert_eq!(ActionList::default().len(), 0);
    assert!(ActionList::default().is_empty());

    for &action in &actions {
        let mut next = game.clone();
        assert!(
            next.apply(action).is_ok(),
            "golden action {action:?} failed"
        );
        assert_ne!(next.state_hash(), game.state_hash());
    }
}

#[test]
fn explicit_permutation_and_deck_constructors_validate_inputs() {
    let config = Config::new(5, DrawMode::One);

    let mut cards = [Card::from_index(0).unwrap(); 52];
    for (index, slot) in cards.iter_mut().enumerate() {
        *slot = Card::from_index(index as u8).unwrap();
    }
    let from_permutation = Game::from_permutation(config, &cards).unwrap();
    let deck = Deck::from_cards(&cards).unwrap();
    let from_deck = Game::from_deck(config, deck).unwrap();
    assert_eq!(from_permutation, from_deck);
    assert_eq!(from_permutation.state_hash(), from_deck.state_hash());

    // The top/end card is dealt first to column 0.
    assert_eq!(from_permutation.tableau(0).unwrap()[0].card(), cards[51]);

    // Duplicate detection.
    let mut duplicate = cards;
    duplicate[51] = duplicate[0];
    assert_eq!(
        Game::from_permutation(config, &duplicate),
        Err(DealError::DuplicateCard(duplicate[0]))
    );

    // Incomplete decks.
    assert_eq!(
        Game::from_deck(config, Deck::empty()),
        Err(DealError::IncompleteDeck { len: 0 })
    );
    let mut short = Deck::standard();
    short.draw();
    assert_eq!(
        Game::from_deck(config, short),
        Err(DealError::IncompleteDeck { len: 51 })
    );

    assert!(DealError::IncompleteDeck { len: 51 }
        .to_string()
        .contains("52"));
    assert!(DealError::DuplicateCard(cards[0])
        .to_string()
        .contains(&cards[0].to_string()));
}
