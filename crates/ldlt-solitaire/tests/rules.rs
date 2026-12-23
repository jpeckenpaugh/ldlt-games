//! Rule, draw/recycle, public validation, and scripted-win tests.

use ldlt_cards::Card;
use ldlt_solitaire::{
    Action, Config, DrawMode, Event, Game, GameStatus, PileRef, Rank, Reject, Suit,
};

fn c(rank: Rank, suit: Suit) -> Card {
    Card::new(rank, suit)
}

/// Builds a bottom-to-top permutation from the top-first tableau deal order
/// (28 cards) and the top-first stock draw order (24 cards).
fn deck_from_draw_order(tableau_draws: &[Card; 28], stock_draws: &[Card; 24]) -> [Card; 52] {
    let placeholder = Card::from_index(0).unwrap();
    let mut cards = [placeholder; 52];
    for (offset, &card) in tableau_draws.iter().enumerate() {
        cards[51 - offset] = card;
    }
    for (offset, &card) in stock_draws.iter().enumerate() {
        cards[23 - offset] = card;
    }
    cards
}

fn scripted_win_deck() -> [Card; 52] {
    use Rank::{Ace, Eight, Five, Four, Jack, King, Nine, Queen, Seven, Six, Ten, Three, Two};
    use Suit::{Clubs, Diamonds, Hearts, Spades};

    let tableau_draws = [
        // Column 0 (1 card): A♣.
        c(Ace, Clubs),
        // Column 1 (2 cards, bottom-to-top): 3♣, 2♣.
        c(Three, Clubs),
        c(Two, Clubs),
        // Column 2 (3 cards): 6♣, 5♣, 4♣.
        c(Six, Clubs),
        c(Five, Clubs),
        c(Four, Clubs),
        // Column 3 (4 cards): 10♣, 9♣, 8♣, 7♣.
        c(Ten, Clubs),
        c(Nine, Clubs),
        c(Eight, Clubs),
        c(Seven, Clubs),
        // Column 4 (5 cards): 5♦, 4♦, 3♦, 2♦, A♦.
        c(Five, Diamonds),
        c(Four, Diamonds),
        c(Three, Diamonds),
        c(Two, Diamonds),
        c(Ace, Diamonds),
        // Column 5 (6 cards): J♦, 10♦, 9♦, 8♦, 7♦, 6♦.
        c(Jack, Diamonds),
        c(Ten, Diamonds),
        c(Nine, Diamonds),
        c(Eight, Diamonds),
        c(Seven, Diamonds),
        c(Six, Diamonds),
        // Column 6 (7 cards): 7♥, 6♥, 5♥, 4♥, 3♥, 2♥, A♥.
        c(Seven, Hearts),
        c(Six, Hearts),
        c(Five, Hearts),
        c(Four, Hearts),
        c(Three, Hearts),
        c(Two, Hearts),
        c(Ace, Hearts),
    ];

    let stock_draws = [
        c(Jack, Clubs),
        c(Queen, Clubs),
        c(King, Clubs),
        c(Queen, Diamonds),
        c(King, Diamonds),
        c(Eight, Hearts),
        c(Nine, Hearts),
        c(Ten, Hearts),
        c(Jack, Hearts),
        c(Queen, Hearts),
        c(King, Hearts),
        c(Ace, Spades),
        c(Two, Spades),
        c(Three, Spades),
        c(Four, Spades),
        c(Five, Spades),
        c(Six, Spades),
        c(Seven, Spades),
        c(Eight, Spades),
        c(Nine, Spades),
        c(Ten, Spades),
        c(Jack, Spades),
        c(Queen, Spades),
        c(King, Spades),
    ];

    deck_from_draw_order(&tableau_draws, &stock_draws)
}

fn move_to_foundation(game: &mut Game, from: PileRef, suit: Suit) -> Event {
    let action = Action::Move {
        from,
        to: PileRef::Foundation(suit),
        count: 1,
    };
    game.apply(action)
        .unwrap_or_else(|err| panic!("expected legal {action:?}, got {err:?}"))
}

#[test]
fn draw_one_moves_top_card_and_unlimited_recycles_repeat_order() {
    let config = Config::new(0, DrawMode::One);
    let mut game = Game::new(config);
    let initial_stock: Vec<u8> = game.stock().iter().map(|card| card.index()).collect();
    let initial_hash = game.state_hash();
    let top = Card::from_index(22).unwrap();

    // Recycle is rejected while the stock still has cards.
    assert_eq!(game.apply(Action::Recycle), Err(Reject::StockNotEmpty));
    assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
    assert_eq!(game.stock_len(), 23);
    assert_eq!(game.waste_len(), 1);
    assert_eq!(game.waste(), &[top]);
    assert_eq!(game.waste_top(), Some(top));
    assert!(game.legal_actions().contains(Action::Draw));
    assert!(!game.legal_actions().contains(Action::Recycle));
    assert_eq!(game.apply(Action::Recycle), Err(Reject::StockNotEmpty));

    // Draw the other 23 cards. The waste ends in the reverse of the stock.
    for _ in 0..23 {
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
    }
    assert_eq!(game.stock_len(), 0);
    assert_eq!(game.waste_len(), 24);
    assert!(game.stock().is_empty());
    assert_eq!(game.waste_top().map(|card| card.index()), Some(46));
    assert_eq!(game.apply(Action::Draw), Err(Reject::StockEmpty));

    let actions_when_exhausted = game.legal_actions();
    assert!(actions_when_exhausted.contains(Action::Recycle));
    assert!(!actions_when_exhausted.contains(Action::Draw));

    // Recycling restores the stock exactly, and the game allows it again.
    for pass in 0..2 {
        if pass > 0 {
            for _ in 0..24 {
                assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
            }
            assert_eq!(game.stock_len(), 0);
        }
        assert_eq!(
            game.apply(Action::Recycle),
            Ok(Event::Recycled { count: 24 })
        );
        assert_eq!(game.stock_len(), 24);
        assert_eq!(game.waste_len(), 0);
        assert!(game.waste().is_empty());
        assert_eq!(game.state_hash(), initial_hash);
        assert_eq!(
            game.stock()
                .iter()
                .map(|card| card.index())
                .collect::<Vec<_>>(),
            initial_stock
        );
    }
}

#[test]
fn draw_three_moves_three_cards_and_top_waste_is_playable() {
    let config = Config::new(42, DrawMode::Three);
    let mut game = Game::new(config);

    assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 3 }));
    assert_eq!(game.stock_len(), 21);
    assert_eq!(
        game.waste()
            .iter()
            .map(|card| card.index())
            .collect::<Vec<_>>(),
        vec![7, 33, 1]
    );
    assert_eq!(game.waste_top().map(|card| card.index()), Some(1));
    // Card 1 is 3♣. An empty clubs foundation requires an ace first.
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Waste,
            to: PileRef::Foundation(Suit::Clubs),
            count: 1,
        }),
        Err(Reject::FoundationNotNext {
            card: Card::from_index(1).unwrap(),
            foundation_top: None,
        })
    );

    // Only the top waste card can move; no waste action is legal here anyway.
    assert!(game.legal_actions().iter().all(|action| !matches!(
        action,
        Action::Move {
            from: PileRef::Waste,
            ..
        }
    )));

    // Seven more draws exhaust the 24-card stock exactly.
    for _ in 0..7 {
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 3 }));
    }
    assert_eq!(game.stock_len(), 0);
    assert_eq!(game.waste_len(), 24);
    assert_eq!(game.apply(Action::Draw), Err(Reject::StockEmpty));

    let before_recycle_hash = game.state_hash();
    assert_eq!(
        game.apply(Action::Recycle),
        Ok(Event::Recycled { count: 24 })
    );
    assert_eq!(game.stock_len(), 24);
    assert_eq!(game.waste_len(), 0);
    assert_eq!(game.state_hash(), Game::new(config).state_hash());
    assert_ne!(before_recycle_hash, game.state_hash());
}

#[test]
fn rejected_actions_do_not_change_state() {
    let mut game = Game::new(Config::new(42, DrawMode::Three));
    let before = game.clone();
    let hash = game.state_hash();

    let rejected = [
        (Action::Recycle, Reject::StockNotEmpty),
        (
            Action::Move {
                from: PileRef::Waste,
                to: PileRef::Tableau(0),
                count: 1,
            },
            Reject::SourceEmpty(PileRef::Waste),
        ),
        (
            Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Waste,
                count: 1,
            },
            Reject::InvalidDestination(PileRef::Waste),
        ),
        (
            Action::Move {
                from: PileRef::Stock,
                to: PileRef::Waste,
                count: 1,
            },
            Reject::InvalidSource(PileRef::Stock),
        ),
        (
            Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Tableau(7),
                count: 1,
            },
            Reject::InvalidTableauColumn(7),
        ),
        (
            Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Tableau(0),
                count: 1,
            },
            Reject::InvalidDestination(PileRef::Tableau(0)),
        ),
        (
            Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Tableau(1),
                count: 0,
            },
            Reject::InvalidCount { count: 0 },
        ),
    ];

    for (action, expected) in rejected {
        assert_eq!(game.apply(action), Err(expected), "action {action:?}");
        assert_eq!(game, before);
        assert_eq!(game.state_hash(), hash);
    }

    assert!(!Reject::InvalidCount { count: 0 }.to_string().is_empty());
}

#[test]
fn public_validation_rejects_wrong_suit_rank_king_and_bad_runs() {
    let config = Config::new(77, DrawMode::One);
    let cards = scripted_win_deck();
    let mut game = Game::from_permutation(config, &cards).unwrap();

    // Column 0 top is A♣, column 1 top is 2♣.
    // Moving 2♣ to an empty hearts foundation fails on suit.
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Tableau(1),
            to: PileRef::Foundation(Suit::Hearts),
            count: 1,
        }),
        Err(Reject::FoundationSuitMismatch {
            card: c(Rank::Two, Suit::Clubs),
            suit: Suit::Hearts,
        })
    );

    // Moving 2♣ onto A♣ as a tableau move is wrong (and not a run).
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Tableau(1),
            to: PileRef::Tableau(0),
            count: 1,
        }),
        Err(Reject::TableauBuildMismatch {
            card: c(Rank::Two, Suit::Clubs),
            onto: c(Rank::Ace, Suit::Clubs),
        })
    );

    // Move A♣ to its foundation so column 0 is empty.
    move_to_foundation(&mut game, PileRef::Tableau(0), Suit::Clubs);
    assert!(game.tableau(0).unwrap().is_empty());

    // 2♣ cannot move onto the empty column because it is not a king.
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Tableau(1),
            to: PileRef::Tableau(0),
            count: 1,
        }),
        Err(Reject::EmptyTableauNeedsKing {
            card: c(Rank::Two, Suit::Clubs),
        })
    );

    // Playing 2♣ is legal. Playing it again (now the top is 3♣) is not
    // next for the clubs foundation.
    move_to_foundation(&mut game, PileRef::Tableau(1), Suit::Clubs);
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Tableau(6),
            to: PileRef::Foundation(Suit::Clubs),
            count: 1,
        }),
        Err(Reject::FoundationSuitMismatch {
            card: c(Rank::Ace, Suit::Hearts),
            suit: Suit::Clubs,
        })
    );

    // Moving 2 cards from a column that has a face-down card underneath the
    // top during the deal is rejected as face-down.
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Tableau(2),
            to: PileRef::Tableau(0),
            count: 2,
        }),
        Err(Reject::FaceDownCard {
            column: 2,
            index: 1,
        })
    );

    // Moving a single non-king onto the empty column is rejected.
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Tableau(6),
            to: PileRef::Tableau(0),
            count: 1,
        }),
        Err(Reject::EmptyTableauNeedsKing {
            card: c(Rank::Ace, Suit::Hearts),
        })
    );
}

#[test]
fn scripted_full_win_draw_one() {
    let config = Config::new(123, DrawMode::One);
    let cards = scripted_win_deck();
    let mut game = Game::from_permutation(config, &cards).unwrap();
    let mut actions_applied = 0usize;

    // Each tableau column is a top-to-bottom ascending chain of one suit.
    // Play clubs from columns 0..=3, then J/Q/K from the stock.
    for count in 1..=4u8 {
        let column = count - 1;
        for _ in 0..count {
            let from = PileRef::Tableau(column);
            move_to_foundation(&mut game, from, Suit::Clubs);
            actions_applied += 1;
        }
    }
    assert_eq!(game.tableau(0).unwrap().len(), 0);

    for _ in 0..3 {
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
        move_to_foundation(&mut game, PileRef::Waste, Suit::Clubs);
        actions_applied += 2;
    }
    assert!(game.foundation(Suit::Clubs).len() == 13);
    assert_eq!(
        game.foundation_top(Suit::Clubs),
        Some(c(Rank::King, Suit::Clubs))
    );

    // Diamonds: columns 4 and 5, then Q/K from the stock.
    for count in 5..=6u8 {
        let column = count - 1;
        for _ in 0..count {
            let from = PileRef::Tableau(column);
            move_to_foundation(&mut game, from, Suit::Diamonds);
            actions_applied += 1;
        }
    }
    for _ in 0..2 {
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
        move_to_foundation(&mut game, PileRef::Waste, Suit::Diamonds);
        actions_applied += 2;
    }
    assert_eq!(game.foundation(Suit::Diamonds).len(), 13);

    // Hearts: column 6, then 8..K from the stock.
    for _ in 0..7 {
        let from = PileRef::Tableau(6);
        move_to_foundation(&mut game, from, Suit::Hearts);
        actions_applied += 1;
    }
    for _ in 0..6 {
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
        move_to_foundation(&mut game, PileRef::Waste, Suit::Hearts);
        actions_applied += 2;
    }
    assert_eq!(game.foundation(Suit::Hearts).len(), 13);

    // Spades: all thirteen cards are in the stock in order.
    for _ in 0..13 {
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
        move_to_foundation(&mut game, PileRef::Waste, Suit::Spades);
        actions_applied += 2;
    }
    assert_eq!(actions_applied, 76);

    assert!(game.is_won());
    assert_eq!(game.status(), GameStatus::Won);
    assert_eq!(game.remaining(), 0);
    assert_eq!(game.stock_len(), 0);
    assert_eq!(game.waste_len(), 0);
    for column in 0..7u8 {
        assert!(game.tableau(column).unwrap().is_empty());
    }
    for (suit, foundation) in Suit::ALL.into_iter().zip(game.foundations()) {
        assert_eq!(foundation.len(), 13);
        assert_eq!(foundation.last(), Some(&c(Rank::King, suit)));
        assert_eq!(game.foundation_top(suit), Some(c(Rank::King, suit)));
    }

    assert!(game.legal_actions().is_empty());
    assert_eq!(game.apply(Action::Draw), Err(Reject::GameOver));
    assert_eq!(game.apply(Action::Recycle), Err(Reject::GameOver));
    assert_eq!(
        game.apply(Action::Move {
            from: PileRef::Foundation(Suit::Spades),
            to: PileRef::Tableau(0),
            count: 1,
        }),
        Err(Reject::GameOver)
    );

    // Replaying the same deck and transcript produces the same winning hash.
    let mut replay = Game::from_permutation(config, &cards).unwrap();
    for count in 1..=4u8 {
        let column = count - 1;
        for _ in 0..count {
            move_to_foundation(&mut replay, PileRef::Tableau(column), Suit::Clubs);
        }
    }
    for _ in 0..3 {
        replay.apply(Action::Draw).unwrap();
        move_to_foundation(&mut replay, PileRef::Waste, Suit::Clubs);
    }
    for count in 5..=6u8 {
        let column = count - 1;
        for _ in 0..count {
            move_to_foundation(&mut replay, PileRef::Tableau(column), Suit::Diamonds);
        }
    }
    for _ in 0..2 {
        replay.apply(Action::Draw).unwrap();
        move_to_foundation(&mut replay, PileRef::Waste, Suit::Diamonds);
    }
    for _ in 0..7 {
        move_to_foundation(&mut replay, PileRef::Tableau(6), Suit::Hearts);
    }
    for _ in 0..6 {
        replay.apply(Action::Draw).unwrap();
        move_to_foundation(&mut replay, PileRef::Waste, Suit::Hearts);
    }
    for _ in 0..13 {
        replay.apply(Action::Draw).unwrap();
        move_to_foundation(&mut replay, PileRef::Waste, Suit::Spades);
    }
    assert!(replay.is_won());
    assert_eq!(game.state_hash(), replay.state_hash());
}
