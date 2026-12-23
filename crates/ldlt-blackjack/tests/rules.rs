use ldlt_blackjack::{
    card_value, hand_value, Action, ConfigError, DealerRule, Event, Game, GameConfig, HandValue,
    LegalActions, Outcome, Status,
};
use ldlt_cards::{Card, Rank, Suit};
use ldlt_rng::SplitMix64;

fn card_indices(cards: &[Card]) -> Vec<u8> {
    cards.iter().map(|card| card.index()).collect()
}

fn hand_indices(game: &Game) -> (Vec<u8>, Vec<u8>) {
    (
        card_indices(game.player_hand().cards()),
        card_indices(game.dealer_hand().cards()),
    )
}

#[test]
fn single_deck_seed_zero_golden_deal_and_hit() {
    let mut game = Game::new(GameConfig::new(0)).unwrap();
    assert_eq!(game.config(), GameConfig::new(0));
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.shoe_reshuffles(), 0);
    assert_eq!(game.state_hash(), 0xfc8b_3567_27fd_04d4);

    // Deal order is player, dealer upcard, player, dealer hole.
    assert_eq!(hand_indices(&game), (vec![35, 29], vec![12, 18]));
    assert_eq!(game.dealer_upcard().index(), 12);
    assert_eq!(game.dealer_hole_card().index(), 18);
    assert_eq!(game.player_hand().value(), HandValue::new(15, false));
    assert_eq!(game.dealer_hand().value(), HandValue::new(18, true));
    assert_eq!(game.shoe_remaining(), 48);
    assert_eq!(game.status(), Status::PlayerTurn);
    assert!(game.outcome().is_none());
    assert_eq!(
        game.legal_actions().as_slice(),
        &[Action::Hit, Action::Stand, Action::DoubleDown]
    );

    // The next card in the seed-0 shuffle is index 43 (six of spades):
    // 15 + 6 = 21, which auto-stands and beats the dealer's soft 18.
    let event = game.apply(Action::Hit).unwrap();
    assert_eq!(
        event,
        Event::Hit {
            card: Card::from_index(43).unwrap(),
            hand_value: HandValue::new(21, false),
            outcome: Some(Outcome::PlayerWin),
        }
    );
    assert_eq!(game.player_hand().value(), HandValue::new(21, false));
    assert!(!game.player_hand().is_blackjack());
    assert_eq!(game.dealer_hand().len(), 2);
    assert_eq!(game.status(), Status::Settled);
    assert_eq!(game.outcome(), Some(Outcome::PlayerWin));
    assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
    assert_eq!(game.state_hash(), 0xee91_9c83_13a2_9d85);
}

#[test]
fn multi_deck_seed_42_golden_deal() {
    let game = Game::new(GameConfig::new(42).with_decks(2).with_cut_card(26)).unwrap();
    assert_eq!(hand_indices(&game), (vec![9, 6], vec![19, 5]));
    assert_eq!(game.player_hand().value(), HandValue::new(18, false));
    assert_eq!(game.dealer_hand().value(), HandValue::new(15, false));
    assert_eq!(game.shoe().decks(), 2);
    assert_eq!(game.shoe().total_cards(), 104);
    assert_eq!(game.shoe().len(), 100);
    assert_eq!(game.shoe_remaining(), 100);
    assert_eq!(game.state_hash(), 0x6732_e827_54e8_75dc);
}

#[test]
fn hand_value_public_edge_cases() {
    use Rank::*;
    use Suit::*;
    let c = |rank, suit| Card::new(rank, suit);

    assert_eq!(hand_value(&[]), HandValue::new(0, false));
    assert_eq!(
        hand_value(&[c(Ace, Clubs), c(Ace, Hearts)]),
        HandValue::new(12, true)
    );
    assert_eq!(
        hand_value(&[c(Ace, Clubs), c(Ace, Hearts), c(Nine, Spades)]),
        HandValue::new(21, true)
    );
    assert_eq!(
        hand_value(&[
            c(Ace, Clubs),
            c(Ace, Hearts),
            c(Nine, Spades),
            c(Five, Diamonds)
        ]),
        HandValue::new(16, false)
    );
    assert_eq!(
        hand_value(&[
            c(Ace, Clubs),
            c(Ace, Hearts),
            c(Ace, Spades),
            c(Eight, Diamonds)
        ]),
        HandValue::new(21, true)
    );
    assert_eq!(
        hand_value(&[c(King, Clubs), c(Queen, Hearts), c(Ten, Spades)]),
        HandValue::new(30, false)
    );
}

#[test]
fn config_validation_rejects_invalid_values() {
    assert_eq!(
        Game::new(GameConfig::new(0).with_decks(0)).err(),
        Some(ConfigError::DecksOutOfRange(0))
    );
    assert_eq!(
        Game::new(GameConfig::new(0).with_decks(9)).err(),
        Some(ConfigError::DecksOutOfRange(9))
    );
    assert_eq!(
        Game::new(GameConfig::new(0).with_decks(1).with_cut_card(53)).err(),
        Some(ConfigError::CutCardExceedsShoe {
            cut_card: 53,
            shoe_cards: 52
        })
    );
    assert_eq!(
        Game::new(GameConfig::new(0).with_decks(8).with_cut_card(417)).err(),
        Some(ConfigError::CutCardExceedsShoe {
            cut_card: 417,
            shoe_cards: 416
        })
    );
    assert!(GameConfig::new(0)
        .with_decks(8)
        .with_cut_card(416)
        .validate()
        .is_ok());
    assert!(Game::new(GameConfig::new(0).with_decks(8)).is_ok());
}

#[test]
fn natural_blackjacks_settle_immediately_public() {
    let mut saw_player = false;
    let mut saw_dealer = false;
    let mut saw_both = false;

    for seed in 0..100_000u64 {
        let game = Game::new(GameConfig::new(seed)).unwrap();
        if game.status() != Status::Settled {
            continue;
        }
        match game.outcome().unwrap() {
            Outcome::PlayerBlackjack => {
                assert!(game.player_hand().is_blackjack());
                assert!(!game.dealer_hand().is_blackjack());
                assert!(game.player_hand().value().is_21());
                assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
                assert_eq!(game.masked_view().outcome(), Some(Outcome::PlayerBlackjack));
                saw_player = true;
            }
            Outcome::DealerBlackjack => {
                assert!(game.dealer_hand().is_blackjack());
                assert!(!game.player_hand().is_blackjack());
                assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
                saw_dealer = true;
            }
            Outcome::Push
                if game.player_hand().is_blackjack() && game.dealer_hand().is_blackjack() =>
            {
                saw_both = true;
            }
            _ => {}
        }
        if saw_player && saw_dealer && saw_both {
            return;
        }
    }
    panic!("did not find all natural-blackjack outcomes");
}

#[test]
fn stand_outcomes_win_loss_and_push_public() {
    let mut wins = 0u32;
    let mut losses = 0u32;
    let mut pushes = 0u32;

    for seed in 0..500u64 {
        let mut game = Game::new(GameConfig::new(seed)).unwrap();
        if game.status() != Status::PlayerTurn {
            continue;
        }
        let event = game.apply(Action::Stand).unwrap();
        let outcome = match event {
            Event::Stand { outcome } => outcome,
            other => panic!("unexpected event: {other:?}"),
        };
        assert_eq!(game.outcome(), Some(outcome));
        assert_eq!(game.status(), Status::Settled);
        assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
        match outcome {
            Outcome::PlayerWin => {
                assert!(!game.player_hand().is_bust());
                assert!(
                    game.dealer_hand().value().is_bust()
                        || game.player_hand().value().total > game.dealer_hand().value().total
                );
                wins += 1;
            }
            Outcome::DealerWin => {
                assert!(!game.player_hand().is_bust());
                assert!(!game.dealer_hand().is_bust());
                assert!(game.player_hand().value().total < game.dealer_hand().value().total);
                losses += 1;
            }
            Outcome::Push => {
                assert_eq!(
                    game.player_hand().value().total,
                    game.dealer_hand().value().total
                );
                pushes += 1;
            }
            other => panic!("unexpected outcome: {other:?}"),
        }
    }
    assert!(wins > 0, "expected at least one player win");
    assert!(losses > 0, "expected at least one dealer win");
    assert!(pushes > 0, "expected at least one push");
}

#[test]
fn player_bust_public_loses_without_dealer_draw() {
    for seed in 0..10_000u64 {
        let mut game = Game::new(GameConfig::new(seed)).unwrap();
        if game.status() != Status::PlayerTurn {
            continue;
        }
        let mut events = Vec::new();
        while game.status() == Status::PlayerTurn {
            let event = game.apply(Action::Hit).unwrap();
            events.push(event);
        }
        if game.player_hand().is_bust() {
            assert_eq!(game.outcome(), Some(Outcome::DealerWin));
            assert_eq!(game.dealer_hand().len(), 2);
            let last = events.last().unwrap();
            assert_eq!(last.outcome(), Some(Outcome::DealerWin));
            assert!(last.outcome().unwrap().is_dealer_win());
            assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
            assert_eq!(game.masked_view().outcome(), Some(Outcome::DealerWin));
            return;
        }
    }
    panic!("did not find a busting hand");
}

#[test]
fn dealer_s17_and_h17_public() {
    let mut found = None;
    for seed in 0..100_000u64 {
        let game = Game::new(GameConfig::new(seed)).unwrap();
        if game.status() == Status::PlayerTurn
            && game.dealer_hand().value() == HandValue::new(17, true)
        {
            found = Some(seed);
            break;
        }
    }
    let seed = found.expect("a deterministic seed with dealer soft 17");

    let s17_config = GameConfig::new(seed).with_dealer_rule(DealerRule::StandsOnSoft17);
    let mut s17 = Game::new(s17_config).unwrap();
    assert_eq!(s17.dealer_hand().value(), HandValue::new(17, true));
    s17.apply(Action::Stand).unwrap();
    assert_eq!(s17.dealer_hand().len(), 2);
    assert_eq!(s17.dealer_hand().value(), HandValue::new(17, true));

    let h17_config = GameConfig::new(seed).with_dealer_rule(DealerRule::HitsSoft17);
    let mut h17 = Game::new(h17_config).unwrap();
    assert_eq!(h17.dealer_hand().value(), HandValue::new(17, true));
    h17.apply(Action::Stand).unwrap();
    assert!(h17.dealer_hand().len() >= 3, "H17 must draw on soft 17");
    let final_value = h17.dealer_hand().value();
    if !final_value.is_bust() {
        assert!(final_value.total >= 18 || (final_value.total == 17 && !final_value.is_soft()));
    }
    assert_eq!(h17.status(), Status::Settled);
    // Both games consumed exactly the same initial shoe, so the hole card and
    // upcard are identical; only the dealer rule differs.
    assert_eq!(h17.dealer_upcard(), s17.dealer_upcard());
    assert_eq!(h17.dealer_hole_card(), s17.dealer_hole_card());
}

#[test]
fn double_down_public_and_rejections() {
    let mut chosen = None;
    for seed in 0..1_000u64 {
        let game = Game::new(GameConfig::new(seed)).unwrap();
        if game.status() == Status::PlayerTurn {
            assert_eq!(
                game.legal_actions().as_slice(),
                &[Action::Hit, Action::Stand, Action::DoubleDown]
            );
            chosen = Some(seed);
            break;
        }
    }
    let seed = chosen.expect("a player-turn seed");

    let mut game = Game::new(GameConfig::new(seed)).unwrap();
    let player_before = game.player_hand().value();
    assert_eq!(game.player_hand().len(), 2);
    let event = game.apply(Action::DoubleDown).unwrap();
    match event {
        Event::Double {
            card,
            hand_value,
            outcome,
        } => {
            assert_eq!(game.player_hand().cards()[2], card);
            assert_eq!(game.player_hand().value(), hand_value);
            assert_eq!(game.outcome(), Some(outcome));
            if player_before.total >= 11 && card_value(card) == 10 {
                assert!(hand_value.is_bust() || hand_value.total == 21);
            }
        }
        other => panic!("unexpected event: {other:?}"),
    }
    assert!(game.player_hand().is_doubled());
    assert_eq!(game.player_hand().len(), 3);
    assert_eq!(game.status(), Status::Settled);
    assert_eq!(
        game.apply(Action::Hit),
        Err(ldlt_blackjack::Reject::HandOver)
    );

    // Same seed, double down disabled: the deal is identical, the action is
    // rejected, and state is unchanged.
    let mut disabled = Game::new(GameConfig::new(seed).with_double_down(false)).unwrap();
    assert_eq!(
        hand_indices(&disabled),
        hand_indices(&Game::new(GameConfig::new(seed)).unwrap())
    );
    assert!(!disabled.legal_actions().contains(Action::DoubleDown));
    let before = disabled.clone();
    let hash_before = disabled.state_hash();
    assert_eq!(
        disabled.apply(Action::DoubleDown),
        Err(ldlt_blackjack::Reject::DoubleDownNotAllowed)
    );
    assert_eq!(disabled, before);
    assert_eq!(disabled.state_hash(), hash_before);

    // Double after a non-settling hit is rejected.
    let mut after_hit = None;
    for seed in 0..5_000u64 {
        let mut candidate = Game::new(GameConfig::new(seed)).unwrap();
        if candidate.status() != Status::PlayerTurn {
            continue;
        }
        let event = candidate.apply(Action::Hit).unwrap();
        if event.outcome().is_none() && candidate.status() == Status::PlayerTurn {
            after_hit = Some(candidate);
            break;
        }
    }
    let mut after_hit = after_hit.expect("a seed where one hit does not settle");
    assert_eq!(after_hit.player_hand().len(), 3);
    assert!(!after_hit.legal_actions().contains(Action::DoubleDown));
    let before = after_hit.clone();
    assert_eq!(
        after_hit.apply(Action::DoubleDown),
        Err(ldlt_blackjack::Reject::CannotDouble)
    );
    assert_eq!(after_hit, before);
}

#[test]
fn masked_view_never_leaks_hole_card_or_private_state() {
    for seed in 0..128u64 {
        let mut game = Game::new(GameConfig::new(seed)).unwrap();
        loop {
            let hole = game.dealer_hole_card();
            let view = game.masked_view();
            assert_eq!(view, game.player_view());
            let debug = format!("{view:?}");
            assert!(
                !debug.contains(&format!("{hole:?}")),
                "seed {seed}: view debug leaked hole card {hole:?}"
            );
            assert!(!debug.contains("seed"));
            assert!(!debug.contains("rng"));
            assert!(!debug.contains("hole"));
            assert!(!debug.contains(&format!("{:x}", game.rng_state())));
            assert_eq!(view.status(), game.status());
            assert_eq!(view.player_hand(), game.player_hand());
            assert_eq!(view.player_value(), game.player_hand().value());
            assert_eq!(view.dealer_upcard(), game.dealer_upcard());
            assert_eq!(
                view.dealer_upcard_value(),
                hand_value(&[game.dealer_upcard()])
            );
            assert_eq!(view.dealer_card_count() as usize, game.dealer_hand().len());
            assert_eq!(
                view.dealer_hidden_count() as usize,
                game.dealer_hand().len() - 1
            );
            assert_eq!(view.shoe_remaining() as usize, game.shoe_remaining());
            assert_eq!(view.outcome(), game.outcome());
            assert_eq!(view.legal_actions(), game.legal_actions());

            if game.status() == Status::Settled {
                break;
            }
            let total = game.player_hand().value().total;
            let action = if total < 17 {
                Action::Hit
            } else {
                Action::Stand
            };
            game.apply(action).unwrap();
        }
    }
}

fn run_cut_card_trace(
    seed: u64,
    decks: u8,
    cut_card: u16,
    max_hands: u32,
) -> (Vec<(Action, Event, u64)>, bool, u32) {
    let config = GameConfig::new(seed)
        .with_decks(decks)
        .with_cut_card(cut_card);
    let mut game = Game::new(config).unwrap();
    let mut trace = Vec::new();
    let mut saw_reshuffle = false;

    while game.hand_number() <= max_hands {
        while game.status() == Status::PlayerTurn {
            let total = game.player_hand().value().total;
            let action = if total < 17 {
                Action::Hit
            } else {
                Action::Stand
            };
            let event = game.apply(action).unwrap();
            trace.push((action, event, game.state_hash()));
        }
        if game.hand_number() >= max_hands {
            break;
        }
        let event = game.apply(Action::NextHand).unwrap();
        if let Event::NextHand {
            reshuffled,
            shoe_remaining,
            ..
        } = event
        {
            if reshuffled {
                saw_reshuffle = true;
                // A rebuilt shoe starts full and then four cards are dealt.
                assert_eq!(shoe_remaining as usize, usize::from(decks) * 52 - 4);
            }
        }
        trace.push((Action::NextHand, event, game.state_hash()));
        assert!(game.shoe_remaining() <= usize::from(decks) * 52);
    }
    (trace, saw_reshuffle, game.shoe_reshuffles())
}

#[test]
fn multi_deck_cut_card_reshuffle_is_deterministic() {
    // Two decks hold 104 cards; with a cut card of 12 a reshuffle happens
    // well before 40 hands at this strategy's draw rate.
    let (trace_a, saw_reshuffle_a, reshuffles_a) = run_cut_card_trace(7, 2, 12, 40);
    let (trace_b, saw_reshuffle_b, reshuffles_b) = run_cut_card_trace(7, 2, 12, 40);

    assert!(saw_reshuffle_a, "expected a cut-card reshuffle");
    assert_eq!(saw_reshuffle_a, saw_reshuffle_b);
    assert_eq!(reshuffles_a, reshuffles_b);
    assert!(reshuffles_a >= 1);
    assert_eq!(trace_a, trace_b);

    // The trace contains a NextHand event with reshuffled=true and hand numbers
    // advance by one per deal.
    let mut expected_hand = 1u32;
    let mut saw_event = false;
    for (action, event, _) in &trace_a {
        if let Event::NextHand {
            hand_number,
            reshuffled,
            ..
        } = event
        {
            assert_eq!(*action, Action::NextHand);
            expected_hand += 1;
            assert_eq!(*hand_number, expected_hand);
            saw_event |= *reshuffled;
        }
    }
    assert!(saw_event);

    // A different cut card changes when the shoe is rebuilt.
    let (trace_c, saw_reshuffle_c, _) = run_cut_card_trace(7, 2, 40, 40);
    assert!(saw_reshuffle_c);
    assert_ne!(trace_a, trace_c);

    // Shoe construction itself is deterministic and each rank/suit appears
    // once per deck.
    let shoe_a = probe_shoe(2, 42);
    let shoe_b = probe_shoe(2, 42);
    assert_eq!(shoe_a, shoe_b);
    assert_ne!(shoe_a, probe_shoe(2, 43));
    assert_eq!(shoe_a.counts(), {
        let mut counts = [0u8; 52];
        counts.fill(2);
        counts
    });
}

/// Public-API probe around `ldlt_blackjack::Shoe`.
fn probe_shoe(decks: u8, seed: u64) -> Vec<Card> {
    let mut rng = SplitMix64::new(seed);
    let shoe = ldlt_blackjack::Shoe::new(decks, &mut rng).unwrap();
    assert_eq!(shoe.decks(), decks);
    assert_eq!(shoe.total_cards(), usize::from(decks) * 52);
    shoe.cards().to_vec()
}

trait ShoeCounts {
    fn counts(&self) -> [u8; 52];
}

impl ShoeCounts for Vec<Card> {
    fn counts(&self) -> [u8; 52] {
        let mut counts = [0u8; 52];
        for card in self {
            counts[usize::from(card.index())] += 1;
        }
        counts
    }
}

#[test]
fn mid_hand_reshuffle_is_deterministic() {
    // With no cut card and a single deck, continued play eventually empties
    // the shoe during a hand; draws rebuild it on the spot.
    let (trace_a, _, reshuffles_a) = run_cut_card_trace(3, 1, 0, 60);
    let (trace_b, _, reshuffles_b) = run_cut_card_trace(3, 1, 0, 60);
    assert!(reshuffles_a >= 2);
    assert_eq!(reshuffles_a, reshuffles_b);
    assert_eq!(trace_a, trace_b);
}

#[test]
fn state_hash_and_snapshot_round_trip() {
    let mut a = Game::new(GameConfig::new(0)).unwrap();
    let snapshot = a.clone();
    assert_eq!(a, snapshot);
    assert_eq!(a.state_hash(), snapshot.state_hash());

    let before = a.state_hash();
    let event = a.apply(Action::Hit).unwrap();
    assert!(event.outcome().is_some());
    let after = a.state_hash();
    assert_ne!(before, after);

    let mut replay = snapshot.clone();
    assert_eq!(replay.apply(Action::Hit).unwrap(), event);
    assert_eq!(replay, a);
    assert_eq!(replay.state_hash(), after);
    assert_eq!(replay.masked_view(), a.masked_view());

    // Any config field participates in the full-state hash.
    let base = Game::new(GameConfig::new(1234)).unwrap().state_hash();
    assert_ne!(Game::new(GameConfig::new(1235)).unwrap().state_hash(), base);
    assert_ne!(
        Game::new(GameConfig::new(1234).with_dealer_rule(DealerRule::HitsSoft17))
            .unwrap()
            .state_hash(),
        base
    );
    assert_ne!(
        Game::new(GameConfig::new(1234).with_double_down(false))
            .unwrap()
            .state_hash(),
        base
    );
    assert_ne!(
        Game::new(GameConfig::new(1234).with_cut_card(20))
            .unwrap()
            .state_hash(),
        base
    );
    assert_ne!(
        Game::new(GameConfig::new(1234).with_decks(2).with_cut_card(26))
            .unwrap()
            .state_hash(),
        base
    );
}

#[test]
fn apply_rejections_and_next_hand_entry_points() {
    let mut game = Game::new(GameConfig::new(0)).unwrap();
    let before = game.clone();
    assert_eq!(
        game.apply(Action::NextHand),
        Err(ldlt_blackjack::Reject::HandInProgress)
    );
    assert_eq!(
        game.start_next_hand(),
        Err(ldlt_blackjack::Reject::HandInProgress)
    );
    assert_eq!(game.new_hand(), Err(ldlt_blackjack::Reject::HandInProgress));
    assert_eq!(game, before);

    game.apply(Action::Hit).unwrap(); // seed 0: 21, settles
    assert_eq!(game.status(), Status::Settled);
    let settled = game.clone();
    assert_eq!(
        game.apply(Action::Hit),
        Err(ldlt_blackjack::Reject::HandOver)
    );
    assert_eq!(
        game.apply(Action::Stand),
        Err(ldlt_blackjack::Reject::HandOver)
    );
    assert_eq!(
        game.apply(Action::DoubleDown),
        Err(ldlt_blackjack::Reject::HandOver)
    );
    assert_eq!(game, settled);

    let mut via_apply = game.clone();
    let mut via_method = game.clone();
    let mut via_alias = game.clone();
    let event_apply = via_apply.apply(Action::NextHand).unwrap();
    let event_method = via_method.start_next_hand().unwrap();
    let event_alias = via_alias.new_hand().unwrap();
    assert_eq!(event_apply, event_method);
    assert_eq!(event_apply, event_alias);
    assert_eq!(via_apply, via_method);
    assert_eq!(via_apply, via_alias);
    assert_eq!(via_apply.hand_number(), 2);
    match event_apply {
        Event::NextHand {
            hand_number,
            shoe_remaining,
            ..
        } => {
            assert_eq!(hand_number, 2);
            assert_eq!(shoe_remaining as usize, via_apply.shoe_remaining());
        }
        other => panic!("unexpected event: {other:?}"),
    }
}

#[test]
fn legal_actions_is_a_reusable_fixed_list() {
    let game = Game::new(GameConfig::new(0)).unwrap();
    let actions: LegalActions = game.legal_actions();
    assert_eq!(actions.len(), 3);
    assert!(!actions.is_empty());
    assert!(actions.contains(Action::Hit));
    assert!(actions.contains(Action::Stand));
    assert!(actions.contains(Action::DoubleDown));
    assert!(!actions.contains(Action::NextHand));
    assert_eq!(actions.iter().count(), 3);
    assert_eq!(
        actions.as_slice(),
        &[Action::Hit, Action::Stand, Action::DoubleDown]
    );
}
