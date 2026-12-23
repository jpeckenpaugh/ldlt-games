//! Integration tests for the Euchre rules engine.

use ldlt_cards::{Card, Deck, Rank, Suit};
use ldlt_euchre::{
    effective_suit, is_left_bower, is_right_bower, non_trump_strength, shuffled_permutation,
    trick_strength, trump_strength, Action, BidAction, Config, DealError, Event, Game, HandResult,
    IllegalMove, MaskedView, Phase, Seat, Team, TrickPlay,
};
use ldlt_rng::SplitMix64;

const MARCH_HANDS: [[&str; 5]; 4] = [
    ["9C", "TC", "QC", "KC", "AC"],
    ["JS", "JC", "AS", "KS", "QS"],
    ["9D", "TD", "JD", "QD", "KD"],
    ["9H", "TH", "JH", "QH", "KH"],
];
const MARCH_BURIED: [&str; 3] = ["AD", "AH", "TS"];
const MARCH_UP: &str = "9S";
const MARCH_DISCARD: &str = "9C";
const MARCH_SCRIPT: [&str; 20] = [
    "JS", "9D", "9H", "9S", "JC", "TD", "TH", "TC", "QS", "JD", "JH", "QC", "KS", "QD", "QH", "KC",
    "AS", "KD", "KH", "AC",
];

const NORMAL_HANDS: [[&str; 5]; 4] = [
    ["KD", "KH", "QC", "KS", "JD"],
    ["AD", "AH", "9C", "QS", "TH"],
    ["9D", "9H", "AC", "AS", "KC"],
    ["QD", "QH", "TC", "9S", "JS"],
];
const NORMAL_BURIED: [&str; 3] = ["JC", "TD", "JH"];
const NORMAL_UP: &str = "TS";
const NORMAL_SCRIPT: [&str; 20] = [
    "AD", "9D", "QD", "KD", "AH", "9H", "QH", "KH", "9C", "AC", "TC", "QC", "AS", "9S", "KS", "QS",
    "KC", "JS", "JD", "TH",
];

const EUCHRED_HANDS: [[&str; 5]; 4] = [
    ["JS", "JC", "AS", "KS", "QS"],
    ["9C", "TC", "QC", "9D", "TD"],
    ["TS", "JD", "QD", "KC", "AC"],
    ["9H", "TH", "JH", "QH", "KH"],
];
const EUCHRED_BURIED: [&str; 3] = ["KD", "AD", "AH"];
const EUCHRED_UP: &str = "9S";
const EUCHRED_DISCARD: &str = "QS";
const EUCHRED_SCRIPT: [&str; 20] = [
    "9C", "KC", "9H", "JC", "JS", "TC", "TS", "TH", "AS", "QC", "JD", "JH", "KS", "9D", "QD", "QH",
    "9S", "TD", "AC", "KH",
];

const BOWER_HANDS: [[&str; 5]; 4] = [
    ["JC", "AC", "TD", "QD", "JS"],
    ["KD", "9S", "TS", "QS", "KS"],
    ["9C", "JH", "TC", "QC", "KC"],
    ["9H", "TH", "QH", "KH", "AH"],
];
const BOWER_BURIED: [&str; 3] = ["JD", "AD", "AS"];
const BOWER_UP: &str = "9D";

fn card(name: &str) -> Card {
    let bytes = name.as_bytes();
    assert_eq!(bytes.len(), 2, "bad card name {name}");
    let rank = match bytes[0] {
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

fn perm(hands: [[&str; 5]; 4], upcard: &str, buried: [&str; 3]) -> [Card; 24] {
    let mut permutation = [Card::new(Rank::Nine, Suit::Clubs); 24];
    for (seat, hand) in hands.iter().enumerate() {
        for (round, &name) in hand.iter().enumerate() {
            permutation[round * 4 + seat] = card(name);
        }
    }
    permutation[20] = card(upcard);
    for (index, &name) in buried.iter().enumerate() {
        permutation[21 + index] = card(name);
    }
    permutation
}

fn table_config(winning_score: u16, stick_the_dealer: bool) -> Config {
    Config {
        winning_score,
        stick_the_dealer,
        seed: 0,
        dealer: Seat::Zero,
    }
}

fn game_from(config: Config, hands: [[&str; 5]; 4], upcard: &str, buried: [&str; 3]) -> Game {
    Game::new_with_permutation(config, perm(hands, upcard, buried))
        .unwrap_or_else(|error| panic!("invalid test permutation: {error:?}"))
}

fn setup_march(config: Config) -> Game {
    let mut game = game_from(config, MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    game.apply(Action::OrderUp).unwrap();
    game.apply(Action::Discard(card(MARCH_DISCARD))).unwrap();
    game
}

fn setup_normal(config: Config) -> Game {
    let mut game = game_from(config, NORMAL_HANDS, NORMAL_UP, NORMAL_BURIED);
    game.apply(Action::OrderUp).unwrap();
    game.apply(Action::Discard(card(NORMAL_UP))).unwrap();
    game
}

fn setup_euchred(config: Config) -> Game {
    let mut game = game_from(config, EUCHRED_HANDS, EUCHRED_UP, EUCHRED_BURIED);
    game.apply(Action::OrderUp).unwrap();
    game.apply(Action::Discard(card(EUCHRED_DISCARD))).unwrap();
    game
}

fn setup_bower() -> Game {
    let mut game = game_from(table_config(10, true), BOWER_HANDS, BOWER_UP, BOWER_BURIED);
    game.apply(Action::OrderUp).unwrap();
    game.apply(Action::Discard(card("JC"))).unwrap();
    game
}

fn play_script(game: &mut Game, script: &[&str]) -> Vec<Event> {
    let mut events = Vec::with_capacity(script.len());
    for &name in script {
        let played = card(name);
        let player = game.current_player();
        let event = game
            .apply(Action::PlayCard(played))
            .unwrap_or_else(|error| panic!("{name} failed for {player:?}: {error:?}"));
        events.push(event);
    }
    events
}

fn finish_march(config: Config) -> Game {
    let mut game = setup_march(config);
    play_script(&mut game, &MARCH_SCRIPT);
    game
}

fn finish_normal(config: Config) -> Game {
    let mut game = setup_normal(config);
    play_script(&mut game, &NORMAL_SCRIPT);
    game
}

fn finish_euchred(config: Config) -> Game {
    let mut game = setup_euchred(config);
    play_script(&mut game, &EUCHRED_SCRIPT);
    game
}

fn action_cards(view: &MaskedView) -> Vec<Card> {
    let mut cards = Vec::new();
    if let Some(upcard) = view.upcard {
        cards.push(upcard);
    }
    cards.extend(view.viewer_hand.iter().copied());
    for play in view.current_trick.iter() {
        cards.push(play.card);
    }
    for record in view.trick_history.iter() {
        for play in record.plays {
            cards.push(play.card);
        }
    }
    for action in view.legal_moves.iter() {
        match *action {
            Action::Discard(card_value) | Action::PlayCard(card_value) => {
                cards.push(card_value);
            }
            _ => {}
        }
    }
    cards
}

fn check_masked_view(game: &Game, viewer: Seat) {
    let view = game.masked_view(viewer);
    assert_eq!(view.viewer, viewer);
    assert_eq!(view.viewer_team, viewer.team());
    assert_eq!(view.partner, viewer.partner());
    assert_eq!(view.phase, game.phase());
    assert_eq!(view.dealer, game.dealer());
    assert_eq!(view.leader, game.leader());
    assert_eq!(view.current_player, game.current_player());
    assert_eq!(view.calling_round, game.calling_round());
    assert_eq!(view.hand_number, game.hand_number());
    assert_eq!(view.winning_score, game.config().winning_score);
    assert_eq!(view.stick_the_dealer, game.config().stick_the_dealer);
    assert_eq!(view.scores, game.scores());
    assert_eq!(view.tricks_won, game.tricks_won());
    assert_eq!(view.upcard, game.upcard());
    assert_eq!(view.trump, game.trump());
    assert_eq!(view.maker, game.maker());
    assert_eq!(view.ordered_up_by, game.ordered_up_by());
    assert_eq!(view.hand_result, game.hand_result());
    assert_eq!(view.winning_team, game.winning_team());
    assert_eq!(view.is_match_over, game.is_match_over());
    assert_eq!(view.viewer_hand, *game.hand(viewer));
    assert_eq!(view.buried_count, game.buried().len() as u8);
    assert_eq!(view.legal_moves, game.legal_moves_for(viewer));
    assert_eq!(view.bidding_history, *game.bidding_history());
    assert_eq!(view.current_trick, *game.current_trick());
    assert_eq!(view.trick_history, *game.trick_history());
    for seat in Seat::ALL {
        assert_eq!(view.hand_count(seat), game.hand(seat).len() as u8);
        assert_eq!(view.hand_is_visible(seat), seat == viewer);
    }

    let public_cards = action_cards(&view);
    let mut hidden_cards = Vec::new();
    for seat in Seat::ALL {
        if seat != viewer {
            hidden_cards.extend_from_slice(game.hand(seat).as_slice());
        }
    }
    hidden_cards.extend_from_slice(game.buried());
    let debug_text = format!("{view:?}");
    assert!(!debug_text.contains("seed"));
    for hidden in hidden_cards {
        // The upcard is public knowledge even if it was later discarded into
        // the buried pile or picked up into the dealer's hidden hand.
        if Some(hidden) == game.upcard() {
            continue;
        }
        assert!(
            !public_cards.contains(&hidden),
            "hidden card {hidden} exposed for viewer {viewer:?} in phase {:?}",
            game.phase()
        );
        let token = format!("{hidden:?}");
        assert!(
            !debug_text.contains(&token),
            "hidden card {hidden} exposed in Debug for viewer {viewer:?} in phase {:?}: {debug_text}",
            game.phase()
        );
    }
}

fn check_all_views(game: &Game) {
    for viewer in Seat::ALL {
        check_masked_view(game, viewer);
    }
}

#[test]
fn bower_effective_suit_and_strength_rules() {
    // Required known vectors.
    assert_eq!(
        effective_suit(card("JH"), Some(Suit::Diamonds)),
        Suit::Diamonds
    );
    assert_eq!(effective_suit(card("JS"), Some(Suit::Clubs)), Suit::Clubs);
    assert_eq!(effective_suit(card("JH"), None), Suit::Hearts);
    assert_eq!(effective_suit(card("JH"), Some(Suit::Clubs)), Suit::Hearts);
    assert_eq!(
        effective_suit(card("9C"), Some(Suit::Diamonds)),
        Suit::Clubs
    );

    assert!(is_right_bower(card("JS"), Suit::Spades));
    assert!(is_left_bower(card("JC"), Suit::Spades));
    assert!(!is_left_bower(card("JD"), Suit::Spades));
    assert!(is_right_bower(card("JC"), Suit::Clubs));
    assert!(is_left_bower(card("JS"), Suit::Clubs));
    assert!(!is_left_bower(card("JS"), Suit::Spades));
    assert!(!is_right_bower(card("JC"), Suit::Spades));

    assert_eq!(trump_strength(card("JD"), Suit::Diamonds), Some(7));
    assert_eq!(trump_strength(card("JH"), Suit::Diamonds), Some(6));
    assert_eq!(trump_strength(card("AD"), Suit::Diamonds), Some(5));
    assert_eq!(trump_strength(card("KD"), Suit::Diamonds), Some(4));
    assert_eq!(trump_strength(card("QD"), Suit::Diamonds), Some(3));
    assert_eq!(trump_strength(card("TD"), Suit::Diamonds), Some(2));
    assert_eq!(trump_strength(card("9D"), Suit::Diamonds), Some(1));
    assert_eq!(trump_strength(card("JS"), Suit::Diamonds), None);

    assert_eq!(non_trump_strength(card("AH")), Some(6));
    assert_eq!(non_trump_strength(card("KH")), Some(5));
    assert_eq!(non_trump_strength(card("QH")), Some(4));
    assert_eq!(non_trump_strength(card("JH")), Some(3));
    assert_eq!(non_trump_strength(card("TH")), Some(2));
    assert_eq!(non_trump_strength(card("9H")), Some(1));

    let led = Suit::Hearts;
    let trump = Suit::Spades;
    let right = trick_strength(card("JS"), led, trump);
    let left = trick_strength(card("JC"), led, trump);
    let ace_trump = trick_strength(card("AS"), led, trump);
    let ace_led = trick_strength(card("AH"), led, trump);
    let king_led = trick_strength(card("KH"), led, trump);
    let off_suit = trick_strength(card("AD"), led, trump);
    assert_eq!(right, (2, 7));
    assert_eq!(left, (2, 6));
    assert_eq!(ace_trump, (2, 5));
    assert_eq!(ace_led, (1, 6));
    assert_eq!(king_led, (1, 5));
    assert_eq!(off_suit, (0, 0));
    assert!(right > left);
    assert!(left > ace_trump);
    assert!(ace_trump > ace_led);
    assert!(ace_led > king_led);
    assert!(king_led > off_suit);
}

#[test]
fn explicit_permutation_golden_deal_and_sorting() {
    let deck = Deck::euchre();
    let cards = deck.cards();
    let mut permutation = [cards[0]; 24];
    permutation.copy_from_slice(cards);
    let config = Config {
        winning_score: 10,
        stick_the_dealer: true,
        seed: 0x1234,
        dealer: Seat::Zero,
    };
    let game = Game::new_with_permutation(config, permutation).unwrap();

    for seat in 0..4usize {
        let mut expected: Vec<Card> = (0..5).map(|round| cards[round * 4 + seat]).collect();
        expected.sort();
        assert_eq!(game.hands()[seat].as_slice(), expected.as_slice());
    }
    assert_eq!(game.upcard(), Some(cards[20]));
    assert_eq!(game.buried(), &cards[21..24]);
    assert_eq!(game.phase(), Phase::OrderUp);
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.calling_round(), 1);
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.scores(), [0, 0]);
    assert_eq!(game.tricks_won(), [0, 0]);
    assert_eq!(game.trump(), None);
    assert_eq!(game.maker(), None);
    assert_eq!(game.ordered_up_by(), None);
    assert_eq!(game.hand_result(), None);
    assert!(game.bidding_history().is_empty());
    assert!(game.current_trick().is_empty());
    assert!(game.trick_history().is_empty());
    // Golden state hash locking the documented canonical encoding.
    assert_eq!(game.state_hash(), 0xa283_439a_f994_2951);
}

#[test]
fn seeded_deal_is_deterministic_and_matches_documented_shuffle() {
    let config = Config::new(42);
    let game = Game::new(config);

    let mut deck = Deck::euchre();
    let mut rng = SplitMix64::new(42);
    deck.shuffle(&mut rng);
    let order = deck.cards();

    let seeded_perm = shuffled_permutation(42);
    assert_eq!(seeded_perm.as_slice(), order);
    assert_eq!(game.upcard(), Some(order[20]));
    assert_eq!(game.buried(), &order[21..24]);
    for seat in 0..4usize {
        let mut expected: Vec<Card> = (0..5).map(|round| order[round * 4 + seat]).collect();
        expected.sort();
        assert_eq!(game.hands()[seat].as_slice(), expected.as_slice());
    }

    // Golden vector derived from ldlt-cards' documented seed-42 shuffle:
    // order[20] = 23 (QD), order[21..24] = [50, 9, 34] (KS, JC, TH).
    assert_eq!(game.upcard().unwrap().to_string(), "QD");
    let buried: Vec<String> = game.buried().iter().map(ToString::to_string).collect();
    assert_eq!(buried, ["KS", "JC", "TH"]);

    let from_perm = Game::new_with_permutation(config, seeded_perm).unwrap();
    assert_eq!(game, from_perm);
    assert_eq!(game.state_hash(), from_perm.state_hash());
    assert_eq!(game.state_hash(), 0x210d_3ecf_7464_3c81);
    assert_eq!(Game::new(config), game);
    assert_ne!(Game::new(Config::new(43)).state_hash(), game.state_hash());
}

#[test]
fn legal_move_ordering_and_actor_validation() {
    let mut game = Game::new(Config::new(7));
    assert_eq!(game.phase(), Phase::OrderUp);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(
        game.legal_moves().as_slice(),
        &[Action::Pass, Action::OrderUp]
    );
    assert!(game.legal_moves_for(Seat::Zero).is_empty());
    assert!(game.legal_moves_for(Seat::Two).is_empty());
    assert!(game.legal_moves_for(Seat::Three).is_empty());

    let before = game.state_hash();
    assert_eq!(
        game.apply_as(Seat::Two, Action::Pass),
        Err(IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Two,
        })
    );
    assert_eq!(game.state_hash(), before);
    assert_eq!(
        game.apply(Action::CallTrump(Suit::Clubs)),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::OrderUp,
            action: Action::CallTrump(Suit::Clubs),
        })
    );
    assert_eq!(
        game.apply(Action::Discard(card("9C"))),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::OrderUp,
            action: Action::Discard(card("9C")),
        })
    );
    assert_eq!(
        game.apply(Action::PlayCard(card("9C"))),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::OrderUp,
            action: Action::PlayCard(card("9C")),
        })
    );
    assert_eq!(game.state_hash(), before);

    let event = game.apply_as(Seat::One, Action::Pass).unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.phase_before, Phase::OrderUp);
    assert_eq!(event.phase_after, Phase::OrderUp);
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.bidding_history().len(), 1);
    assert_eq!(game.bidding_history().get(0).unwrap().player, Seat::One);
    assert_eq!(
        game.bidding_history().get(0).unwrap().action,
        BidAction::Pass
    );
}

#[test]
fn pass_around_to_call_trump_and_stick_the_dealer() {
    let mut game = game_from(table_config(10, true), MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    assert_eq!(game.upcard(), Some(card("9S")));

    for expected_actor in [Seat::One, Seat::Two, Seat::Three, Seat::Zero] {
        assert_eq!(game.current_player(), Some(expected_actor));
        game.apply(Action::Pass).unwrap();
    }
    assert_eq!(game.phase(), Phase::CallTrump);
    assert_eq!(game.calling_round(), 2);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.bidding_history().len(), 4);
    assert!(game
        .bidding_history()
        .iter()
        .all(|record| record.round == 1 && record.action == BidAction::Pass));

    // Suit::ALL order is Clubs, Diamonds, Hearts, Spades; upcard is Spades.
    assert_eq!(
        game.legal_moves().as_slice(),
        &[
            Action::Pass,
            Action::CallTrump(Suit::Clubs),
            Action::CallTrump(Suit::Diamonds),
            Action::CallTrump(Suit::Hearts),
        ]
    );

    for expected_actor in [Seat::One, Seat::Two, Seat::Three] {
        assert_eq!(game.current_player(), Some(expected_actor));
        assert_eq!(
            game.apply(Action::OrderUp),
            Err(IllegalMove::ActionNotAllowed {
                phase: Phase::CallTrump,
                action: Action::OrderUp,
            })
        );
        game.apply(Action::Pass).unwrap();
    }
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(
        game.legal_moves().as_slice(),
        &[
            Action::CallTrump(Suit::Clubs),
            Action::CallTrump(Suit::Diamonds),
            Action::CallTrump(Suit::Hearts),
        ]
    );

    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::Pass),
        Err(IllegalMove::DealerMustCall { seat: Seat::Zero })
    );
    assert_eq!(
        game.apply(Action::CallTrump(Suit::Spades)),
        Err(IllegalMove::CannotCallUpcardSuit { suit: Suit::Spades })
    );
    assert_eq!(game.state_hash(), before);

    let event = game.apply(Action::CallTrump(Suit::Clubs)).unwrap();
    assert_eq!(event.actor, Seat::Zero);
    assert_eq!(event.phase_before, Phase::CallTrump);
    assert_eq!(event.phase_after, Phase::Playing);
    assert_eq!(event.trick_winner, None);
    assert_eq!(event.hand_result, None);
    assert_eq!(game.phase(), Phase::Playing);
    assert_eq!(game.trump(), Some(Suit::Clubs));
    assert_eq!(game.maker(), Some(Seat::Zero));
    assert_eq!(game.ordered_up_by(), None);
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.calling_round(), 2);
    assert_eq!(game.hand(Seat::Zero).len(), 5);
    assert!(!game.hand(Seat::Zero).contains(card("9S")));
    assert_eq!(game.upcard(), Some(card("9S")));
    assert_eq!(game.buried().len(), 3);
    assert_eq!(game.bidding_history().len(), 8);
    assert_eq!(
        game.bidding_history().get(7).unwrap().action,
        BidAction::CallTrump { trump: Suit::Clubs }
    );
}

#[test]
fn passed_out_when_stick_the_dealer_is_disabled() {
    let mut game = game_from(table_config(10, false), MARCH_HANDS, MARCH_UP, MARCH_BURIED);

    for _ in 0..4 {
        game.apply(Action::Pass).unwrap();
    }
    assert_eq!(game.phase(), Phase::CallTrump);
    assert!(game.legal_moves().contains(Action::Pass));

    for expected_actor in [Seat::One, Seat::Two, Seat::Three, Seat::Zero] {
        assert_eq!(game.current_player(), Some(expected_actor));
        if expected_actor == Seat::Zero {
            assert_eq!(game.legal_moves().len(), 4);
            assert_eq!(game.legal_moves().as_slice()[0], Action::Pass);
        }
        let event = game.apply(Action::Pass).unwrap();
        if expected_actor == Seat::Zero {
            assert_eq!(event.phase_before, Phase::CallTrump);
            assert_eq!(event.phase_after, Phase::HandComplete);
            assert_eq!(event.hand_result, Some(HandResult::PassedOut));
        }
    }

    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.hand_result(), Some(HandResult::PassedOut));
    assert!(game.hand_result().unwrap().is_passed_out());
    assert_eq!(game.hand_result().unwrap().scored(), None);
    assert_eq!(game.scores(), [0, 0]);
    assert_eq!(game.tricks_won(), [0, 0]);
    assert_eq!(game.winning_team(), None);
    assert!(!game.is_match_over());
    assert!(game.legal_moves().is_empty());
    assert_eq!(game.bidding_history().len(), 8);
    assert_eq!(game.apply(Action::Pass), Err(IllegalMove::HandComplete));

    game.start_next_hand(99).unwrap();
    assert_eq!(game.dealer(), Seat::One);
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.leader(), Some(Seat::Two));
    assert_eq!(game.phase(), Phase::OrderUp);
    assert_eq!(game.hand_result(), None);
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.scores(), [0, 0]);
}

#[test]
fn order_up_dealer_discard_and_buried_cards() {
    let mut game = game_from(table_config(10, true), MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    assert_eq!(game.upcard(), Some(card("9S")));
    assert_eq!(game.buried().len(), 3);

    let event = game.apply(Action::OrderUp).unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.action, Action::OrderUp);
    assert_eq!(event.phase_before, Phase::OrderUp);
    assert_eq!(event.phase_after, Phase::DealerDiscard);
    assert_eq!(event.trick_winner, None);
    assert_eq!(event.hand_result, None);
    assert!(!event.match_over);

    assert_eq!(game.phase(), Phase::DealerDiscard);
    assert_eq!(game.trump(), Some(Suit::Spades));
    assert_eq!(game.maker(), Some(Seat::One));
    assert_eq!(game.ordered_up_by(), Some(Seat::One));
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.hand(Seat::Zero).len(), 6);
    assert!(game.hand(Seat::Zero).contains(card("9S")));
    assert_eq!(game.upcard(), Some(card("9S")));
    assert_eq!(game.calling_round(), 1);
    assert_eq!(
        game.bidding_history().get(0).unwrap().action,
        BidAction::OrderUp {
            trump: Suit::Spades,
            dealer: Seat::Zero,
        }
    );

    let expected_discards: Vec<Action> = game
        .hand(Seat::Zero)
        .iter()
        .map(|&held| Action::Discard(held))
        .collect();
    assert_eq!(game.legal_moves().as_slice(), expected_discards.as_slice());
    assert_eq!(game.legal_moves().len(), 6);
    assert!(game.legal_moves_for(Seat::One).is_empty());

    let before = game.state_hash();
    assert_eq!(
        game.apply_as(Seat::One, Action::Discard(card("9C"))),
        Err(IllegalMove::NotYourTurn {
            expected: Seat::Zero,
            actual: Seat::One,
        })
    );
    assert_eq!(
        game.apply(Action::Discard(card("AD"))),
        Err(IllegalMove::CardNotInHand {
            seat: Seat::Zero,
            card: card("AD"),
        })
    );
    assert_eq!(
        game.apply(Action::Pass),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::DealerDiscard,
            action: Action::Pass,
        })
    );
    assert_eq!(
        game.apply(Action::PlayCard(card("9C"))),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::DealerDiscard,
            action: Action::PlayCard(card("9C")),
        })
    );
    assert_eq!(game.state_hash(), before);

    let event = game.apply(Action::Discard(card(MARCH_DISCARD))).unwrap();
    assert_eq!(event.actor, Seat::Zero);
    assert_eq!(event.phase_before, Phase::DealerDiscard);
    assert_eq!(event.phase_after, Phase::Playing);
    assert_eq!(game.phase(), Phase::Playing);
    assert_eq!(game.hand(Seat::Zero).len(), 5);
    assert!(!game.hand(Seat::Zero).contains(card(MARCH_DISCARD)));
    assert_eq!(game.buried().len(), 4);
    assert_eq!(game.buried()[3], card(MARCH_DISCARD));
    assert_eq!(game.buried()[..3], [card("AD"), card("AH"), card("TS")]);
    assert_eq!(game.upcard(), Some(card("9S")));
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert!(game.current_trick().is_empty());
    assert!(game.trick_history().is_empty());
}

#[test]
fn playing_rejects_wrong_actions_and_wrong_actor() {
    let mut game = setup_march(table_config(10, true));
    let before = game.state_hash();
    for action in [
        Action::Pass,
        Action::OrderUp,
        Action::CallTrump(Suit::Clubs),
        Action::Discard(card("JS")),
    ] {
        assert_eq!(
            game.apply(action),
            Err(IllegalMove::ActionNotAllowed {
                phase: Phase::Playing,
                action,
            })
        );
    }
    assert_eq!(game.state_hash(), before);
    assert_eq!(
        game.apply_as(Seat::Two, Action::PlayCard(card("JS"))),
        Err(IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Two,
        })
    );
    assert_eq!(game.state_hash(), before);
    assert_eq!(
        game.apply(Action::PlayCard(card("AD"))),
        Err(IllegalMove::CardNotInHand {
            seat: Seat::One,
            card: card("AD"),
        })
    );
    assert_eq!(game.state_hash(), before);
}

#[test]
fn follow_suit_and_left_bower_known_vector() {
    let mut game = setup_bower();
    assert_eq!(game.phase(), Phase::Playing);
    assert_eq!(game.trump(), Some(Suit::Diamonds));
    assert_eq!(game.current_player(), Some(Seat::One));

    // Leader may play any card, in sorted hand order.
    assert_eq!(
        game.legal_moves().as_slice(),
        &[
            Action::PlayCard(card("KD")),
            Action::PlayCard(card("9S")),
            Action::PlayCard(card("TS")),
            Action::PlayCard(card("QS")),
            Action::PlayCard(card("KS")),
        ]
    );
    game.apply(Action::PlayCard(card("KD"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.current_trick().len(), 1);

    // Known vector: trump D, lead KD, seat 2 holds 9C and JH. JH is the
    // left bower and counts as a diamond, so it is the only legal play.
    let seat_two_hand = *game.hand(Seat::Two);
    assert!(seat_two_hand.contains(card("9C")));
    assert!(seat_two_hand.contains(card("JH")));
    assert_eq!(
        game.legal_moves().as_slice(),
        &[Action::PlayCard(card("JH"))]
    );
    let before = game.state_hash();
    assert_eq!(
        game.apply(Action::PlayCard(card("9C"))),
        Err(IllegalMove::MustFollowSuit {
            card: card("9C"),
            led_suit: Suit::Diamonds,
        })
    );
    assert_eq!(game.state_hash(), before);
    assert_eq!(
        game.apply(Action::PlayCard(card("AC"))),
        Err(IllegalMove::CardNotInHand {
            seat: Seat::Two,
            card: card("AC"),
        })
    );
    assert_eq!(game.state_hash(), before);

    game.apply(Action::PlayCard(card("JH"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    // Seat 3 is void in diamonds/bowers and may play any of its hearts.
    assert_eq!(game.legal_moves().len(), 5);
    game.apply(Action::PlayCard(card("9H"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    // Dealer must follow the trump suit with one of its diamonds.
    assert_eq!(
        game.legal_moves().as_slice(),
        &[
            Action::PlayCard(card("9D")),
            Action::PlayCard(card("TD")),
            Action::PlayCard(card("QD")),
        ]
    );
    let event = game.apply(Action::PlayCard(card("9D"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::Two));
    assert_eq!(event.phase_after, Phase::Playing);
    assert_eq!(game.tricks_won(), [1, 0]);
    assert_eq!(game.leader(), Some(Seat::Two));
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert!(game.current_trick().is_empty());
    assert!(game.legal_moves().contains(Action::PlayCard(card("9C"))));

    let record = game.trick_history().get(0).unwrap();
    assert_eq!(record.leader, Seat::One);
    assert_eq!(record.winner, Seat::Two);
    assert_eq!(record.led_suit, Suit::Diamonds);
    assert_eq!(
        record.plays,
        [
            TrickPlay {
                player: Seat::One,
                card: card("KD"),
            },
            TrickPlay {
                player: Seat::Two,
                card: card("JH"),
            },
            TrickPlay {
                player: Seat::Three,
                card: card("9H"),
            },
            TrickPlay {
                player: Seat::Zero,
                card: card("9D"),
            },
        ]
    );
}

#[test]
fn full_hand_march_scores_two() {
    let mut game = setup_march(table_config(10, true));
    let events = play_script(&mut game, &MARCH_SCRIPT);
    assert_eq!(events.len(), 20);
    let last = events.last().unwrap();
    assert_eq!(last.trick_winner, Some(Seat::One));
    assert_eq!(last.phase_before, Phase::Playing);
    assert_eq!(last.phase_after, Phase::HandComplete);
    assert!(!last.match_over);
    assert_eq!(
        last.hand_result,
        Some(HandResult::Scored(ldlt_euchre::ScoredHand {
            winner_team: Team::One,
            maker_team: Team::One,
            maker_tricks: 5,
            defender_tricks: 0,
            points: 2,
            euchred: false,
            march: true,
            game_over: false,
        }))
    );

    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.trump(), Some(Suit::Spades));
    assert_eq!(game.maker(), Some(Seat::One));
    assert_eq!(game.tricks_won(), [0, 5]);
    assert_eq!(game.scores(), [0, 2]);
    assert_eq!(game.trick_history().len(), 5);
    assert!(game
        .trick_history()
        .iter()
        .all(|record| record.winner == Seat::One && record.led_suit == Suit::Spades));
    assert!(game.legal_moves().is_empty());
    assert!(!game.is_match_over());
    assert_eq!(game.winning_team(), None);
    assert_eq!(game.apply(Action::Pass), Err(IllegalMove::HandComplete));

    let scored = game.hand_result().unwrap().scored().unwrap();
    assert_eq!(scored.points, 2);
    assert!(scored.march);
    assert!(!scored.euchred);
    assert!(!scored.game_over);
}

#[test]
fn full_hand_normal_win_scores_one() {
    let mut game = setup_normal(table_config(10, true));
    let events = play_script(&mut game, &NORMAL_SCRIPT);
    let last = events.last().unwrap();
    assert_eq!(last.trick_winner, Some(Seat::Three));
    assert_eq!(last.phase_after, Phase::HandComplete);

    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.tricks_won(), [2, 3]);
    assert_eq!(game.scores(), [0, 1]);
    assert_eq!(
        game.hand_result().unwrap().scored().unwrap().winner_team,
        Team::One
    );
    assert_eq!(
        game.hand_result().unwrap().scored().unwrap().maker_team,
        Team::One
    );
    assert_eq!(
        game.hand_result().unwrap().scored().unwrap().maker_tricks,
        3
    );
    assert_eq!(
        game.hand_result()
            .unwrap()
            .scored()
            .unwrap()
            .defender_tricks,
        2
    );
    assert_eq!(game.hand_result().unwrap().scored().unwrap().points, 1);
    assert!(!game.hand_result().unwrap().scored().unwrap().euchred);
    assert!(!game.hand_result().unwrap().scored().unwrap().march);
    assert!(!game.hand_result().unwrap().scored().unwrap().game_over);

    let history = game.trick_history().as_slice();
    assert_eq!(history.len(), 5);
    assert_eq!(history[0].winner, Seat::One);
    assert_eq!(history[1].winner, Seat::One);
    assert_eq!(history[2].winner, Seat::Two);
    assert_eq!(history[3].winner, Seat::Two);
    assert_eq!(history[4].winner, Seat::Three);
    assert_eq!(game.leader(), Some(Seat::Three));
}

#[test]
fn full_hand_euchred_scores_two_for_defenders() {
    let mut game = setup_euchred(table_config(10, true));
    let events = play_script(&mut game, &EUCHRED_SCRIPT);
    let last = events.last().unwrap();
    assert_eq!(last.trick_winner, Some(Seat::Zero));
    assert_eq!(last.phase_after, Phase::HandComplete);

    assert_eq!(game.tricks_won(), [5, 0]);
    assert_eq!(game.scores(), [2, 0]);
    let scored = game.hand_result().unwrap().scored().unwrap();
    assert_eq!(scored.winner_team, Team::Zero);
    assert_eq!(scored.maker_team, Team::One);
    assert_eq!(scored.maker_tricks, 0);
    assert_eq!(scored.defender_tricks, 5);
    assert_eq!(scored.points, 2);
    assert!(scored.euchred);
    assert!(!scored.march);
    assert!(!scored.game_over);
    assert_eq!(game.winning_team(), None);
}

#[test]
fn match_ends_at_winning_score_and_blocks_more_play() {
    let mut march = finish_march(table_config(2, true));
    assert!(march.is_match_over());
    assert_eq!(march.winning_team(), Some(Team::One));
    assert_eq!(march.scores(), [0, 2]);
    assert!(march.hand_result().unwrap().scored().unwrap().game_over);
    let before = march.state_hash();
    assert_eq!(march.apply(Action::Pass), Err(IllegalMove::MatchOver));
    assert_eq!(
        march.apply_as(Seat::One, Action::Pass),
        Err(IllegalMove::MatchOver)
    );
    assert_eq!(march.start_next_hand(5), Err(IllegalMove::MatchOver));
    assert_eq!(
        march.start_next_hand_with_permutation(perm(NORMAL_HANDS, NORMAL_UP, NORMAL_BURIED)),
        Err(DealError::MatchOver)
    );
    assert_eq!(
        march.deal_with_permutation(perm(NORMAL_HANDS, NORMAL_UP, NORMAL_BURIED)),
        Err(DealError::MatchOver)
    );
    assert_eq!(march.state_hash(), before);
    assert!(march.legal_moves().is_empty());
    let view = march.masked_view(Seat::Zero);
    assert_eq!(view.winning_team, Some(Team::One));
    assert!(view.is_match_over);
    assert_eq!(view.scores, [0, 2]);

    let normal_one = finish_normal(table_config(1, true));
    assert!(normal_one.is_match_over());
    assert_eq!(normal_one.winning_team(), Some(Team::One));
    assert_eq!(normal_one.scores(), [0, 1]);
    assert!(
        normal_one
            .hand_result()
            .unwrap()
            .scored()
            .unwrap()
            .game_over
    );

    let euchred = finish_euchred(table_config(2, true));
    assert!(euchred.is_match_over());
    assert_eq!(euchred.winning_team(), Some(Team::Zero));
    assert_eq!(euchred.scores(), [2, 0]);
    assert!(euchred.hand_result().unwrap().scored().unwrap().game_over);
}

#[test]
fn dealer_rotation_scores_persistence_and_seeded_repeatability() {
    let config = Config::new(7);
    let mut game = Game::new(config);
    let mut twin = Game::new(config);
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.leader(), Some(Seat::One));

    let mut expected_dealer = Seat::Zero;
    for step in 0..4u64 {
        let seed = 50 + step;
        game.start_next_hand(seed).unwrap();
        twin.start_next_hand(seed).unwrap();
        expected_dealer = expected_dealer.next();
        assert_eq!(game.dealer(), expected_dealer);
        assert_eq!(game.hand_number(), 2 + step as u32);
        assert_eq!(game.phase(), Phase::OrderUp);
        assert_eq!(game.current_player(), Some(expected_dealer.next()));
        assert_eq!(game.leader(), Some(expected_dealer.next()));
        assert_eq!(game.calling_round(), 1);
        assert_eq!(game.hand_result(), None);
        assert_eq!(game.scores(), [0, 0]);
        assert_eq!(game.tricks_won(), [0, 0]);
        assert_eq!(game, twin);
        assert_eq!(game.state_hash(), twin.state_hash());
    }

    let custom = Game::new(Config {
        dealer: Seat::Two,
        ..Config::new(11)
    });
    assert_eq!(custom.dealer(), Seat::Two);
    assert_eq!(custom.leader(), Some(Seat::Three));
    assert_eq!(custom.current_player(), Some(Seat::Three));

    let mut persisted = finish_normal(table_config(3, true));
    assert_eq!(persisted.scores(), [0, 1]);
    assert_eq!(persisted.dealer(), Seat::Zero);
    persisted.start_next_hand(123).unwrap();
    assert_eq!(persisted.dealer(), Seat::One);
    assert_eq!(persisted.current_player(), Some(Seat::Two));
    assert_eq!(persisted.hand_number(), 2);
    assert_eq!(persisted.phase(), Phase::OrderUp);
    assert_eq!(persisted.scores(), [0, 1]);
    assert_eq!(persisted.tricks_won(), [0, 0]);
    assert_eq!(persisted.hand_result(), None);
}

#[test]
fn explicit_deal_validation_and_next_hand_with_permutation() {
    let mut duplicate = perm(MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    let duplicate_card = duplicate[1];
    duplicate[0] = duplicate_card;
    assert_eq!(
        Game::new_with_permutation(table_config(10, true), duplicate).unwrap_err(),
        DealError::DuplicateCard(duplicate_card)
    );

    let mut invalid = perm(MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    invalid[0] = Card::new(Rank::Two, Suit::Clubs);
    assert_eq!(
        Game::new_with_permutation(table_config(10, true), invalid).unwrap_err(),
        DealError::InvalidCard(invalid[0])
    );

    let mut game = game_from(table_config(10, true), MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    let before = game.state_hash();
    assert_eq!(
        game.deal_with_permutation(duplicate),
        Err(DealError::DuplicateCard(duplicate_card))
    );
    assert_eq!(game.state_hash(), before);

    game.start_next_hand_with_permutation(perm(NORMAL_HANDS, NORMAL_UP, NORMAL_BURIED))
        .unwrap();
    assert_eq!(game.dealer(), Seat::One);
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.leader(), Some(Seat::Two));
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.phase(), Phase::OrderUp);
    assert_eq!(game.upcard(), Some(card(NORMAL_UP)));
    assert_eq!(game.buried(), &[card("JC"), card("TD"), card("JH")]);
    assert_eq!(game.scores(), [0, 0]);

    game.deal_with_permutation(perm(EUCHRED_HANDS, EUCHRED_UP, EUCHRED_BURIED))
        .unwrap();
    assert_eq!(game.dealer(), Seat::One);
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.hand_number(), 3);
    assert_eq!(game.upcard(), Some(card(EUCHRED_UP)));
}

#[test]
fn masked_view_redacts_hidden_cards_in_every_phase() {
    let mut game = game_from(table_config(10, true), MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    check_all_views(&game);

    game.apply(Action::OrderUp).unwrap();
    assert_eq!(game.phase(), Phase::DealerDiscard);
    check_all_views(&game);

    game.apply(Action::Discard(card(MARCH_DISCARD))).unwrap();
    assert_eq!(game.phase(), Phase::Playing);
    check_all_views(&game);

    game.apply(Action::PlayCard(card("JS"))).unwrap();
    game.apply(Action::PlayCard(card("9D"))).unwrap();
    assert_eq!(game.current_trick().len(), 2);
    check_all_views(&game);

    for (index, &name) in MARCH_SCRIPT.iter().enumerate().skip(2) {
        game.apply(Action::PlayCard(card(name))).unwrap();
        if index == 3 {
            assert_eq!(game.trick_history().len(), 1);
            assert_eq!(game.current_player(), Some(Seat::One));
        }
        check_all_views(&game);
    }
    assert_eq!(game.phase(), Phase::HandComplete);
    check_all_views(&game);

    let view = game.masked_view(Seat::One);
    assert!(view.viewer_hand.is_empty());
    assert_eq!(view.buried_count, 4);
    assert_eq!(view.hand_counts, [0, 0, 0, 0]);
    assert_eq!(view.hand_result, game.hand_result());
}

#[test]
fn masked_view_exposes_viewer_hand_and_viewer_legal_moves() {
    let game = setup_bower();
    let view = game.masked_view(Seat::One);
    assert_eq!(view.viewer_hand.as_slice(), game.hand(Seat::One).as_slice());
    assert_eq!(view.legal_moves, game.legal_moves());
    assert_eq!(view.hand_counts, [5, 5, 5, 5]);
    assert_eq!(view.buried_count, 4);

    // Non-active viewers see public state but no legal moves.
    let idle = game.masked_view(Seat::Two);
    assert!(idle.legal_moves.is_empty());
    assert_eq!(idle.hand_counts, [5, 5, 5, 5]);

    // During DealerDiscard the dealer's own six cards are visible to the
    // dealer, while every other viewer sees only a count of six.
    let mut discard_game = game_from(table_config(10, true), MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    discard_game.apply(Action::OrderUp).unwrap();
    let dealer_view = discard_game.masked_view(Seat::Zero);
    assert_eq!(dealer_view.viewer_hand.len(), 6);
    assert_eq!(dealer_view.legal_moves.len(), 6);
    let other_view = discard_game.masked_view(Seat::One);
    assert_eq!(other_view.hand_count(Seat::Zero), 6);
    assert_eq!(other_view.viewer_hand.len(), 5);
    assert!(other_view.legal_moves.is_empty());
}

#[test]
fn state_hash_is_deterministic_and_covers_full_state() {
    let config = Config {
        winning_score: 10,
        stick_the_dealer: true,
        seed: 42,
        dealer: Seat::Zero,
    };
    let original = Game::new(config);
    let copy = Game::new(config);
    assert_eq!(original, copy);
    assert_eq!(original.state_hash(), copy.state_hash());
    assert_eq!(original.state_hash(), original.state_hash());

    let mut changed = original.clone();
    changed.apply(Action::Pass).unwrap();
    assert_ne!(changed.state_hash(), original.state_hash());
    let after_pass = changed.state_hash();
    assert!(changed.apply_as(Seat::Zero, Action::Pass).is_err());
    assert_eq!(changed.state_hash(), after_pass);

    // Same hands and upcard, different recorded seed => different hash.
    let permutation = perm(MARCH_HANDS, MARCH_UP, MARCH_BURIED);
    let seed_one = Game::new_with_permutation(
        Config {
            seed: 1,
            ..table_config(10, true)
        },
        permutation,
    )
    .unwrap();
    let seed_two = Game::new_with_permutation(
        Config {
            seed: 2,
            ..table_config(10, true)
        },
        permutation,
    )
    .unwrap();
    assert_eq!(seed_one.hands(), seed_two.hands());
    assert_eq!(seed_one.upcard(), seed_two.upcard());
    assert_eq!(seed_one.buried(), seed_two.buried());
    assert_ne!(seed_one.state_hash(), seed_two.state_hash());

    // Hidden buried order is part of the full state hash.
    let buried_a = Game::new_with_permutation(
        table_config(10, true),
        perm(MARCH_HANDS, MARCH_UP, ["AD", "AH", "TS"]),
    )
    .unwrap();
    let buried_b = Game::new_with_permutation(
        table_config(10, true),
        perm(MARCH_HANDS, MARCH_UP, ["AH", "AD", "TS"]),
    )
    .unwrap();
    assert_eq!(buried_a.hands(), buried_b.hands());
    assert_eq!(buried_a.upcard(), buried_b.upcard());
    assert_ne!(buried_a.buried(), buried_b.buried());
    assert_ne!(buried_a.state_hash(), buried_b.state_hash());

    // Starting another hand changes hand number, dealer, and seed state.
    let mut next = original.clone();
    let initial_hash = next.state_hash();
    next.start_next_hand(42).unwrap();
    assert_ne!(next.state_hash(), initial_hash);

    // Golden hash equality between seeded and explicit-permutation setup.
    let seeded = Game::new(Config::new(42));
    let explicit = Game::new_with_permutation(Config::new(42), shuffled_permutation(42)).unwrap();
    assert_eq!(seeded.state_hash(), explicit.state_hash());
}
