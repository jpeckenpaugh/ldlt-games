//! Integration tests for the Spades rules engine.

use ldlt_cards::{Card, CardSet, Deck, Rank, Suit};
use ldlt_spades::{
    shuffled_permutation, trick_winner, Action, Config, DealError, Game, IllegalMove, MatchResult,
    NilResult, Phase, Seat, Team, TrickPlay,
};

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

fn interleave(hands: &[[Card; 13]; 4]) -> [Card; 52] {
    let mut permutation = [Card::new(Rank::Two, Suit::Clubs); 52];
    for round in 0..13 {
        for seat in 0..4 {
            permutation[round * 4 + seat] = hands[seat][round];
        }
    }
    permutation
}

/// Builds a full deck where `holder` has all thirteen spades and the other
/// seats have one non-spade suit each.
fn spades_holder_permutation(holder: Seat) -> [Card; 52] {
    let mut hands = [[Card::new(Rank::Two, Suit::Clubs); 13]; 4];
    let assignments = [
        (holder, Suit::Spades),
        (holder.next(), Suit::Clubs),
        (holder.next().next(), Suit::Diamonds),
        (holder.next().next().next(), Suit::Hearts),
    ];
    for (seat, suit) in assignments {
        for (index, &rank) in Rank::ALL.iter().enumerate() {
            hands[seat.index() as usize][index] = Card::new(rank, suit);
        }
    }
    interleave(&hands)
}

/// Builds a permutation containing the specified cards in each seat and fills
/// all remaining slots with the remaining cards in ascending canonical order.
fn permutation_with(specified: [&[&str]; 4]) -> [Card; 52] {
    let mut hands: [Vec<Card>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut used = CardSet::empty();
    for (seat, names) in specified.iter().enumerate() {
        for &name in *names {
            let parsed = card(name);
            assert!(used.insert(parsed), "duplicate specified card {name}");
            hands[seat].push(parsed);
        }
        assert!(hands[seat].len() <= 13, "too many specified cards");
    }
    let remaining: Vec<Card> = (0..52)
        .filter_map(Card::from_index)
        .filter(|&held| !used.contains(held))
        .collect();
    let mut next = 0;
    for hand in &mut hands {
        while hand.len() < 13 {
            hand.push(remaining[next]);
            next += 1;
        }
    }
    assert_eq!(next, remaining.len());

    let mut full = [[Card::new(Rank::Two, Suit::Clubs); 13]; 4];
    for (seat, hand) in hands.iter().enumerate() {
        for (index, &held) in hand.iter().enumerate() {
            full[seat][index] = held;
        }
    }
    interleave(&full)
}

fn bidding_game(permutation: [Card; 52]) -> Game {
    Game::from_permutation(Config::new(0), permutation).expect("valid test permutation")
}

fn bid_in_order(game: &mut Game, bids_by_seat: [u8; 4]) {
    for _ in 0..4 {
        let seat = game.current_player().expect("active bidder");
        let bid = bids_by_seat[seat.index() as usize];
        let event = game
            .apply_as(seat, Action::Bid(bid))
            .unwrap_or_else(|error| panic!("bid {bid} by {seat:?} failed: {error:?}"));
        assert_eq!(event.actor, seat);
    }
}

fn play_until_complete(game: &mut Game) -> Vec<ldlt_spades::Event> {
    assert_eq!(game.phase(), Phase::Playing);
    let mut events = Vec::new();
    while game.phase() != Phase::HandComplete {
        let legal = game.legal_moves();
        assert!(!legal.is_empty(), "active player has no legal move");
        let action = legal.as_slice()[0];
        events.push(game.apply(action).expect("first legal move applies"));
    }
    events
}

fn play_seat_zero_spade_hand(winning_score: i32, bids: [u8; 4]) -> Game {
    let mut game = Game::from_permutation(
        Config::new(0).with_winning_score(winning_score),
        spades_holder_permutation(Seat::Zero),
    )
    .unwrap();
    bid_in_order(&mut game, bids);
    play_until_complete(&mut game);
    game
}

#[test]
fn deterministic_shuffled_permutation_and_deal() {
    let first = shuffled_permutation(42);
    let second = shuffled_permutation(42);
    assert_eq!(first, second);
    assert_ne!(first, shuffled_permutation(43));

    let mut seen = CardSet::empty();
    for &held in &first {
        assert!(seen.insert(held));
    }
    assert!(seen.is_full());

    let game_zero = Game::new(Config::new(42));
    let game_repeat = Game::new(Config::new(42));
    assert_eq!(game_zero, game_repeat);
    assert_eq!(game_zero.state_hash(), game_repeat.state_hash());

    for (index, &held) in first.iter().enumerate() {
        assert!(game_zero
            .hand(Seat::from_index((index % 4) as u8).unwrap())
            .contains(held));
    }
    for seat in Seat::ALL {
        assert_eq!(game_zero.hand(seat).len(), 13);
        assert!(game_zero
            .hand(seat)
            .as_slice()
            .windows(2)
            .all(|pair| pair[0] < pair[1]));
    }
}

#[test]
fn from_deck_matches_from_permutation_and_validates() {
    let canonical = core::array::from_fn(|index| Card::from_index(index as u8).unwrap());
    let from_perm = Game::from_permutation(Config::new(7), canonical).unwrap();
    let deck = Deck::standard();
    let from_deck = Game::from_deck(Config::new(7), &deck).unwrap();
    assert_eq!(from_perm, from_deck);
    assert_eq!(from_perm.state_hash(), from_deck.state_hash());
    assert_eq!(from_perm.seed(), 7);
    assert_eq!(from_perm.hand_number(), 1);

    let short_cards: Vec<Card> = canonical[..51].to_vec();
    let short_deck = Deck::from_cards(&short_cards).unwrap();
    assert_eq!(
        Game::from_deck(Config::new(7), &short_deck).unwrap_err(),
        DealError::WrongCardCount {
            expected: 52,
            actual: 51
        }
    );

    let mut duplicate = canonical;
    duplicate[1] = duplicate[0];
    let duplicate_card = duplicate[0];
    assert_eq!(
        Game::from_permutation(Config::new(7), duplicate).unwrap_err(),
        DealError::DuplicateCard(duplicate_card)
    );
}

#[test]
fn bidding_order_validation_contract_and_tie_break() {
    let mut game = Game::new(Config::new(42));
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.phase(), Phase::Bidding);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.current_bid(), None);
    assert_eq!(game.team_bids(), [0, 0]);

    let expected_moves: Vec<Action> = (0..=13).map(Action::Bid).collect();
    assert_eq!(game.legal_moves().as_slice(), expected_moves.as_slice());

    let snapshot = game.clone();
    assert_eq!(
        game.apply_as(Seat::Two, Action::Bid(3)),
        Err(IllegalMove::NotYourTurn {
            expected: Seat::One,
            actual: Seat::Two
        })
    );
    assert_eq!(game, snapshot);
    assert_eq!(
        game.apply(Action::Bid(14)),
        Err(IllegalMove::InvalidBid { bid: 14 })
    );
    assert_eq!(game, snapshot);
    let play = Action::PlayCard(game.hand(Seat::One).as_slice()[0]);
    assert_eq!(
        game.apply(play),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::Bidding,
            action: play
        })
    );
    assert_eq!(game, snapshot);
    assert_eq!(
        game.start_next_hand(123),
        Err(IllegalMove::HandNotComplete {
            phase: Phase::Bidding
        })
    );
    assert_eq!(game, snapshot);

    let event = game.apply_as(Seat::One, Action::Bid(3)).unwrap();
    assert_eq!(event.actor, Seat::One);
    assert_eq!(event.action, Action::Bid(3));
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.current_bid(), Some(3));
    assert_eq!(game.team_bids(), [0, 3]);
    assert_eq!(game.bid(Seat::One), Some(3));
    assert_eq!(game.bid(Seat::Two), None);

    game.apply(Action::Bid(4)).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    assert_eq!(game.team_bids(), [4, 3]);
    assert_eq!(game.current_bid(), Some(4));
    game.apply(Action::Bid(2)).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.team_bids(), [4, 5]);
    assert_eq!(game.current_bid(), Some(5));
    let final_event = game.apply(Action::Bid(1)).unwrap();
    assert_eq!(final_event.phase_before, Phase::Bidding);
    assert_eq!(final_event.phase_after, Phase::Playing);
    assert_eq!(game.phase(), Phase::Playing);
    assert_eq!(game.contract_team(), Some(Team::One));
    assert_eq!(game.contract_bid(), Some(5));
    assert_eq!(game.current_bid(), Some(5));
    assert_eq!(game.team_bids(), [5, 5]);
    assert_eq!(game.leader(), Some(Seat::One));
    assert_eq!(game.current_player(), Some(Seat::One));
    assert_eq!(
        game.bidding_history()
            .iter()
            .map(|record| (record.player, record.bid))
            .collect::<Vec<_>>(),
        vec![
            (Seat::One, 3),
            (Seat::Two, 4),
            (Seat::Three, 2),
            (Seat::Zero, 1)
        ]
    );

    // Tie where team 0 reached the tied total first because seat 3 bid zero.
    let mut team_zero_tie = bidding_game(spades_holder_permutation(Seat::Zero));
    bid_in_order(&mut team_zero_tie, [0, 4, 7, 3]);
    assert_eq!(team_zero_tie.team_bids(), [7, 7]);
    assert_eq!(team_zero_tie.contract_team(), Some(Team::Zero));
    assert_eq!(team_zero_tie.contract_bid(), Some(7));

    // All-zero auction: team of the seat left of the dealer (team 1).
    let mut all_zero = bidding_game(spades_holder_permutation(Seat::Zero));
    bid_in_order(&mut all_zero, [0, 0, 0, 0]);
    assert_eq!(all_zero.contract_team(), Some(Team::One));
    assert_eq!(all_zero.contract_bid(), Some(0));
}

#[test]
fn nil_bids_can_be_disabled() {
    let config = Config::new(0).with_nil_bids_enabled(false);
    let mut game = Game::from_permutation(config, spades_holder_permutation(Seat::Zero)).unwrap();
    let expected: Vec<Action> = (1..=13).map(Action::Bid).collect();
    assert_eq!(game.legal_moves().as_slice(), expected.as_slice());
    let snapshot = game.clone();
    assert_eq!(
        game.apply(Action::Bid(0)),
        Err(IllegalMove::NilBidsDisabled)
    );
    assert_eq!(game, snapshot);
    bid_in_order(&mut game, [1, 2, 1, 2]);
    assert_eq!(game.team_bids(), [2, 4]);
    assert_eq!(game.contract_team(), Some(Team::One));
    assert_eq!(game.contract_bid(), Some(4));
}

#[test]
fn follow_suit_spade_leading_and_trick_resolution() {
    let permutation = permutation_with([
        &["QC", "KC", "AC"],
        &["2S", "2C", "3C", "4C", "5C", "6C", "7C"],
        &["8C", "9C", "TC", "JC"],
        &[],
    ]);
    let mut game = bidding_game(permutation);
    bid_in_order(&mut game, [0, 0, 0, 0]);
    assert_eq!(game.phase(), Phase::Playing);
    assert_eq!(game.current_player(), Some(Seat::One));
    assert!(!game.spades_broken());

    let leader = Seat::One;
    assert!(game.hand(leader).contains(card("2S")));
    let expected_lead: Vec<Action> = game
        .hand(leader)
        .iter()
        .copied()
        .filter(|held| held.suit() != Suit::Spades)
        .map(Action::PlayCard)
        .collect();
    assert_eq!(game.legal_moves().as_slice(), expected_lead.as_slice());

    let snapshot = game.clone();
    assert_eq!(
        game.apply(Action::PlayCard(card("2S"))),
        Err(IllegalMove::MustNotLeadSpades { card: card("2S") })
    );
    assert_eq!(game, snapshot);

    game.apply(Action::PlayCard(card("2C"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Two));
    let expected_follow: Vec<Action> = game
        .hand(Seat::Two)
        .iter()
        .copied()
        .filter(|held| held.suit() == Suit::Clubs)
        .map(Action::PlayCard)
        .collect();
    assert_eq!(expected_follow.len(), 4);
    assert_eq!(game.legal_moves().as_slice(), expected_follow.as_slice());

    let snapshot = game.clone();
    assert_eq!(
        game.apply(Action::PlayCard(card("5H"))),
        Err(IllegalMove::MustFollowSuit {
            card: card("5H"),
            led_suit: Suit::Clubs
        })
    );
    assert_eq!(game, snapshot);

    game.apply(Action::PlayCard(card("8C"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Three));
    // Seat 3 is void in clubs and may play any card, including a spade.
    assert_eq!(game.legal_moves().len(), game.hand(Seat::Three).len());
    assert!(game.legal_moves().contains(Action::PlayCard(card("AS"))));
    game.apply(Action::PlayCard(card("AH"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));

    let expected_last: Vec<Action> = game
        .hand(Seat::Zero)
        .iter()
        .copied()
        .filter(|held| held.suit() == Suit::Clubs)
        .map(Action::PlayCard)
        .collect();
    assert_eq!(expected_last.len(), 3);
    assert_eq!(game.legal_moves().as_slice(), expected_last.as_slice());
    let event = game.apply(Action::PlayCard(card("AC"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::Zero));
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert!(!game.spades_broken());
    assert_eq!(game.tricks_by_seat(), [1, 0, 0, 0]);
    assert_eq!(game.tricks_won(), [1, 0]);
    let record = game.trick_history().get(0).unwrap();
    assert_eq!(record.leader, Seat::One);
    assert_eq!(record.winner, Seat::Zero);
    assert_eq!(record.led_suit, Suit::Clubs);
    assert_eq!(record.plays[3].card, card("AC"));
}

#[test]
fn spade_trump_wins_and_breaks_spades() {
    let permutation = permutation_with([
        &["QC", "KC", "AC"],
        &["2S", "2C", "3C", "4C", "5C", "6C", "7C"],
        &["8C", "9C", "TC", "JC"],
        &[],
    ]);
    let mut game = bidding_game(permutation);
    bid_in_order(&mut game, [0, 0, 0, 0]);
    game.apply(Action::PlayCard(card("2C"))).unwrap();
    game.apply(Action::PlayCard(card("8C"))).unwrap();
    game.apply(Action::PlayCard(card("3S"))).unwrap();
    assert!(game.spades_broken());
    let event = game.apply(Action::PlayCard(card("AC"))).unwrap();
    assert_eq!(event.trick_winner, Some(Seat::Three));
    assert_eq!(game.tricks_by_seat(), [0, 0, 0, 1]);
    assert_eq!(game.current_player(), Some(Seat::Three));
    let record = game.trick_history().get(0).unwrap();
    assert_eq!(record.winner, Seat::Three);
    assert_eq!(record.led_suit, Suit::Clubs);
    assert_eq!(record.plays[2].card, card("3S"));

    // Once broken, a spade may be led even with non-spades held.
    game.apply(Action::PlayCard(card("4S"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::Zero));
    game.apply(Action::PlayCard(card("2D"))).unwrap();
    assert_eq!(game.current_player(), Some(Seat::One));
    // Seat 1 holds 2S and is void in diamonds, but must follow the spade lead.
    assert_eq!(
        game.legal_moves().as_slice(),
        &[Action::PlayCard(card("2S"))]
    );
}

#[test]
fn only_spades_can_lead_spades_before_break() {
    let config = Config::new(0).with_dealer(Seat::Three);
    let mut game = Game::from_permutation(config, spades_holder_permutation(Seat::Zero)).unwrap();
    bid_in_order(&mut game, [0, 0, 0, 0]);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    let expected: Vec<Action> = game
        .hand(Seat::Zero)
        .iter()
        .copied()
        .map(Action::PlayCard)
        .collect();
    assert_eq!(expected.len(), 13);
    assert_eq!(game.legal_moves().as_slice(), expected.as_slice());
    game.apply(Action::PlayCard(card("2S"))).unwrap();
    assert!(game.spades_broken());
}

#[test]
fn trick_winner_ordering_rules() {
    let play = |player: Seat, name: &str| TrickPlay {
        player,
        card: card(name),
    };
    assert_eq!(trick_winner(&[]), None);
    assert_eq!(
        trick_winner(&[
            play(Seat::Zero, "2C"),
            play(Seat::One, "3C"),
            play(Seat::Two, "AC"),
            play(Seat::Three, "2D"),
        ]),
        Some(Seat::Two)
    );
    assert_eq!(
        trick_winner(&[
            play(Seat::Zero, "AH"),
            play(Seat::One, "2S"),
            play(Seat::Two, "KS"),
            play(Seat::Three, "AS"),
        ]),
        Some(Seat::Three)
    );
    assert_eq!(
        trick_winner(&[
            play(Seat::Zero, "AS"),
            play(Seat::One, "KS"),
            play(Seat::Two, "2H"),
            play(Seat::Three, "KC"),
        ]),
        Some(Seat::Zero)
    );
    assert_eq!(
        trick_winner(&[
            play(Seat::Zero, "9D"),
            play(Seat::One, "2H"),
            play(Seat::Two, "AD"),
            play(Seat::Three, "QH"),
        ]),
        Some(Seat::Two)
    );
}

#[test]
fn scoring_made_overtricks_bags_and_nil_success() {
    let game = play_seat_zero_spade_hand(500, [5, 0, 0, 0]);
    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.current_player(), None);
    assert!(game.legal_moves().is_empty());
    let result = game.hand_result().expect("scored hand");
    assert_eq!(result.bids, [5, 0, 0, 0]);
    assert_eq!(result.tricks, [13, 0, 0, 0]);
    assert_eq!(result.contract_team, Team::Zero);
    assert_eq!(result.contract_bid, 5);
    assert_eq!(
        result.nil_results,
        [
            None,
            Some(NilResult::Success),
            Some(NilResult::Success),
            Some(NilResult::Success)
        ]
    );

    let team_zero = result.teams[0];
    assert_eq!(team_zero.team, Team::Zero);
    assert_eq!(team_zero.bid, 5);
    assert_eq!(team_zero.tricks, 13);
    assert_eq!(team_zero.total_tricks, 13);
    assert!(team_zero.made);
    assert_eq!(team_zero.contract_points, 50);
    assert_eq!(team_zero.overtricks, 8);
    assert_eq!(team_zero.nil_points, 100);
    assert_eq!(team_zero.bag_penalty, 0);
    assert_eq!(team_zero.score_delta, 150);
    assert_eq!(team_zero.bags_before, 0);
    assert_eq!(team_zero.bags_after, 8);

    let team_one = result.teams[1];
    assert_eq!(team_one.bid, 0);
    assert_eq!(team_one.tricks, 0);
    assert_eq!(team_one.total_tricks, 0);
    assert!(team_one.made);
    assert_eq!(team_one.contract_points, 0);
    assert_eq!(team_one.overtricks, 0);
    assert_eq!(team_one.nil_points, 200);
    assert_eq!(team_one.score_delta, 200);
    assert_eq!(team_one.bags_after, 0);

    assert_eq!(result.scores, [150, 200]);
    assert_eq!(result.match_result, MatchResult::Ongoing);
    assert_eq!(game.scores(), [150, 200]);
    assert_eq!(game.bags(), [8, 0]);
    assert_eq!(game.score(Team::Zero), 150);
    assert_eq!(game.bag(Team::Zero), 8);
    assert_eq!(game.tricks_won(), [13, 0]);
    assert_eq!(game.hand_result(), Some(result));
}

#[test]
fn scoring_set_contract() {
    let game = play_seat_zero_spade_hand(1000, [13, 0, 13, 0]);
    let result = game.hand_result().unwrap();
    assert_eq!(result.contract_team, Team::Zero);
    assert_eq!(result.contract_bid, 26);
    assert_eq!(result.tricks, [13, 0, 0, 0]);
    let team_zero = result.teams[0];
    assert_eq!(team_zero.bid, 26);
    assert_eq!(team_zero.tricks, 13);
    assert!(!team_zero.made);
    assert_eq!(team_zero.contract_points, -260);
    assert_eq!(team_zero.overtricks, 0);
    assert_eq!(team_zero.nil_points, 0);
    assert_eq!(team_zero.score_delta, -260);
    assert_eq!(team_zero.bags_after, 0);
    assert_eq!(result.teams[1].nil_points, 200);
    assert_eq!(result.scores, [-260, 200]);
    assert_eq!(game.bags(), [0, 0]);
}

#[test]
fn scoring_nil_failure_and_partner_scored_normally() {
    let mut game = Game::from_permutation(
        Config::new(0).with_winning_score(500),
        spades_holder_permutation(Seat::One),
    )
    .unwrap();
    bid_in_order(&mut game, [0, 0, 0, 1]);
    play_until_complete(&mut game);
    let result = game.hand_result().unwrap();
    assert_eq!(result.bids, [0, 0, 0, 1]);
    assert_eq!(result.tricks, [0, 13, 0, 0]);
    assert_eq!(
        result.nil_results,
        [
            Some(NilResult::Success),
            Some(NilResult::Failed),
            Some(NilResult::Success),
            None
        ]
    );
    assert_eq!(result.contract_team, Team::One);
    assert_eq!(result.contract_bid, 1);

    let team_zero = result.teams[0];
    assert_eq!(team_zero.bid, 0);
    assert_eq!(team_zero.tricks, 0);
    assert_eq!(team_zero.total_tricks, 0);
    assert!(team_zero.made);
    assert_eq!(team_zero.contract_points, 0);
    assert_eq!(team_zero.nil_points, 200);
    assert_eq!(team_zero.score_delta, 200);
    assert_eq!(team_zero.bags_after, 0);

    let team_one = result.teams[1];
    assert_eq!(team_one.bid, 1);
    assert_eq!(team_one.tricks, 0);
    assert_eq!(team_one.total_tricks, 13);
    assert!(!team_one.made);
    assert_eq!(team_one.contract_points, -10);
    assert_eq!(team_one.overtricks, 0);
    assert_eq!(team_one.nil_points, -100);
    assert_eq!(team_one.score_delta, -110);
    assert_eq!(team_one.bags_after, 0);
    assert_eq!(result.scores, [200, -110]);
    assert_eq!(game.bags(), [0, 0]);
}

#[test]
fn bags_accumulate_across_hands_and_penalize_at_ten() {
    let mut game = Game::from_permutation(
        Config::new(0).with_winning_score(1000),
        spades_holder_permutation(Seat::Zero),
    )
    .unwrap();
    bid_in_order(&mut game, [5, 0, 0, 0]);
    play_until_complete(&mut game);
    assert_eq!(game.scores(), [150, 200]);
    assert_eq!(game.bags(), [8, 0]);
    assert_eq!(game.dealer(), Seat::Zero);
    let first_result = game.hand_result().unwrap();
    assert_eq!(first_result.teams[0].bags_after, 8);

    game.start_next_hand_with_permutation(spades_holder_permutation(Seat::Zero))
        .unwrap();
    assert_eq!(game.dealer(), Seat::One);
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.seed(), 0);
    assert_eq!(game.scores(), [150, 200]);
    assert_eq!(game.bags(), [8, 0]);
    assert_eq!(game.phase(), Phase::Bidding);
    assert_eq!(game.current_player(), Some(Seat::Two));
    assert_eq!(game.hand_result(), None);

    bid_in_order(&mut game, [10, 0, 0, 0]);
    play_until_complete(&mut game);
    let result = game.hand_result().unwrap();
    let team_zero = result.teams[0];
    assert_eq!(team_zero.bid, 10);
    assert_eq!(team_zero.tricks, 13);
    assert!(team_zero.made);
    assert_eq!(team_zero.contract_points, 100);
    assert_eq!(team_zero.overtricks, 3);
    assert_eq!(team_zero.nil_points, 100);
    assert_eq!(team_zero.bags_before, 8);
    assert_eq!(team_zero.bag_penalty, -100);
    assert_eq!(team_zero.bags_after, 1);
    assert_eq!(team_zero.score_delta, 100);
    assert_eq!(result.scores, [250, 400]);
    assert_eq!(game.bags(), [1, 0]);
    assert_eq!(game.scores(), [250, 400]);
}

#[test]
fn match_end_single_reach_higher_score_and_tie() {
    // Team 0 alone reaches the winning score.
    let mut single = play_seat_zero_spade_hand(205, [11, 0, 0, 0]);
    assert_eq!(single.scores(), [210, 200]);
    assert_eq!(single.match_result(), MatchResult::Win(Team::Zero));
    assert_eq!(single.winning_team(), Some(Team::Zero));
    assert!(single.is_match_over());
    assert_eq!(
        single.hand_result().unwrap().match_result,
        MatchResult::Win(Team::Zero)
    );
    assert_eq!(single.start_next_hand(99), Err(IllegalMove::MatchOver));
    assert_eq!(
        single.start_next_hand_with_permutation(spades_holder_permutation(Seat::Zero)),
        Err(DealError::MatchOver)
    );

    // Both teams reach the winning score; the higher score wins.
    let both = play_seat_zero_spade_hand(200, [11, 0, 0, 0]);
    assert_eq!(both.scores(), [210, 200]);
    assert_eq!(both.match_result(), MatchResult::Win(Team::Zero));
    assert_eq!(both.winning_team(), Some(Team::Zero));
    assert!(both.is_match_over());
    assert_eq!(
        both.hand_result().unwrap().match_result,
        MatchResult::Win(Team::Zero)
    );

    // Both teams reach the winning score with equal scores: draw.
    let mut tied = play_seat_zero_spade_hand(200, [10, 0, 0, 0]);
    assert_eq!(tied.scores(), [200, 200]);
    assert_eq!(tied.match_result(), MatchResult::Tie);
    assert_eq!(tied.winning_team(), None);
    assert!(tied.is_match_over());
    assert_eq!(tied.hand_result().unwrap().match_result, MatchResult::Tie);
    assert_eq!(tied.start_next_hand(1), Err(IllegalMove::MatchOver));

    // Only team 1 reaches the winning score.
    let other = play_seat_zero_spade_hand(180, [5, 0, 0, 0]);
    assert_eq!(other.scores(), [150, 200]);
    assert_eq!(other.match_result(), MatchResult::Win(Team::One));
    assert_eq!(other.winning_team(), Some(Team::One));
}

#[test]
fn dealer_rotation_and_start_next_hand_with_seed() {
    let config = Config::new(123).with_dealer(Seat::Two);
    let mut game = Game::new(config);
    assert_eq!(game.dealer(), Seat::Two);
    assert_eq!(game.current_player(), Some(Seat::Three));

    game.deal_with_permutation(spades_holder_permutation(Seat::Zero))
        .unwrap();
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.dealer(), Seat::Two);
    let snapshot = game.clone();
    assert_eq!(
        game.start_next_hand(999),
        Err(IllegalMove::HandNotComplete {
            phase: Phase::Bidding
        })
    );
    assert_eq!(game, snapshot);

    bid_in_order(&mut game, [0, 0, 0, 0]);
    play_until_complete(&mut game);
    assert_eq!(game.phase(), Phase::HandComplete);
    assert_eq!(game.dealer(), Seat::Two);

    game.start_next_hand(999).unwrap();
    assert_eq!(game.dealer(), Seat::Three);
    assert_eq!(game.hand_number(), 2);
    assert_eq!(game.seed(), 999);
    assert_eq!(game.phase(), Phase::Bidding);
    assert_eq!(game.current_player(), Some(Seat::Zero));
    assert_eq!(game.leader(), Some(Seat::Zero));
    assert_eq!(game.hand_result(), None);
    assert_eq!(game.bids(), &[None; 4]);

    let expected = Game::new(Config::new(999).with_dealer(Seat::Three));
    for seat in Seat::ALL {
        assert_eq!(game.hand(seat), expected.hand(seat));
    }
    assert_eq!(game.scores(), [0, 200]);
    assert_eq!(game.bags(), [0, 0]);

    // start_next_hand_with_permutation also rotates the dealer clockwise.
    let mut permutation_game = Game::new(Config::new(5).with_dealer(Seat::Zero));
    permutation_game
        .deal_with_permutation(spades_holder_permutation(Seat::Zero))
        .unwrap();
    bid_in_order(&mut permutation_game, [0, 0, 0, 0]);
    play_until_complete(&mut permutation_game);
    permutation_game
        .start_next_hand_with_permutation(spades_holder_permutation(Seat::Zero))
        .unwrap();
    assert_eq!(permutation_game.dealer(), Seat::One);
    assert_eq!(permutation_game.seed(), 5);
    assert_eq!(permutation_game.current_player(), Some(Seat::Two));
    assert_eq!(permutation_game.hand_number(), 2);
}

#[test]
fn masked_view_redaction_across_phases() {
    let mut game = Game::from_permutation(
        Config::new(0).with_winning_score(500),
        permutation_with([
            &["QC", "KC", "AC"],
            &["2S", "2C", "3C", "4C", "5C", "6C", "7C"],
            &["8C", "9C", "TC", "JC"],
            &[],
        ]),
    )
    .unwrap();

    for viewer in Seat::ALL {
        let view = game.masked_view(viewer);
        assert_eq!(view.viewer, viewer);
        assert_eq!(view.viewer_team, viewer.team());
        assert_eq!(view.partner, viewer.partner());
        assert_eq!(view.phase, Phase::Bidding);
        assert_eq!(view.hand_counts, [13, 13, 13, 13]);
        assert_eq!(view.viewer_hand, *game.hand(viewer));
        assert_eq!(view.hand_count(viewer), 13);
        for seat in Seat::ALL {
            assert_eq!(view.hand_is_visible(seat), seat == viewer);
        }
        assert_eq!(view.legal_moves, game.legal_moves_for(viewer));
        if viewer == Seat::One {
            assert_eq!(view.legal_moves.len(), 14);
        } else {
            assert!(view.legal_moves.is_empty());
        }
        assert_eq!(view.bids, [None; 4]);
        assert_eq!(view.scores, [0, 0]);
        assert_eq!(view.bags, [0, 0]);
        assert!(!format!("{view:?}").contains("seed"));
    }

    let snapshot = game.clone();
    assert_eq!(
        game.start_next_hand_with_permutation(spades_holder_permutation(Seat::Zero)),
        Err(DealError::HandNotComplete {
            phase: Phase::Bidding
        })
    );
    assert_eq!(game, snapshot);

    bid_in_order(&mut game, [3, 4, 2, 1]);
    // Seats 1 and 3 are team 1; seat 1 has 4, seat 3 has 1; seat 0 has 3 and
    // seat 2 has 2. Both teams total 5, with team 1 reaching 5 first.
    assert_eq!(game.phase(), Phase::Playing);
    let bids = *game.bids();
    assert_eq!(bids, [Some(3), Some(4), Some(2), Some(1)]);
    for viewer in Seat::ALL {
        let view = game.masked_view(viewer);
        assert_eq!(view.phase, Phase::Playing);
        assert_eq!(view.viewer_hand, *game.hand(viewer));
        assert_eq!(view.bids, bids);
        assert_eq!(view.team_bids, game.team_bids());
        assert_eq!(view.contract_team, game.contract_team());
        assert_eq!(view.contract_bid, game.contract_bid());
        assert_eq!(view.legal_moves, game.legal_moves_for(viewer));
        if viewer == Seat::One {
            assert_eq!(view.legal_moves.len(), 12);
        } else {
            assert!(view.legal_moves.is_empty());
        }
    }

    // Play one lead and check the public trick state and hand counts.
    game.apply(Action::PlayCard(card("2C"))).unwrap();
    for viewer in Seat::ALL {
        let view = game.masked_view(viewer);
        assert_eq!(view.current_trick, *game.current_trick());
        assert_eq!(view.current_trick.len(), 1);
        assert_eq!(view.led_suit(), Some(Suit::Clubs));
        assert_eq!(view.hand_counts[1], 12);
        assert_eq!(view.hand_counts[0], 13);
        assert_eq!(view.viewer_hand, *game.hand(viewer));
        assert_eq!(view.legal_moves, game.legal_moves_for(viewer));
        if viewer == Seat::Two {
            assert_eq!(view.legal_moves.len(), 4);
        } else {
            assert!(view.legal_moves.is_empty());
        }
    }

    play_until_complete(&mut game);
    for viewer in Seat::ALL {
        let view = game.masked_view(viewer);
        assert_eq!(view.phase, Phase::HandComplete);
        assert_eq!(view.hand_result, game.hand_result());
        assert_eq!(view.trick_history, *game.trick_history());
        assert_eq!(view.trick_history.len(), 13);
        assert!(view.legal_moves.is_empty());
        assert_eq!(view.hand_counts, [0, 0, 0, 0]);
        assert!(view.viewer_hand.is_empty());
        assert_eq!(view.scores, game.scores());
        assert_eq!(view.bags, game.bags());
        assert!(!format!("{view:?}").contains("seed"));
    }
}

#[test]
fn state_hash_replay_and_change_detection() {
    let config = Config::new(7);
    let mut original = Game::new(config);
    let initial_hash = original.state_hash();
    let mut recorded: Vec<(Action, u64, ldlt_spades::Event)> = Vec::new();
    while original.phase() != Phase::HandComplete {
        let action = original.legal_moves().as_slice()[0];
        let event = original.apply(action).unwrap();
        let hash = original.state_hash();
        if let Some(&(_, previous_hash, _)) = recorded.last() {
            assert_ne!(hash, previous_hash);
        }
        recorded.push((action, hash, event));
    }
    let final_hash = original.state_hash();
    assert_eq!(recorded.len(), 56);

    let mut replay = Game::new(config);
    assert_eq!(replay.state_hash(), initial_hash);
    for (action, expected_hash, expected_event) in &recorded {
        let event = replay.apply(*action).unwrap();
        assert_eq!(event, *expected_event);
        assert_eq!(replay.state_hash(), *expected_hash);
    }
    assert_eq!(replay, original);
    assert_eq!(replay.state_hash(), final_hash);

    let mut other_seed = Game::new(Config::new(8));
    assert_ne!(other_seed.state_hash(), initial_hash);
    assert_ne!(other_seed, original);

    // A rejected action leaves the hash unchanged.
    let before_reject = other_seed.state_hash();
    assert!(other_seed.apply(Action::Bid(14)).is_err());
    assert_eq!(other_seed.state_hash(), before_reject);
}

#[test]
fn rejection_immutability_across_phases() {
    let mut game = Game::from_permutation(
        Config::new(0),
        permutation_with([
            &["QC", "KC", "AC"],
            &["2S", "2C", "3C", "4C", "5C", "6C", "7C"],
            &["8C", "9C", "TC", "JC"],
            &[],
        ]),
    )
    .unwrap();
    let snapshot = game.clone();
    let hash = game.state_hash();

    // Out-of-phase play and invalid actions do not mutate state.
    let play_action = Action::PlayCard(card("2C"));
    assert_eq!(
        game.apply(play_action),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::Bidding,
            action: play_action
        })
    );
    assert_eq!(game, snapshot);
    assert_eq!(game.state_hash(), hash);
    assert_eq!(
        game.apply(Action::Bid(14)),
        Err(IllegalMove::InvalidBid { bid: 14 })
    );
    assert_eq!(game, snapshot);
    assert_eq!(game.state_hash(), hash);

    bid_in_order(&mut game, [0, 0, 0, 0]);
    let playing_snapshot = game.clone();
    let playing_hash = game.state_hash();
    let bid_action = Action::Bid(0);
    assert_eq!(
        game.apply(bid_action),
        Err(IllegalMove::ActionNotAllowed {
            phase: Phase::Playing,
            action: bid_action
        })
    );
    assert_eq!(game, playing_snapshot);
    assert_eq!(game.state_hash(), playing_hash);

    // A card from another hand is rejected.
    assert_eq!(
        game.apply(Action::PlayCard(card("QC"))),
        Err(IllegalMove::CardNotInHand {
            seat: Seat::One,
            card: card("QC")
        })
    );
    assert_eq!(game, playing_snapshot);
    assert_eq!(game.state_hash(), playing_hash);

    // An invalid redeal permutation leaves state unchanged.
    let mut duplicate = spades_holder_permutation(Seat::Zero);
    let duplicate_card = duplicate[0];
    duplicate[1] = duplicate_card;
    assert_eq!(
        game.deal_with_permutation(duplicate),
        Err(DealError::DuplicateCard(duplicate_card))
    );
    assert_eq!(game, playing_snapshot);
    assert_eq!(game.state_hash(), playing_hash);

    // A valid redeal resets per-hand state but keeps scores and hand number.
    game.deal_with_permutation(spades_holder_permutation(Seat::Zero))
        .unwrap();
    assert_eq!(game.phase(), Phase::Bidding);
    assert_eq!(game.hand_number(), 1);
    assert_eq!(game.dealer(), Seat::Zero);
    assert_eq!(game.bids(), &[None; 4]);

    bid_in_order(&mut game, [0, 0, 0, 0]);
    play_until_complete(&mut game);
    let complete_snapshot = game.clone();
    assert_eq!(game.apply(Action::Bid(0)), Err(IllegalMove::HandComplete));
    assert_eq!(game, complete_snapshot);
    assert_eq!(
        game.apply(Action::PlayCard(card("2C"))),
        Err(IllegalMove::HandComplete)
    );
    assert_eq!(game, complete_snapshot);
}

#[test]
fn golden_deal_and_state_hash() {
    let permutation = shuffled_permutation(42);
    let indices: Vec<u8> = permutation.iter().map(|held| held.index()).collect();
    assert_eq!(&indices[..8], &[6, 28, 12, 39, 40, 0, 26, 25]);
    assert_eq!(&indices[44..], &[23, 11, 2, 34, 37, 8, 10, 9]);

    let mut game = Game::new(Config::new(42));
    assert_eq!(game.state_hash(), 0xd417_2493_e84d_0c69);
    assert_eq!(game.hand(Seat::Zero).as_slice()[0], card("5C"));
    assert_eq!(game.hand(Seat::One).as_slice()[0], card("2C"));
    game.apply(Action::Bid(3)).unwrap();
    assert_eq!(game.state_hash(), 0x0231_a3a5_b8ec_9669);
}
