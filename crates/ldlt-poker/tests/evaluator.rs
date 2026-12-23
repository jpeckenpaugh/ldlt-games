use ldlt_cards::{Card, CardSet, Deck, Rank, Suit};
use ldlt_poker::{
    best_five, evaluate, evaluate_five, evaluate_seven, HandCategory, HandValue,
    MAX_EVALUATED_CARDS, MIN_EVALUATED_CARDS,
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

fn five(cards: &[&str]) -> [Card; 5] {
    assert_eq!(cards.len(), 5);
    [
        card(cards[0]),
        card(cards[1]),
        card(cards[2]),
        card(cards[3]),
        card(cards[4]),
    ]
}

fn value(cards: &[&str]) -> HandValue {
    evaluate_five(&five(cards))
}

fn assert_value(hand: &[&str], category: HandCategory, kickers: [u8; 5]) {
    let actual = value(hand);
    assert_eq!(actual.category(), category, "hand {hand:?} value {actual}");
    assert_eq!(actual.kickers(), kickers, "hand {hand:?} value {actual}");
}

#[test]
fn category_order_and_names() {
    let ordered = [
        (&["AS", "KD", "9H", "6S", "3C"][..], HandCategory::HighCard),
        (&["QS", "QD", "AH", "9S", "4C"][..], HandCategory::OnePair),
        (&["6S", "6D", "3H", "3S", "KC"][..], HandCategory::TwoPair),
        (
            &["KS", "KD", "KH", "AS", "QS"][..],
            HandCategory::ThreeOfAKind,
        ),
        (&["6S", "7D", "8H", "9S", "TC"][..], HandCategory::Straight),
        (&["AS", "JS", "9S", "6S", "4S"][..], HandCategory::Flush),
        (&["5S", "5D", "5H", "2S", "2D"][..], HandCategory::FullHouse),
        (
            &["7S", "7D", "7H", "7C", "AS"][..],
            HandCategory::FourOfAKind,
        ),
        (
            &["AS", "KS", "QS", "JS", "TS"][..],
            HandCategory::StraightFlush,
        ),
    ];

    let mut previous: Option<HandValue> = None;
    for (index, (cards, expected)) in ordered.into_iter().enumerate() {
        let actual = value(cards);
        assert_eq!(actual.category(), expected);
        assert_eq!(actual.category().index(), index as u8);
        assert_eq!(actual.category().name(), expected.name());
        if let Some(previous) = previous {
            assert!(actual > previous, "{actual} should beat {previous}");
        }
        previous = Some(actual);
    }
    assert_eq!(HandCategory::ALL.len(), 9);
    assert_eq!(HandCategory::HighCard.index(), 0);
    assert_eq!(HandCategory::StraightFlush.index(), 8);
}

#[test]
fn high_card_and_all_kickers() {
    assert_value(
        &["AS", "KD", "9H", "6S", "3C"],
        HandCategory::HighCard,
        [12, 11, 7, 4, 1],
    );
    assert_value(
        &["AH", "KC", "9D", "6H", "2S"],
        HandCategory::HighCard,
        [12, 11, 7, 4, 0],
    );
    assert!(value(&["AH", "KC", "9D", "6H", "2S"]) < value(&["AS", "KD", "9H", "6S", "3C"]));
    assert!(value(&["AS", "QD", "JH", "6S", "5C"]) < value(&["AS", "KD", "9H", "6S", "3C"]));
    assert!(value(&["AS", "KD", "9H", "5S", "4C"]) < value(&["AS", "KD", "9H", "6S", "3C"]));
    assert_equal_unordered(
        &["AS", "KD", "9H", "6S", "3C"],
        &["AC", "KH", "9S", "6D", "3H"],
    );
}

fn assert_equal_unordered(a: &[&str], b: &[&str]) {
    assert_eq!(value(a), value(b));
}

#[test]
fn pair_kickers_and_pair_rank() {
    assert_value(
        &["QS", "QD", "AH", "9S", "4C"],
        HandCategory::OnePair,
        [10, 12, 7, 2, 0],
    );
    assert_value(
        &["QH", "QC", "AH", "9D", "3S"],
        HandCategory::OnePair,
        [10, 12, 7, 1, 0],
    );
    assert!(value(&["QH", "QC", "AH", "9D", "3S"]) < value(&["QS", "QD", "AH", "9S", "4C"]));
    assert!(value(&["JS", "JD", "AH", "KS", "QC"]) < value(&["QS", "QD", "2H", "3S", "4C"]));
    assert_eq!(
        value(&["2S", "2D", "AH", "KS", "QC"]).kickers(),
        [0, 12, 11, 10, 0]
    );
}

#[test]
fn two_pair_and_trips_kickers() {
    assert_value(
        &["6S", "6D", "3H", "3S", "KC"],
        HandCategory::TwoPair,
        [4, 1, 11, 0, 0],
    );
    assert_value(
        &["6S", "6D", "3H", "3S", "QC"],
        HandCategory::TwoPair,
        [4, 1, 10, 0, 0],
    );
    assert!(value(&["6S", "6D", "3H", "3S", "QC"]) < value(&["6S", "6D", "3H", "3S", "KC"]));
    assert!(value(&["6S", "6D", "2H", "2S", "AC"]) < value(&["6S", "6D", "3H", "3S", "QC"]));
    // The higher pair dominates even when the lower pair is much smaller.
    assert!(value(&["5S", "5D", "AH", "AS", "KC"]) > value(&["6S", "6D", "2H", "2S", "3C"]));

    assert_value(
        &["KS", "KD", "KH", "AS", "QS"],
        HandCategory::ThreeOfAKind,
        [11, 12, 10, 0, 0],
    );
    assert_value(
        &["KS", "KD", "KH", "AS", "JS"],
        HandCategory::ThreeOfAKind,
        [11, 12, 9, 0, 0],
    );
    assert!(value(&["KS", "KD", "KH", "AS", "JS"]) < value(&["KS", "KD", "KH", "AS", "QS"]));
    assert!(value(&["QS", "QD", "QH", "AS", "KS"]) < value(&["KS", "KD", "KH", "2S", "3S"]));
}

#[test]
fn straight_ordering_and_wheel() {
    let wheel = value(&["AS", "2D", "3H", "4S", "5C"]);
    assert_eq!(wheel.category(), HandCategory::Straight);
    assert_eq!(wheel.kickers(), [3, 0, 0, 0, 0]);

    let six_high = value(&["2S", "3D", "4H", "5S", "6C"]);
    assert_eq!(six_high.kickers(), [4, 0, 0, 0, 0]);
    assert!(six_high > wheel);

    let broadway = value(&["AS", "KD", "QH", "JS", "TC"]);
    assert_eq!(broadway.kickers(), [12, 0, 0, 0, 0]);
    assert!(broadway > value(&["KS", "QD", "JH", "TS", "9C"]));
    assert_eq!(
        value(&["AS", "2D", "3H", "4S", "5C"]),
        value(&["AH", "2C", "3D", "4H", "5S"])
    );

    // No wrap-around straight Q-K-A-2-3.
    let wrap = value(&["QS", "KD", "AH", "2S", "3C"]);
    assert_eq!(wrap.category(), HandCategory::HighCard);
    assert_eq!(wrap.kickers(), [12, 11, 10, 1, 0]);
}

#[test]
fn flush_and_full_house_ordering() {
    assert_value(
        &["AS", "JS", "9S", "6S", "4S"],
        HandCategory::Flush,
        [12, 9, 7, 4, 2],
    );
    assert_value(
        &["AH", "JH", "9H", "6H", "3H"],
        HandCategory::Flush,
        [12, 9, 7, 4, 1],
    );
    assert!(value(&["AH", "JH", "9H", "6H", "3H"]) < value(&["AS", "JS", "9S", "6S", "4S"]));
    assert!(value(&["KS", "QS", "JS", "9S", "8S"]) < value(&["AS", "2S", "3S", "4S", "5S"]));
    // A straight is not a flush even when four cards share a suit.
    assert_eq!(
        value(&["AS", "2S", "3S", "4S", "5C"]).category(),
        HandCategory::Straight
    );

    assert_value(
        &["5S", "5D", "5H", "2S", "2D"],
        HandCategory::FullHouse,
        [3, 0, 0, 0, 0],
    );
    assert_value(
        &["4S", "4D", "4H", "AS", "AD"],
        HandCategory::FullHouse,
        [2, 12, 0, 0, 0],
    );
    // Trips rank dominates the pair: fives full of twos beats fours full of aces.
    assert!(value(&["5S", "5D", "5H", "2S", "2D"]) > value(&["4S", "4D", "4H", "AS", "AD"]));
    // With equal trips, the pair rank decides.
    assert!(value(&["5S", "5D", "5H", "3S", "3D"]) > value(&["5S", "5D", "5H", "2S", "2D"]));
}

#[test]
fn quads_and_straight_flush_ordering() {
    assert_value(
        &["7S", "7D", "7H", "7C", "AS"],
        HandCategory::FourOfAKind,
        [5, 12, 0, 0, 0],
    );
    assert_value(
        &["7S", "7D", "7H", "7C", "KS"],
        HandCategory::FourOfAKind,
        [5, 11, 0, 0, 0],
    );
    assert!(value(&["7S", "7D", "7H", "7C", "KS"]) < value(&["7S", "7D", "7H", "7C", "AS"]));
    assert!(value(&["6S", "6D", "6H", "6C", "AS"]) < value(&["7S", "7D", "7H", "7C", "2S"]));

    let royal = value(&["AS", "KS", "QS", "JS", "TS"]);
    assert_eq!(royal.category(), HandCategory::StraightFlush);
    assert_eq!(royal.kickers(), [12, 0, 0, 0, 0]);

    let steel_wheel = value(&["AS", "2S", "3S", "4S", "5S"]);
    assert_eq!(steel_wheel.category(), HandCategory::StraightFlush);
    assert_eq!(steel_wheel.kickers(), [3, 0, 0, 0, 0]);
    assert!(value(&["2H", "3H", "4H", "5H", "6H"]) > steel_wheel);
    assert!(royal > value(&["KH", "QH", "JH", "TH", "9H"]));
    // Quads lose to a straight flush.
    assert!(value(&["7S", "7D", "7H", "7C", "AS"]) < steel_wheel);
}

#[test]
fn ties_ignore_suits_and_card_order() {
    assert_eq!(
        value(&["AS", "KD", "9H", "6S", "3C"]),
        value(&["AC", "KH", "9S", "6D", "3H"])
    );
    assert_eq!(
        value(&["AS", "KD", "QH", "JS", "TC"]),
        value(&["AH", "KC", "QD", "JH", "TS"])
    );
    assert_eq!(
        value(&["QS", "QD", "AH", "9S", "4C"]),
        value(&["QH", "QC", "AS", "9D", "4H"])
    );
    let original = five(&["6S", "7D", "8H", "9S", "TC"]);
    let mut reversed = original;
    reversed.reverse();
    assert_eq!(evaluate_five(&original), evaluate_five(&reversed));
}

#[test]
fn seven_card_best_five_selection() {
    // Six hearts plus two off-suit cards: the best hand is the top five spades.
    let cards = [
        card("AS"),
        card("KS"),
        card("QS"),
        card("JS"),
        card("9S"),
        card("3S"),
        card("2D"),
    ];
    let best = best_five(&cards).unwrap();
    assert_eq!(best.value.category(), HandCategory::Flush);
    assert_eq!(best.value.kickers(), [12, 11, 10, 9, 7]);
    assert_eq!(
        best.cards.iter().map(|c| c.suit()).collect::<Vec<_>>(),
        vec![Suit::Spades; 5]
    );
    assert!(best.cards.contains(&card("AS")));
    assert!(best.cards.contains(&card("KS")));
    assert!(best.cards.contains(&card("QS")));
    assert!(best.cards.contains(&card("JS")));
    assert!(best.cards.contains(&card("9S")));
    assert_eq!(evaluate_seven(&cards), best.value);
    assert_eq!(evaluate(&cards), Some(best.value));

    // Two trips make the best full house from the higher trips.
    let two_trips = [
        card("KS"),
        card("KD"),
        card("KH"),
        card("7S"),
        card("7D"),
        card("7H"),
        card("2C"),
    ];
    let best = best_five(&two_trips).unwrap();
    assert_eq!(best.value.category(), HandCategory::FullHouse);
    assert_eq!(best.value.kickers(), [11, 5, 0, 0, 0]);
    assert_eq!(evaluate_seven(&two_trips), best.value);

    // Quads plus two side cards: the ace kicker plays.
    let quads = [
        card("4S"),
        card("4D"),
        card("4H"),
        card("4C"),
        card("AS"),
        card("KD"),
        card("2C"),
    ];
    assert_eq!(
        evaluate_seven(&quads),
        value(&["4S", "4D", "4H", "4C", "AS"])
    );

    // Wheel from seven cards, ignoring the king and queen.
    let wheel = [
        card("AS"),
        card("2D"),
        card("3H"),
        card("4S"),
        card("5C"),
        card("KS"),
        card("QH"),
    ];
    assert_eq!(
        evaluate_seven(&wheel),
        value(&["AS", "2D", "3H", "4S", "5C"])
    );
    assert_eq!(evaluate(&wheel[..6]), Some(evaluate_seven(&wheel)));

    // A seven-card straight flush beats quads and a full house in the same hand.
    let monster = [
        card("AS"),
        card("KS"),
        card("QS"),
        card("JS"),
        card("TS"),
        card("9S"),
        card("AC"),
    ];
    assert_eq!(
        evaluate_seven(&monster).category(),
        HandCategory::StraightFlush
    );
    assert_eq!(evaluate_seven(&monster).kickers(), [12, 0, 0, 0, 0]);
}

#[test]
fn seven_card_brute_force_checks_all_twenty_one_combinations() {
    let mut deck = Deck::standard();
    deck.shuffle(&mut SplitMix64::new(2026));
    let order = deck.cards().to_vec();

    for hand_index in 0..100usize {
        let start = (hand_index * 3) % 45;
        let seven: [Card; 7] = order[start..start + 7].try_into().unwrap();
        let expected = evaluate_seven(&seven);

        let mut brute_best: Option<HandValue> = None;
        let mut combination_count = 0usize;
        for mask in 0u8..(1u8 << 7) {
            if mask.count_ones() != 5 {
                continue;
            }
            combination_count += 1;
            let mut combo = [seven[0]; 5];
            let mut slot = 0;
            for (index, &card) in seven.iter().enumerate() {
                if mask & (1 << index) != 0 {
                    combo[slot] = card;
                    slot += 1;
                }
            }
            let candidate = evaluate_five(&combo);
            if brute_best.map_or(true, |current| candidate > current) {
                brute_best = Some(candidate);
            }
        }
        assert_eq!(combination_count, 21);
        assert_eq!(Some(expected), brute_best);

        let best = best_five(&seven).unwrap();
        assert_eq!(best.value, expected);
        assert_eq!(evaluate_five(&best.cards), best.value);
        let mut remaining = CardSet::from_iter(seven);
        for card in best.cards {
            assert!(remaining.remove(card), "best five repeated a card");
        }
        assert_eq!(remaining.len(), 2);
        assert_eq!(evaluate(&seven), Some(expected));
    }
}

#[test]
fn boundary_card_counts() {
    assert_eq!(MIN_EVALUATED_CARDS, 5);
    assert_eq!(MAX_EVALUATED_CARDS, 7);
    let card = card("AS");
    assert!(evaluate(&[]).is_none());
    assert!(evaluate(&[card; 4]).is_none());
    assert!(evaluate(&[card; 8]).is_none());
    assert!(best_five(&[card; 4]).is_none());
    assert!(best_five(&[card; 8]).is_none());
    assert_eq!(evaluate(&[card; 8]), None);
}
