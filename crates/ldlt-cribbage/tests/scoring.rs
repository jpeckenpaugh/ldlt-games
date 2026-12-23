use ldlt_cards::{Card, Rank, Suit};
use ldlt_cribbage::{
    card_value, is_heels, score_crib, score_hand, HandScore, CRIB_SIZE, HAND_SIZE, KEPT_HAND_SIZE,
};

const C: Suit = Suit::Clubs;
const D: Suit = Suit::Diamonds;
const H: Suit = Suit::Hearts;
const S: Suit = Suit::Spades;

fn c(rank: Rank, suit: Suit) -> Card {
    Card::new(rank, suit)
}

fn check(cards: [Card; 5], fifteens: u8, pairs: u8, runs: u8, flush: u8, nobs: u8) -> HandScore {
    let expected = HandScore::new(fifteens, pairs, runs, flush, nobs);
    assert_eq!(expected.total, fifteens + pairs + runs + flush + nobs);
    let hand = score_hand(&cards);
    assert_eq!(hand, expected, "score_hand({cards:?})");
    hand
}

#[test]
fn constants_match_standard_cribbage() {
    assert_eq!(HAND_SIZE, 6);
    assert_eq!(KEPT_HAND_SIZE, 4);
    assert_eq!(CRIB_SIZE, 4);
    assert_eq!(ldlt_cribbage::MAX_PEG_PLAYS, 12);
    assert_eq!(ldlt_cribbage::DEFAULT_WINNING_SCORE, 121);
}

#[test]
fn twenty_nine_hand_golden() {
    // Three fives and the jack matching the starter's suit, with the fourth
    // five as starter: 16 fifteens + 12 pairs + 1 nobs = 29.
    let cards = [
        c(Rank::Five, C),
        c(Rank::Five, D),
        c(Rank::Five, H),
        c(Rank::Jack, S),
        c(Rank::Five, S),
    ];
    let hand = check(cards, 16, 12, 0, 0, 1);
    assert_eq!(hand.total, 29);
    // The same five cards as a crib score 28: nobs never count in the crib.
    let crib = score_crib(&cards);
    assert_eq!(crib, HandScore::new(16, 12, 0, 0, 0));
    assert_eq!(crib.total, 28);
}

#[test]
fn twenty_eight_hand_golden() {
    // Four fives in hand with a jack starter: 16 fifteens + 12 pairs, no nobs
    // because the jack is the starter, not a held card.
    let cards = [
        c(Rank::Five, C),
        c(Rank::Five, D),
        c(Rank::Five, H),
        c(Rank::Five, S),
        c(Rank::Jack, H),
    ];
    let hand = check(cards, 16, 12, 0, 0, 0);
    assert_eq!(hand.total, 28);

    // Four fives plus a ten-value starter also scores 28.
    let with_ten = [
        c(Rank::Five, C),
        c(Rank::Five, D),
        c(Rank::Five, H),
        c(Rank::Five, S),
        c(Rank::Ten, D),
    ];
    assert_eq!(score_hand(&with_ten), HandScore::new(16, 12, 0, 0, 0));
    assert_eq!(score_crib(&with_ten).total, 28);
}

#[test]
fn twenty_four_and_twenty_hands_golden() {
    // 4,4,5,5 with 6 starter: 8 fifteens, 4 pairs, 12 runs = 24.
    let cards = [
        c(Rank::Four, C),
        c(Rank::Four, D),
        c(Rank::Five, H),
        c(Rank::Five, S),
        c(Rank::Six, C),
    ];
    assert_eq!(check(cards, 8, 4, 12, 0, 0).total, 24);

    // Double-double run 3,3,4,4 with 5 starter: 4 fifteens, 4 pairs,
    // 12 runs = 20.
    let double_double = [
        c(Rank::Three, C),
        c(Rank::Three, D),
        c(Rank::Four, H),
        c(Rank::Four, S),
        c(Rank::Five, C),
    ];
    assert_eq!(check(double_double, 4, 4, 12, 0, 0).total, 20);
}

#[test]
fn double_run_and_run_lengths() {
    // 4,5,5,6 with 7 starter: double run of four (2 * 4 = 8),
    // pair of fives (2), two fifteens (4) = 14.
    let double_run = [
        c(Rank::Four, C),
        c(Rank::Five, D),
        c(Rank::Five, H),
        c(Rank::Six, S),
        c(Rank::Seven, C),
    ];
    assert_eq!(check(double_run, 4, 2, 8, 0, 0).total, 14);

    // Five-card run A-2-3-4-5: one fifteen (2) plus run of five (5) = 7.
    let run_of_five = [
        c(Rank::Ace, C),
        c(Rank::Two, D),
        c(Rank::Three, H),
        c(Rank::Four, S),
        c(Rank::Five, C),
    ];
    assert_eq!(check(run_of_five, 2, 0, 5, 0, 0).total, 7);

    // Ace is low and does not wrap: Q-K-A-2-3 has only A-2-3 (run of 3).
    // Two fifteens (Q+3+2 and K+3+2) = 4.
    let no_wrap = [
        c(Rank::Queen, C),
        c(Rank::King, D),
        c(Rank::Ace, H),
        c(Rank::Two, S),
        c(Rank::Three, C),
    ];
    assert_eq!(check(no_wrap, 4, 0, 3, 0, 0).total, 7);

    // Three-card run with unrelated high cards: 3,4,5 plus 9,K.
    let run_of_three = [
        c(Rank::Three, C),
        c(Rank::Four, D),
        c(Rank::Five, H),
        c(Rank::Nine, S),
        c(Rank::King, C),
    ];
    assert_eq!(check(run_of_three, 2, 0, 3, 0, 0).total, 5);
}

#[test]
fn pairs_pair_royal_and_four_of_a_kind() {
    let pair_royal = [
        c(Rank::Seven, C),
        c(Rank::Seven, D),
        c(Rank::Seven, H),
        c(Rank::Two, C),
        c(Rank::King, S),
    ];
    assert_eq!(check(pair_royal, 0, 6, 0, 0, 0).total, 6);

    let four_of_a_kind = [
        c(Rank::Seven, C),
        c(Rank::Seven, D),
        c(Rank::Seven, H),
        c(Rank::Seven, S),
        c(Rank::Two, C),
    ];
    assert_eq!(check(four_of_a_kind, 0, 12, 0, 0, 0).total, 12);
}

#[test]
fn flush_variants_for_hand_and_crib() {
    // Five clubs: hand and crib both score a five-card flush. The hand also
    // has 2+4+9 = 15 and the run 2-3-4.
    let five_flush = [
        c(Rank::Two, C),
        c(Rank::Four, C),
        c(Rank::Seven, C),
        c(Rank::Nine, C),
        c(Rank::Three, C),
    ];
    assert_eq!(check(five_flush, 2, 0, 3, 5, 0).total, 10);
    assert_eq!(score_crib(&five_flush), HandScore::new(2, 0, 3, 5, 0));

    // Four clubs in hand with a non-club starter: hand scores 4 for the
    // flush, crib scores 0 (a crib needs all five cards).
    let four_flush = [
        c(Rank::Two, C),
        c(Rank::Four, C),
        c(Rank::Seven, C),
        c(Rank::Nine, C),
        c(Rank::Ten, D),
    ];
    assert_eq!(check(four_flush, 2, 0, 0, 4, 0).total, 6);
    assert_eq!(score_crib(&four_flush), HandScore::new(2, 0, 0, 0, 0));

    // Four clubs in hand with a matching starter: five-card flush.
    let five_from_hand = [
        c(Rank::Two, C),
        c(Rank::Four, C),
        c(Rank::Seven, C),
        c(Rank::Nine, C),
        c(Rank::King, C),
    ];
    assert_eq!(score_hand(&five_from_hand).flush, 5);
    assert_eq!(score_crib(&five_from_hand).flush, 5);
}

#[test]
fn nobs_only_scores_in_a_hand() {
    // Jack of clubs in hand matches the two of clubs starter.
    let nobs = [
        c(Rank::Jack, C),
        c(Rank::Five, D),
        c(Rank::Seven, H),
        c(Rank::Nine, S),
        c(Rank::Two, C),
    ];
    assert_eq!(check(nobs, 2, 0, 0, 0, 1).total, 3);
    assert_eq!(score_crib(&nobs), HandScore::new(2, 0, 0, 0, 0));

    // A jack that does not match the starter's suit is not nobs.
    let no_nobs = [
        c(Rank::Jack, D),
        c(Rank::Five, D),
        c(Rank::Seven, H),
        c(Rank::Nine, S),
        c(Rank::Two, C),
    ];
    assert_eq!(score_hand(&no_nobs).nobs, 0);
    assert_eq!(score_crib(&no_nobs).nobs, 0);
}

#[test]
fn zero_score_hands_and_cribs() {
    // 2,4,6,8,K: no fifteen, no pair, no run of three, mixed suits, no nobs.
    let zero = [
        c(Rank::Two, C),
        c(Rank::Four, D),
        c(Rank::Six, H),
        c(Rank::Eight, S),
        c(Rank::King, S),
    ];
    assert_eq!(score_hand(&zero), HandScore::default());
    assert_eq!(score_crib(&zero), HandScore::default());
    assert_eq!(score_hand(&zero).total, 0);
    assert!(score_hand(&zero).is_zero());
}

#[test]
fn card_values_and_heels() {
    assert_eq!(card_value(c(Rank::Ace, C)), 1);
    for (rank, value) in [
        (Rank::Two, 2),
        (Rank::Three, 3),
        (Rank::Four, 4),
        (Rank::Five, 5),
        (Rank::Six, 6),
        (Rank::Seven, 7),
        (Rank::Eight, 8),
        (Rank::Nine, 9),
        (Rank::Ten, 10),
        (Rank::Jack, 10),
        (Rank::Queen, 10),
        (Rank::King, 10),
    ] {
        assert_eq!(card_value(c(rank, C)), value);
    }
    for suit in Suit::ALL {
        assert!(is_heels(c(Rank::Jack, suit)));
    }
    for rank in Rank::ALL {
        if rank != Rank::Jack {
            assert!(!is_heels(c(rank, C)));
        }
    }
}

#[test]
fn hand_score_constructor_totals_and_saturates() {
    let score = HandScore::new(16, 12, 0, 0, 1);
    assert_eq!(score.total, 29);
    assert!(!score.is_zero());
    let maxed = HandScore::new(250, 10, 0, 0, 0);
    assert_eq!(maxed.total, u8::MAX);
}
