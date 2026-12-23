//! Allocation-free 5-to-7 card Texas Hold'em hand evaluation.
//!
//! [`evaluate_five`] scores exactly five cards, [`evaluate_seven`] picks the
//! best five-card hand out of seven, and [`best_five`] / [`evaluate`] accept
//! any slice of 5 through 7 cards.
//!
//! # Ranking
//!
//! Categories from lowest to highest:
//!
//! 1. [`HandCategory::HighCard`]
//! 2. [`HandCategory::OnePair`]
//! 3. [`HandCategory::TwoPair`]
//! 4. [`HandCategory::ThreeOfAKind`]
//! 5. [`HandCategory::Straight`]
//! 6. [`HandCategory::Flush`]
//! 7. [`HandCategory::FullHouse`]
//! 8. [`HandCategory::FourOfAKind`]
//! 9. [`HandCategory::StraightFlush`]
//!
//! A royal flush is an ace-high straight flush, not a separate category.
//! Aces play high except in the wheel `A-2-3-4-5`, which is a five-high
//! straight (and five-high straight flush) and loses to every higher
//! straight. There is no wrap-around straight such as `Q-K-A-2-3`.
//!
//! [`HandValue`] stores the category plus five kicker ranks ordered from most
//! to least significant, each in `0..=12` where `Two = 0`, ..., `Ace = 12`.
//! Unused kickers are zero. Values compare lexicographically by category and
//! then by the kicker array, so equal values tie and split the pot.
//!
//! # Best five of seven
//!
//! [`best_five`] examines every five-card subset: 21 combinations for seven
//! cards, 6 for six cards, and 1 for five cards. When two subsets score
//! equally it keeps the first in ascending bitmask order over the input
//! slice, so the returned cards are deterministic.
//!
//! ```
//! use ldlt_cards::{Card, Rank, Suit};
//! use ldlt_poker::{evaluate_seven, HandCategory};
//!
//! let cards = [
//!     Card::new(Rank::Ace, Suit::Spades),
//!     Card::new(Rank::King, Suit::Spades),
//!     Card::new(Rank::Queen, Suit::Spades),
//!     Card::new(Rank::Jack, Suit::Spades),
//!     Card::new(Rank::Ten, Suit::Spades),
//!     Card::new(Rank::Two, Suit::Clubs),
//!     Card::new(Rank::Three, Suit::Diamonds),
//! ];
//! let value = evaluate_seven(&cards);
//! assert_eq!(value.category(), HandCategory::StraightFlush);
//! assert_eq!(value.kickers(), [12, 0, 0, 0, 0]);
//! ```

use core::fmt;

use ldlt_cards::Card;

/// Minimum number of cards accepted by [`evaluate`] and [`best_five`].
pub const MIN_EVALUATED_CARDS: usize = 5;

/// Maximum number of cards accepted by [`evaluate`] and [`best_five`].
pub const MAX_EVALUATED_CARDS: usize = 7;

/// A five-card poker hand category, ordered from weakest to strongest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HandCategory {
    /// Five cards of distinct ranks and mixed suits.
    HighCard,
    /// One pair plus three kickers.
    OnePair,
    /// Two pairs plus one kicker.
    TwoPair,
    /// Three of a kind plus two kickers.
    ThreeOfAKind,
    /// Five consecutive ranks.
    Straight,
    /// Five cards of the same suit.
    Flush,
    /// Three of a kind plus a pair.
    FullHouse,
    /// Four of a kind plus one kicker.
    FourOfAKind,
    /// Five consecutive ranks of the same suit (includes the wheel and royal).
    StraightFlush,
}

impl HandCategory {
    /// All nine categories in ascending strength order.
    pub const ALL: [HandCategory; 9] = [
        HandCategory::HighCard,
        HandCategory::OnePair,
        HandCategory::TwoPair,
        HandCategory::ThreeOfAKind,
        HandCategory::Straight,
        HandCategory::Flush,
        HandCategory::FullHouse,
        HandCategory::FourOfAKind,
        HandCategory::StraightFlush,
    ];

    /// Returns the zero-based strength index (`HighCard = 0`, ..., `StraightFlush = 8`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            Self::HighCard => 0,
            Self::OnePair => 1,
            Self::TwoPair => 2,
            Self::ThreeOfAKind => 3,
            Self::Straight => 4,
            Self::Flush => 5,
            Self::FullHouse => 6,
            Self::FourOfAKind => 7,
            Self::StraightFlush => 8,
        }
    }

    /// Returns the conventional snake-case name of the category.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::HighCard => "high_card",
            Self::OnePair => "one_pair",
            Self::TwoPair => "two_pair",
            Self::ThreeOfAKind => "three_of_a_kind",
            Self::Straight => "straight",
            Self::Flush => "flush",
            Self::FullHouse => "full_house",
            Self::FourOfAKind => "four_of_a_kind",
            Self::StraightFlush => "straight_flush",
        }
    }
}

impl fmt::Display for HandCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A comparable five-card hand value: category plus ordered kicker ranks.
///
/// Kickers are raw canonical rank indices in `0..=12` (`Two = 0`, ...,
/// `Ace = 12`), most significant first, with unused trailing slots zero.
/// Ordering is category first and then lexicographic kicker order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HandValue {
    category: HandCategory,
    kickers: [u8; 5],
}

impl HandValue {
    const fn new(category: HandCategory, kickers: [u8; 5]) -> Self {
        Self { category, kickers }
    }

    /// Returns the hand category.
    #[must_use]
    pub const fn category(self) -> HandCategory {
        self.category
    }

    /// Returns the five kicker slots, most significant first.
    #[must_use]
    pub const fn kickers(self) -> [u8; 5] {
        self.kickers
    }

    /// Returns the most significant kicker rank, or `0` when unused.
    #[must_use]
    pub const fn high_kicker(self) -> u8 {
        self.kickers[0]
    }
}

impl fmt::Display for HandValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}({},{},{},{},{})",
            self.category,
            self.kickers[0],
            self.kickers[1],
            self.kickers[2],
            self.kickers[3],
            self.kickers[4]
        )
    }
}

/// The evaluated value and exact five cards chosen by [`best_five`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BestFive {
    /// The score of [`cards`](Self::cards).
    pub value: HandValue,
    /// The selected five cards.
    pub cards: [Card; 5],
}

/// Returns the high rank index of a five-rank straight in `mask`, if any.
///
/// The wheel `A-2-3-4-5` returns `Some(3)` (the rank index of five).
fn straight_high(mask: u16) -> Option<u8> {
    const WHEEL: u16 = (1 << 12) | (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3);
    if mask & WHEEL == WHEEL {
        return Some(3);
    }
    for high in (4u8..=12).rev() {
        let window: u16 = 0x1F << (high - 4);
        if mask & window == window {
            return Some(high);
        }
    }
    None
}

fn collect_descending(mask: u16) -> [u8; 5] {
    let mut ranks = [0u8; 5];
    let mut count = 0usize;
    for rank in (0u8..=12).rev() {
        if mask & (1 << rank) != 0 {
            ranks[count] = rank;
            count += 1;
            if count == 5 {
                break;
            }
        }
    }
    ranks
}

/// Evaluates exactly five distinct cards.
///
/// This is a pure function of the rank and suit multiset; card order does
/// not matter. Passing duplicate cards is not meaningful and is not detected.
#[must_use]
pub fn evaluate_five(cards: &[Card; 5]) -> HandValue {
    let mut counts = [0u8; 13];
    let mut suit_counts = [0u8; 4];
    let mut rank_mask = 0u16;
    for card in cards {
        let rank = card.rank().index() as usize;
        counts[rank] += 1;
        suit_counts[card.suit().index() as usize] += 1;
        rank_mask |= 1 << rank;
    }

    let is_flush = suit_counts.contains(&5);
    let straight = straight_high(rank_mask);

    if is_flush {
        if let Some(high) = straight {
            return HandValue::new(HandCategory::StraightFlush, [high, 0, 0, 0, 0]);
        }
        return HandValue::new(HandCategory::Flush, collect_descending(rank_mask));
    }

    if let Some(high) = straight {
        return HandValue::new(HandCategory::Straight, [high, 0, 0, 0, 0]);
    }

    let mut four = None;
    let mut three = None;
    let mut pairs = [0u8; 2];
    let mut pair_count = 0usize;
    for rank in (0u8..=12).rev() {
        match counts[rank as usize] {
            4 => four = Some(rank),
            3 => three = Some(rank),
            2 if pair_count < 2 => {
                pairs[pair_count] = rank;
                pair_count += 1;
            }
            _ => {}
        }
    }

    if let Some(quad) = four {
        let mut kicker = 0u8;
        for rank in (0u8..=12).rev() {
            if counts[rank as usize] == 1 {
                kicker = rank;
                break;
            }
        }
        return HandValue::new(HandCategory::FourOfAKind, [quad, kicker, 0, 0, 0]);
    }

    if let Some(trips) = three {
        if pair_count >= 1 {
            return HandValue::new(HandCategory::FullHouse, [trips, pairs[0], 0, 0, 0]);
        }
        let mut kickers = [0u8; 2];
        let mut found = 0usize;
        for rank in (0u8..=12).rev() {
            if counts[rank as usize] == 1 {
                kickers[found] = rank;
                found += 1;
                if found == 2 {
                    break;
                }
            }
        }
        return HandValue::new(
            HandCategory::ThreeOfAKind,
            [trips, kickers[0], kickers[1], 0, 0],
        );
    }

    if pair_count == 2 {
        let mut kicker = 0u8;
        for rank in (0u8..=12).rev() {
            if counts[rank as usize] == 1 {
                kicker = rank;
                break;
            }
        }
        return HandValue::new(HandCategory::TwoPair, [pairs[0], pairs[1], kicker, 0, 0]);
    }

    if pair_count == 1 {
        let mut kickers = [0u8; 3];
        let mut found = 0usize;
        for rank in (0u8..=12).rev() {
            if counts[rank as usize] == 1 {
                kickers[found] = rank;
                found += 1;
                if found == 3 {
                    break;
                }
            }
        }
        return HandValue::new(
            HandCategory::OnePair,
            [pairs[0], kickers[0], kickers[1], kickers[2], 0],
        );
    }

    HandValue::new(HandCategory::HighCard, collect_descending(rank_mask))
}

/// Evaluates exactly seven cards, choosing the best five-card subset.
///
/// All 21 five-card combinations are compared; ties keep the first subset in
/// ascending bitmask order. Use [`best_five`] if the chosen cards are needed.
#[must_use]
pub fn evaluate_seven(cards: &[Card; 7]) -> HandValue {
    best_five(cards.as_slice())
        .expect("seven cards always contain a five-card subset")
        .value
}

/// Evaluates any slice of 5 through 7 cards, choosing the best five.
///
/// Returns `None` when `cards.len()` is outside
/// [`MIN_EVALUATED_CARDS`]`..=`[`MAX_EVALUATED_CARDS`].
#[must_use]
pub fn evaluate(cards: &[Card]) -> Option<HandValue> {
    best_five(cards).map(|best| best.value)
}

/// Finds the best five-card subset of a slice of 5 through 7 cards.
///
/// Every five-card subset is scored. For seven cards that is 21
/// combinations, for six cards 6, and for five cards 1. Equal-scoring
/// subsets keep the first one encountered in ascending bitmask order.
/// Returns `None` when `cards.len()` is outside 5..=7.
#[must_use]
pub fn best_five(cards: &[Card]) -> Option<BestFive> {
    let len = cards.len();
    if !(MIN_EVALUATED_CARDS..=MAX_EVALUATED_CARDS).contains(&len) {
        return None;
    }

    let mut best: Option<BestFive> = None;
    let limit = 1u8 << len;
    for mask in 0u8..limit {
        if mask.count_ones() != 5 {
            continue;
        }
        let mut subset = [cards[0]; 5];
        let mut slot = 0usize;
        for (index, &card) in cards.iter().enumerate() {
            if mask & (1u8 << index) != 0 {
                subset[slot] = card;
                slot += 1;
            }
        }
        let value = evaluate_five(&subset);
        if best.map_or(true, |current| value > current.value) {
            best = Some(BestFive {
                value,
                cards: subset,
            });
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;
    use ldlt_cards::{Rank, Suit};

    fn c(rank: Rank, suit: Suit) -> Card {
        Card::new(rank, suit)
    }

    #[test]
    fn category_indices_and_names() {
        for (index, category) in HandCategory::ALL.into_iter().enumerate() {
            assert_eq!(category.index(), index as u8);
            assert!(!category.name().is_empty());
            assert_eq!(category.to_string(), category.name());
        }
        assert_eq!(
            HandValue::new(HandCategory::HighCard, [1, 0, 0, 0, 0]).high_kicker(),
            1
        );
    }

    #[test]
    fn five_card_groups() {
        let royal = [
            c(Rank::Ace, Suit::Spades),
            c(Rank::King, Suit::Spades),
            c(Rank::Queen, Suit::Spades),
            c(Rank::Jack, Suit::Spades),
            c(Rank::Ten, Suit::Spades),
        ];
        assert_eq!(
            evaluate_five(&royal),
            HandValue::new(HandCategory::StraightFlush, [12, 0, 0, 0, 0])
        );

        let quads = [
            c(Rank::Seven, Suit::Clubs),
            c(Rank::Seven, Suit::Diamonds),
            c(Rank::Seven, Suit::Hearts),
            c(Rank::Seven, Suit::Spades),
            c(Rank::Ace, Suit::Clubs),
        ];
        assert_eq!(
            evaluate_five(&quads),
            HandValue::new(HandCategory::FourOfAKind, [5, 12, 0, 0, 0])
        );

        let full = [
            c(Rank::Five, Suit::Clubs),
            c(Rank::Five, Suit::Diamonds),
            c(Rank::Five, Suit::Hearts),
            c(Rank::Two, Suit::Clubs),
            c(Rank::Two, Suit::Diamonds),
        ];
        assert_eq!(
            evaluate_five(&full),
            HandValue::new(HandCategory::FullHouse, [3, 0, 0, 0, 0])
        );

        let flush = [
            c(Rank::Ace, Suit::Hearts),
            c(Rank::Jack, Suit::Hearts),
            c(Rank::Nine, Suit::Hearts),
            c(Rank::Six, Suit::Hearts),
            c(Rank::Four, Suit::Hearts),
        ];
        assert_eq!(
            evaluate_five(&flush),
            HandValue::new(HandCategory::Flush, [12, 9, 7, 4, 2])
        );

        let straight = [
            c(Rank::Six, Suit::Clubs),
            c(Rank::Seven, Suit::Diamonds),
            c(Rank::Eight, Suit::Hearts),
            c(Rank::Nine, Suit::Spades),
            c(Rank::Ten, Suit::Clubs),
        ];
        assert_eq!(
            evaluate_five(&straight),
            HandValue::new(HandCategory::Straight, [8, 0, 0, 0, 0])
        );

        let trips = [
            c(Rank::King, Suit::Clubs),
            c(Rank::King, Suit::Diamonds),
            c(Rank::King, Suit::Hearts),
            c(Rank::Ace, Suit::Clubs),
            c(Rank::Queen, Suit::Spades),
        ];
        assert_eq!(
            evaluate_five(&trips),
            HandValue::new(HandCategory::ThreeOfAKind, [11, 12, 10, 0, 0])
        );

        let two_pair = [
            c(Rank::Six, Suit::Clubs),
            c(Rank::Six, Suit::Diamonds),
            c(Rank::Three, Suit::Hearts),
            c(Rank::Three, Suit::Spades),
            c(Rank::King, Suit::Clubs),
        ];
        assert_eq!(
            evaluate_five(&two_pair),
            HandValue::new(HandCategory::TwoPair, [4, 1, 11, 0, 0])
        );

        let pair = [
            c(Rank::Queen, Suit::Clubs),
            c(Rank::Queen, Suit::Diamonds),
            c(Rank::Ace, Suit::Hearts),
            c(Rank::Nine, Suit::Spades),
            c(Rank::Four, Suit::Clubs),
        ];
        assert_eq!(
            evaluate_five(&pair),
            HandValue::new(HandCategory::OnePair, [10, 12, 7, 2, 0])
        );

        let high = [
            c(Rank::Ace, Suit::Clubs),
            c(Rank::King, Suit::Diamonds),
            c(Rank::Nine, Suit::Hearts),
            c(Rank::Six, Suit::Spades),
            c(Rank::Three, Suit::Clubs),
        ];
        assert_eq!(
            evaluate_five(&high),
            HandValue::new(HandCategory::HighCard, [12, 11, 7, 4, 1])
        );
    }

    #[test]
    fn wheel_and_steel_wheel() {
        let wheel = [
            c(Rank::Ace, Suit::Clubs),
            c(Rank::Two, Suit::Diamonds),
            c(Rank::Three, Suit::Hearts),
            c(Rank::Four, Suit::Spades),
            c(Rank::Five, Suit::Clubs),
        ];
        let wheel_value = evaluate_five(&wheel);
        assert_eq!(
            wheel_value,
            HandValue::new(HandCategory::Straight, [3, 0, 0, 0, 0])
        );

        let six_high = [
            c(Rank::Two, Suit::Clubs),
            c(Rank::Three, Suit::Diamonds),
            c(Rank::Four, Suit::Hearts),
            c(Rank::Five, Suit::Spades),
            c(Rank::Six, Suit::Clubs),
        ];
        assert!(evaluate_five(&six_high) > wheel_value);

        let steel = [
            c(Rank::Ace, Suit::Spades),
            c(Rank::Two, Suit::Spades),
            c(Rank::Three, Suit::Spades),
            c(Rank::Four, Suit::Spades),
            c(Rank::Five, Suit::Spades),
        ];
        assert_eq!(
            evaluate_five(&steel),
            HandValue::new(HandCategory::StraightFlush, [3, 0, 0, 0, 0])
        );

        let names = [
            c(Rank::Nine, Suit::Clubs),
            c(Rank::Ten, Suit::Clubs),
            c(Rank::Jack, Suit::Clubs),
            c(Rank::Queen, Suit::Clubs),
            c(Rank::King, Suit::Clubs),
        ];
        assert!(
            evaluate_five(&names) > HandValue::new(HandCategory::StraightFlush, [3, 0, 0, 0, 0])
        );
    }

    #[test]
    fn best_five_rejects_wrong_card_counts() {
        let card = c(Rank::Ace, Suit::Spades);
        assert!(best_five(&[]).is_none());
        assert!(best_five(&[card; 4]).is_none());
        assert!(evaluate(&[card; 8]).is_none());
    }
}
