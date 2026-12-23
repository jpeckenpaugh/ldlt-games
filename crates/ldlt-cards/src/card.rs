//! Card primitives: ranks, suits, colors, and compact cards.

use core::fmt;

/// The number of ranks in a standard suit.
pub const RANKS_PER_SUIT: u8 = 13;

/// The number of cards in a standard deck.
pub const STANDARD_DECK_LEN: u8 = 52;

/// The color of a suit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Color {
    /// Diamonds and hearts.
    Red,
    /// Clubs and spades.
    Black,
}

/// One of the four French-suited playing-card suits.
///
/// Suit ordering follows the canonical encoding order: `Clubs`, `Diamonds`,
/// `Hearts`, `Spades`. This is not a trump or trick-taking strength order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Suit {
    /// Clubs (black).
    Clubs,
    /// Diamonds (red).
    Diamonds,
    /// Hearts (red).
    Hearts,
    /// Spades (black).
    Spades,
}

impl Suit {
    /// All four suits in canonical order.
    pub const ALL: [Suit; 4] = [Suit::Clubs, Suit::Diamonds, Suit::Hearts, Suit::Spades];

    /// Returns the canonical zero-based index (`Clubs = 0` through `Spades = 3`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            Suit::Clubs => 0,
            Suit::Diamonds => 1,
            Suit::Hearts => 2,
            Suit::Spades => 3,
        }
    }

    /// Converts a canonical index back to a suit, or `None` if it is above 3.
    #[must_use]
    pub const fn from_index(index: u8) -> Option<Self> {
        match index {
            0 => Some(Suit::Clubs),
            1 => Some(Suit::Diamonds),
            2 => Some(Suit::Hearts),
            3 => Some(Suit::Spades),
            _ => None,
        }
    }

    /// Returns the color of the suit.
    #[must_use]
    pub const fn color(self) -> Color {
        match self {
            Suit::Clubs | Suit::Spades => Color::Black,
            Suit::Diamonds | Suit::Hearts => Color::Red,
        }
    }
}

/// A playing-card rank, from two through ace.
///
/// Rank ordering is canonical encoding order (`Two` lowest, `Ace` highest)
/// and does not encode poker straights or other game-specific rank rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Rank {
    /// Two.
    Two,
    /// Three.
    Three,
    /// Four.
    Four,
    /// Five.
    Five,
    /// Six.
    Six,
    /// Seven.
    Seven,
    /// Eight.
    Eight,
    /// Nine.
    Nine,
    /// Ten.
    Ten,
    /// Jack.
    Jack,
    /// Queen.
    Queen,
    /// King.
    King,
    /// Ace.
    Ace,
}

impl Rank {
    /// All thirteen ranks in canonical order, from two through ace.
    pub const ALL: [Rank; 13] = [
        Rank::Two,
        Rank::Three,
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
    ];

    /// Returns the canonical zero-based index (`Two = 0`, ..., `Ace = 12`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            Rank::Two => 0,
            Rank::Three => 1,
            Rank::Four => 2,
            Rank::Five => 3,
            Rank::Six => 4,
            Rank::Seven => 5,
            Rank::Eight => 6,
            Rank::Nine => 7,
            Rank::Ten => 8,
            Rank::Jack => 9,
            Rank::Queen => 10,
            Rank::King => 11,
            Rank::Ace => 12,
        }
    }

    /// Converts a canonical index back to a rank, or `None` if it is above 12.
    #[must_use]
    pub const fn from_index(index: u8) -> Option<Self> {
        match index {
            0 => Some(Rank::Two),
            1 => Some(Rank::Three),
            2 => Some(Rank::Four),
            3 => Some(Rank::Five),
            4 => Some(Rank::Six),
            5 => Some(Rank::Seven),
            6 => Some(Rank::Eight),
            7 => Some(Rank::Nine),
            8 => Some(Rank::Ten),
            9 => Some(Rank::Jack),
            10 => Some(Rank::Queen),
            11 => Some(Rank::King),
            12 => Some(Rank::Ace),
            _ => None,
        }
    }
}

/// A compact playing card with canonical index `suit * 13 + rank`.
///
/// The inner byte is always in `0..52`; invalid values cannot be constructed.
/// Ordering is canonical encoding order only (see the crate docs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Card(u8);

impl Card {
    /// Creates a card from a rank and a suit.
    #[must_use]
    pub const fn new(rank: Rank, suit: Suit) -> Self {
        Card(suit.index() * RANKS_PER_SUIT + rank.index())
    }

    /// Creates a card from its canonical index, or `None` if `index >= 52`.
    #[must_use]
    pub const fn from_index(index: u8) -> Option<Self> {
        if index < STANDARD_DECK_LEN {
            Some(Card(index))
        } else {
            None
        }
    }

    /// Returns the canonical index in `0..52`.
    #[must_use]
    pub const fn index(self) -> u8 {
        self.0
    }

    /// Returns the card's rank.
    #[must_use]
    pub const fn rank(self) -> Rank {
        match self.0 % RANKS_PER_SUIT {
            0 => Rank::Two,
            1 => Rank::Three,
            2 => Rank::Four,
            3 => Rank::Five,
            4 => Rank::Six,
            5 => Rank::Seven,
            6 => Rank::Eight,
            7 => Rank::Nine,
            8 => Rank::Ten,
            9 => Rank::Jack,
            10 => Rank::Queen,
            11 => Rank::King,
            _ => Rank::Ace,
        }
    }

    /// Returns the card's suit.
    #[must_use]
    pub const fn suit(self) -> Suit {
        match self.0 / RANKS_PER_SUIT {
            0 => Suit::Clubs,
            1 => Suit::Diamonds,
            2 => Suit::Hearts,
            _ => Suit::Spades,
        }
    }

    /// Returns the card's color.
    #[must_use]
    pub const fn color(self) -> Color {
        self.suit().color()
    }
}

impl fmt::Display for Card {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rank = match self.rank() {
            Rank::Two => '2',
            Rank::Three => '3',
            Rank::Four => '4',
            Rank::Five => '5',
            Rank::Six => '6',
            Rank::Seven => '7',
            Rank::Eight => '8',
            Rank::Nine => '9',
            Rank::Ten => 'T',
            Rank::Jack => 'J',
            Rank::Queen => 'Q',
            Rank::King => 'K',
            Rank::Ace => 'A',
        };
        let suit = match self.suit() {
            Suit::Clubs => 'C',
            Suit::Diamonds => 'D',
            Suit::Hearts => 'H',
            Suit::Spades => 'S',
        };
        write!(f, "{rank}{suit}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn suit_index_round_trip() {
        assert_eq!(Suit::ALL.len(), 4);
        for (i, suit) in Suit::ALL.into_iter().enumerate() {
            assert_eq!(suit.index(), i as u8);
            assert_eq!(Suit::from_index(i as u8), Some(suit));
        }
        assert_eq!(Suit::from_index(4), None);
        assert_eq!(Suit::from_index(u8::MAX), None);
    }

    #[test]
    fn suit_colors() {
        assert_eq!(Suit::Clubs.color(), Color::Black);
        assert_eq!(Suit::Spades.color(), Color::Black);
        assert_eq!(Suit::Diamonds.color(), Color::Red);
        assert_eq!(Suit::Hearts.color(), Color::Red);
    }

    #[test]
    fn rank_index_round_trip() {
        assert_eq!(Rank::ALL.len(), 13);
        for (i, rank) in Rank::ALL.into_iter().enumerate() {
            assert_eq!(rank.index(), i as u8);
            assert_eq!(Rank::from_index(i as u8), Some(rank));
        }
        assert_eq!(Rank::Two.index(), 0);
        assert_eq!(Rank::Nine.index(), 7);
        assert_eq!(Rank::Ten.index(), 8);
        assert_eq!(Rank::Ace.index(), 12);
        assert_eq!(Rank::from_index(13), None);
        assert_eq!(Rank::from_index(u8::MAX), None);
    }

    #[test]
    fn card_encoding_is_suit_times_thirteen_plus_rank() {
        assert_eq!(Card::new(Rank::Two, Suit::Clubs).index(), 0);
        assert_eq!(Card::new(Rank::Ace, Suit::Clubs).index(), 12);
        assert_eq!(Card::new(Rank::Two, Suit::Diamonds).index(), 13);
        assert_eq!(Card::new(Rank::Nine, Suit::Spades).index(), 3 * 13 + 7);
        assert_eq!(Card::new(Rank::Ace, Suit::Spades).index(), 51);
        assert_eq!(
            Card::new(Rank::Ace, Suit::Spades),
            Card::from_index(51).unwrap()
        );
        assert_eq!(Card::from_index(52), None);
    }

    #[test]
    fn every_card_round_trips() {
        let mut seen = HashSet::new();
        for suit in Suit::ALL {
            for rank in Rank::ALL {
                let card = Card::new(rank, suit);
                assert_eq!(card.rank(), rank);
                assert_eq!(card.suit(), suit);
                assert_eq!(card.color(), suit.color());
                assert_eq!(Card::from_index(card.index()), Some(card));
                assert_eq!(
                    Card::from_index(card.index()).unwrap().index(),
                    card.index()
                );
                assert!(seen.insert(card.index()));
            }
        }
        assert_eq!(seen.len(), 52);
    }

    #[test]
    fn card_ordering_is_canonical_encoding_order() {
        let two_clubs = Card::new(Rank::Two, Suit::Clubs);
        let ace_clubs = Card::new(Rank::Ace, Suit::Clubs);
        let two_diamonds = Card::new(Rank::Two, Suit::Diamonds);
        let ace_spades = Card::new(Rank::Ace, Suit::Spades);
        assert!(two_clubs < ace_clubs);
        assert!(ace_clubs < two_diamonds);
        assert!(two_diamonds < ace_spades);

        let mut cards = [
            Card::new(Rank::Ace, Suit::Spades),
            Card::new(Rank::Two, Suit::Clubs),
            Card::new(Rank::King, Suit::Hearts),
        ];
        cards.sort();
        let indices: Vec<u8> = cards.iter().map(|card| card.index()).collect();
        assert_eq!(indices, vec![0, 37, 51]);
    }

    #[test]
    fn display_uses_compact_notation() {
        assert_eq!(Card::new(Rank::Two, Suit::Clubs).to_string(), "2C");
        assert_eq!(Card::new(Rank::Ten, Suit::Diamonds).to_string(), "TD");
        assert_eq!(Card::new(Rank::Jack, Suit::Hearts).to_string(), "JH");
        assert_eq!(Card::new(Rank::Ace, Suit::Spades).to_string(), "AS");
    }
}
