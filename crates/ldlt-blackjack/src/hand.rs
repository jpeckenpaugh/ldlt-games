//! Hand totals, soft/hard ace handling, and fixed-capacity player/dealer hands.

use core::fmt;

use ldlt_cards::{Card, Rank, Suit};

/// Maximum number of cards stored in one [`Hand`].
///
/// A Blackjack hand resolves long before this bound: with aces worth at least
/// one, a non-bust player hand holds at most 21 cards and a bust adds one
/// more, while the dealer stops once the total reaches 17. The capacity is
/// deliberately larger than any reachable hand.
pub const MAX_HAND_CARDS: usize = 32;

const PLACEHOLDER_CARD: Card = Card::new(Rank::Two, Suit::Clubs);

/// The evaluated total of a Blackjack hand.
///
/// `total` is the highest total not over 21 when one exists, otherwise the
/// hard total (all aces counted as 1). `soft` is `true` exactly when an ace is
/// still being counted as 11 and the total is not a bust.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HandValue {
    /// Best total not over 21, or the hard total when the hand busts.
    pub total: u16,
    /// Whether an ace is counted as 11 in `total`.
    pub soft: bool,
}

impl HandValue {
    /// Creates a hand value from a total and softness flag.
    #[must_use]
    pub const fn new(total: u16, soft: bool) -> Self {
        Self { total, soft }
    }

    /// Returns `true` when the total exceeds 21.
    #[must_use]
    pub const fn is_bust(self) -> bool {
        self.total > 21
    }

    /// Returns `true` when the total is exactly 21.
    #[must_use]
    pub const fn is_21(self) -> bool {
        self.total == 21
    }

    /// Returns `true` when an ace is counted as 11.
    #[must_use]
    pub const fn is_soft(self) -> bool {
        self.soft
    }
}

/// Returns the hard value of a card: ace is 1, faces are 10, others are pips.
///
/// [`hand_value`] promotes one ace to 11 when that keeps the total at or
/// below 21.
#[must_use]
pub const fn card_value(card: Card) -> u8 {
    match card.rank() {
        Rank::Two => 2,
        Rank::Three => 3,
        Rank::Four => 4,
        Rank::Five => 5,
        Rank::Six => 6,
        Rank::Seven => 7,
        Rank::Eight => 8,
        Rank::Nine => 9,
        Rank::Ten | Rank::Jack | Rank::Queen | Rank::King => 10,
        Rank::Ace => 1,
    }
}

/// Evaluates a slice of cards as a Blackjack hand.
///
/// Aces start at 1. If at least one ace is present and adding 10 keeps the
/// total at or below 21, one ace is counted as 11 and the result is soft.
/// Multiple aces are handled naturally because at most one ace can count as
/// 11 without busting. For example, `A, A, 9` is soft 21, `A, A, 9, 5` is hard
/// 16, and `A, A, A, 8` is soft 21.
#[must_use]
pub fn hand_value(cards: &[Card]) -> HandValue {
    let mut total: u16 = 0;
    let mut aces: u16 = 0;
    for &card in cards {
        if card.rank() == Rank::Ace {
            aces += 1;
        }
        total += u16::from(card_value(card));
    }
    if aces > 0 && total + 10 <= 21 {
        HandValue::new(total + 10, true)
    } else {
        HandValue::new(total, false)
    }
}

/// A fixed-capacity hand of cards plus its double-down marker.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Hand {
    cards: [Card; MAX_HAND_CARDS],
    len: u8,
    doubled: bool,
}

impl fmt::Debug for Hand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Hand")
            .field("cards", &self.cards())
            .field("doubled", &self.doubled)
            .finish()
    }
}

impl Hand {
    /// Returns an empty hand.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            cards: [PLACEHOLDER_CARD; MAX_HAND_CARDS],
            len: 0,
            doubled: false,
        }
    }

    /// Builds a hand from cards in deal order, or `None` if there are more
    /// than [`MAX_HAND_CARDS`] cards.
    #[must_use]
    pub fn from_cards(cards: &[Card]) -> Option<Self> {
        if cards.len() > MAX_HAND_CARDS {
            return None;
        }
        let mut hand = Self::empty();
        for &card in cards {
            hand.push(card);
        }
        Some(hand)
    }

    /// Returns the cards in deal order.
    #[must_use]
    pub fn cards(&self) -> &[Card] {
        &self.cards[..self.len as usize]
    }

    /// Returns the number of cards in the hand.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when the hand has no cards.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Evaluates the hand's current total and softness.
    #[must_use]
    pub fn value(&self) -> HandValue {
        hand_value(self.cards())
    }

    /// Returns `true` for a two-card 21 (a natural blackjack).
    ///
    /// A 21 made with three or more cards is not a natural.
    #[must_use]
    pub fn is_blackjack(&self) -> bool {
        self.len == 2 && self.value().is_21()
    }

    /// Returns `true` when the hand total exceeds 21.
    #[must_use]
    pub fn is_bust(&self) -> bool {
        self.value().is_bust()
    }

    /// Returns `true` when the hand was doubled down.
    #[must_use]
    pub const fn is_doubled(&self) -> bool {
        self.doubled
    }

    pub(crate) fn push(&mut self, card: Card) {
        let len = self.len as usize;
        if len < MAX_HAND_CARDS {
            self.cards[len] = card;
            self.len += 1;
        }
    }

    pub(crate) fn mark_doubled(&mut self) {
        self.doubled = true;
    }
}

impl Default for Hand {
    fn default() -> Self {
        Self::empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn card(rank: Rank, suit: Suit) -> Card {
        Card::new(rank, suit)
    }

    fn cards(spec: &[(Rank, Suit)]) -> Vec<Card> {
        spec.iter().map(|&(rank, suit)| card(rank, suit)).collect()
    }

    #[test]
    fn card_values_are_blackjack_values() {
        assert_eq!(card_value(card(Rank::Two, Suit::Clubs)), 2);
        assert_eq!(card_value(card(Rank::Ten, Suit::Diamonds)), 10);
        assert_eq!(card_value(card(Rank::Jack, Suit::Hearts)), 10);
        assert_eq!(card_value(card(Rank::Queen, Suit::Spades)), 10);
        assert_eq!(card_value(card(Rank::King, Suit::Clubs)), 10);
        assert_eq!(card_value(card(Rank::Ace, Suit::Diamonds)), 1);
    }

    #[test]
    fn hard_and_soft_totals() {
        use Rank::*;
        use Suit::*;

        assert_eq!(hand_value(&[]), HandValue::new(0, false));
        assert_eq!(
            hand_value(&cards(&[(Ten, Clubs), (Seven, Hearts)])),
            HandValue::new(17, false)
        );
        assert_eq!(
            hand_value(&cards(&[(Ace, Clubs), (Six, Hearts)])),
            HandValue::new(17, true)
        );
        assert_eq!(
            hand_value(&cards(&[(Ace, Clubs), (Six, Hearts), (Ten, Spades)])),
            HandValue::new(17, false)
        );
        assert_eq!(
            hand_value(&cards(&[(Ace, Clubs), (King, Spades)])),
            HandValue::new(21, true)
        );
        assert_eq!(
            hand_value(&cards(&[(Ace, Clubs), (Ace, Hearts)])),
            HandValue::new(12, true)
        );
        assert_eq!(
            hand_value(&cards(&[(Ace, Clubs), (Five, Hearts), (Five, Spades)])),
            HandValue::new(21, true)
        );
        assert_eq!(
            hand_value(&cards(&[
                (Ace, Clubs),
                (Five, Hearts),
                (Five, Spades),
                (King, Diamonds)
            ])),
            HandValue::new(21, false)
        );
        assert_eq!(
            hand_value(&cards(&[(Ten, Clubs), (Ten, Hearts), (Two, Spades)])),
            HandValue::new(22, false)
        );
    }

    #[test]
    fn multi_ace_edge_cases() {
        use Rank::*;
        use Suit::*;

        // Two aces are 12 soft, never 22 bust.
        assert_eq!(
            hand_value(&cards(&[(Ace, Clubs), (Ace, Hearts)])),
            HandValue::new(12, true)
        );
        // A, A, 9 = 11 + 1 + 9 = 21 soft.
        assert_eq!(
            hand_value(&cards(&[(Ace, Clubs), (Ace, Hearts), (Nine, Spades)])),
            HandValue::new(21, true)
        );
        // A, A, 9, 5 = 1 + 1 + 9 + 5 = 16 hard.
        assert_eq!(
            hand_value(&cards(&[
                (Ace, Clubs),
                (Ace, Hearts),
                (Nine, Spades),
                (Five, Diamonds)
            ])),
            HandValue::new(16, false)
        );
        // A, A, A, 8 = 1 + 1 + 1 + 8 + 10 = 21 soft.
        assert_eq!(
            hand_value(&cards(&[
                (Ace, Clubs),
                (Ace, Hearts),
                (Ace, Spades),
                (Eight, Diamonds)
            ])),
            HandValue::new(21, true)
        );
        // A, A, A, A, 10 = 14 hard.
        assert_eq!(
            hand_value(&cards(&[
                (Ace, Clubs),
                (Ace, Hearts),
                (Ace, Spades),
                (Ace, Diamonds),
                (Ten, Clubs)
            ])),
            HandValue::new(14, false)
        );
        // A, A, A, A, 7 = 11 + 1 + 1 + 1 + 7 = 21 soft? 1+1+1+1+7=11, +10=21.
        assert_eq!(
            hand_value(&cards(&[
                (Ace, Clubs),
                (Ace, Hearts),
                (Ace, Spades),
                (Ace, Diamonds),
                (Seven, Clubs)
            ])),
            HandValue::new(21, true)
        );
        // A, A, A, A, 8 = 12 hard (4 + 8 = 12; +10 = 22 > 21).
        assert_eq!(
            hand_value(&cards(&[
                (Ace, Clubs),
                (Ace, Hearts),
                (Ace, Spades),
                (Ace, Diamonds),
                (Eight, Clubs)
            ])),
            HandValue::new(12, false)
        );
    }

    #[test]
    fn hand_blackjack_and_bust_markers() {
        use Rank::*;
        use Suit::*;

        let natural = Hand::from_cards(&cards(&[(Ace, Spades), (King, Hearts)])).unwrap();
        assert!(natural.is_blackjack());
        assert_eq!(natural.value(), HandValue::new(21, true));
        assert!(!natural.is_bust());

        let three_card_21 =
            Hand::from_cards(&cards(&[(Ten, Spades), (Six, Hearts), (Five, Clubs)])).unwrap();
        assert!(!three_card_21.is_blackjack());
        assert_eq!(three_card_21.value().total, 21);
        assert!(three_card_21.value().is_21());

        let bust = Hand::from_cards(&cards(&[(Ten, Spades), (Six, Hearts), (Six, Clubs)])).unwrap();
        assert!(bust.is_bust());
        assert!(!bust.is_blackjack());

        let empty = Hand::empty();
        assert!(empty.is_empty());
        assert_eq!(empty.len(), 0);
        assert_eq!(empty, Hand::default());
        assert!(!empty.is_doubled());
    }

    #[test]
    fn hand_capacity_is_enforced() {
        let many = vec![card(Rank::Ace, Suit::Clubs); MAX_HAND_CARDS + 1];
        assert_eq!(Hand::from_cards(&many), None);
        let exact = vec![card(Rank::Two, Suit::Clubs); MAX_HAND_CARDS];
        let hand = Hand::from_cards(&exact).unwrap();
        assert_eq!(hand.len(), MAX_HAND_CARDS);
    }

    #[test]
    fn doubled_flag_round_trips() {
        use Rank::*;
        use Suit::*;
        let mut hand = Hand::from_cards(&cards(&[(Five, Clubs), (Six, Hearts)])).unwrap();
        let before = hand;
        hand.mark_doubled();
        assert!(hand.is_doubled());
        assert_ne!(hand, before);
        assert_eq!(hand.cards(), before.cards());
    }
}
