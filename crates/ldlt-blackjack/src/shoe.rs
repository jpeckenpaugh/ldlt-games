//! Fixed-capacity 1-to-8-deck shoe with deterministic Fisher–Yates shuffling.

use core::fmt;

use ldlt_cards::{shuffle, Card, Deck, Rank, Suit};
use ldlt_rng::SplitMix64;

use crate::{MAX_DECKS, MIN_DECKS};

/// Maximum number of cards in a shoe: eight standard decks.
pub const MAX_SHOE_CARDS: usize = 8 * 52;

/// Number of cards in one standard deck.
pub const CARDS_PER_DECK: usize = 52;

const PLACEHOLDER_CARD: Card = Card::new(Rank::Two, Suit::Clubs);

/// A fixed-capacity multi-deck Blackjack shoe.
///
/// Cards are built from `decks` copies of [`Deck::standard`] concatenated in
/// canonical order, then shuffled with [`ldlt_cards::shuffle`] on the live
/// slice. The top of the shoe is the end of [`cards`](Self::cards), so
/// [`draw`](Self::draw) removes the last element.
///
/// ```
/// use ldlt_blackjack::Shoe;
/// use ldlt_rng::SplitMix64;
///
/// let mut rng = SplitMix64::new(0);
/// let mut shoe = Shoe::new(1, &mut rng).unwrap();
/// assert_eq!(shoe.len(), 52);
/// // Matches ldlt-cards' seed-0 shuffled deck.
/// assert_eq!(shoe.draw().unwrap().index(), 35);
/// ```
#[derive(Clone, PartialEq, Eq)]
pub struct Shoe {
    cards: [Card; MAX_SHOE_CARDS],
    len: u16,
    decks: u8,
}

impl fmt::Debug for Shoe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Shoe")
            .field("decks", &self.decks)
            .field("remaining", &self.cards())
            .finish()
    }
}

impl Shoe {
    /// Builds a shuffled shoe from `decks` standard decks (1..=8).
    ///
    /// Returns `None` if `decks` is outside 1..=8. The shuffle consumes draws
    /// from `rng` exactly as [`ldlt_cards::shuffle`] documents.
    #[must_use]
    pub fn new(decks: u8, rng: &mut SplitMix64) -> Option<Self> {
        if !(MIN_DECKS..=MAX_DECKS).contains(&decks) {
            return None;
        }
        let mut shoe = Self {
            cards: [PLACEHOLDER_CARD; MAX_SHOE_CARDS],
            len: 0,
            decks,
        };
        shoe.populate_and_shuffle(rng);
        Some(shoe)
    }

    /// Rebuilds the shoe from all configured decks and shuffles it again.
    ///
    /// The previous remaining-card order is discarded. Draws are consumed
    /// from `rng` exactly as a fresh [`Shoe::new`] of the same deck count.
    pub fn reshuffle(&mut self, rng: &mut SplitMix64) {
        self.populate_and_shuffle(rng);
    }

    fn populate_and_shuffle(&mut self, rng: &mut SplitMix64) {
        let standard = Deck::standard();
        let mut len = 0usize;
        for _ in 0..self.decks {
            for &card in standard.cards() {
                self.cards[len] = card;
                len += 1;
            }
        }
        self.cards[len..].fill(PLACEHOLDER_CARD);
        self.len = len as u16;
        shuffle(&mut self.cards[..len], rng);
    }

    /// Returns the number of decks configured for this shoe.
    #[must_use]
    pub const fn decks(&self) -> u8 {
        self.decks
    }

    /// Returns the total card capacity of this shoe (`decks * 52`).
    #[must_use]
    pub fn total_cards(&self) -> usize {
        usize::from(self.decks) * CARDS_PER_DECK
    }

    /// Returns the number of cards remaining.
    #[must_use]
    pub fn len(&self) -> usize {
        usize::from(self.len)
    }

    /// Returns `true` when the shoe holds no cards.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the remaining cards from bottom to top.
    ///
    /// The top/end card is the last element of the slice.
    #[must_use]
    pub fn cards(&self) -> &[Card] {
        &self.cards[..usize::from(self.len)]
    }

    /// Removes and returns the top/end card, or `None` if the shoe is empty.
    pub fn draw(&mut self) -> Option<Card> {
        let len = usize::from(self.len);
        if len == 0 {
            return None;
        }
        let index = len - 1;
        let card = self.cards[index];
        self.cards[index] = PLACEHOLDER_CARD;
        self.len -= 1;
        Some(card)
    }

    #[cfg(test)]
    pub(crate) fn from_remaining(cards: &[Card], decks: u8) -> Option<Self> {
        if cards.len() > MAX_SHOE_CARDS || !(MIN_DECKS..=MAX_DECKS).contains(&decks) {
            return None;
        }
        let mut shoe = Self {
            cards: [PLACEHOLDER_CARD; MAX_SHOE_CARDS],
            len: 0,
            decks,
        };
        shoe.cards[..cards.len()].copy_from_slice(cards);
        shoe.len = cards.len() as u16;
        Some(shoe)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn indices(cards: &[Card]) -> Vec<u8> {
        cards.iter().map(|card| card.index()).collect()
    }

    #[test]
    fn single_deck_matches_ldlt_cards_shuffle_golden() {
        let mut rng = SplitMix64::new(0);
        let mut shoe = Shoe::new(1, &mut rng).unwrap();
        assert_eq!(shoe.len(), 52);
        assert_eq!(shoe.decks(), 1);
        assert_eq!(shoe.total_cards(), 52);
        assert_eq!(
            &indices(&shoe.cards()[..8]),
            &[46, 36, 8, 40, 14, 24, 44, 9]
        );
        assert_eq!(
            &indices(&shoe.cards()[44..]),
            &[51, 3, 32, 43, 18, 29, 12, 35]
        );
        assert_eq!(rng.state(), 0x850D_3FF4_5BD6_B82F);

        let drawn: Vec<u8> = (0..5).map(|_| shoe.draw().unwrap().index()).collect();
        assert_eq!(drawn, vec![35, 12, 29, 18, 43]);
        assert_eq!(shoe.len(), 47);
    }

    #[test]
    fn multi_deck_shoe_has_repeated_full_decks() {
        let mut rng = SplitMix64::new(0);
        let shoe = Shoe::new(8, &mut rng).unwrap();
        assert_eq!(shoe.len(), MAX_SHOE_CARDS);
        assert_eq!(shoe.total_cards(), 416);
        let mut counts = [0u8; 52];
        for &card in shoe.cards() {
            counts[usize::from(card.index())] += 1;
        }
        assert!(counts.iter().all(|&count| count == 8));

        let mut empty = Shoe::new(2, &mut SplitMix64::new(0)).unwrap();
        while empty.draw().is_some() {}
        assert!(empty.is_empty());
        assert_eq!(empty.draw(), None);
        assert!(empty.cards().is_empty());
    }

    #[test]
    fn invalid_deck_counts_are_rejected() {
        let mut rng = SplitMix64::new(0);
        let before = rng;
        assert!(Shoe::new(0, &mut rng).is_none());
        assert!(Shoe::new(9, &mut rng).is_none());
        assert_eq!(rng, before);
    }

    #[test]
    fn reshuffle_rebuilds_full_shoe_and_matches_fresh_shuffle() {
        let mut rng_a = SplitMix64::new(9);
        let mut shoe = Shoe::new(2, &mut rng_a).unwrap();
        for _ in 0..30 {
            let _ = shoe.draw();
        }
        shoe.reshuffle(&mut rng_a);

        let mut rng_b = SplitMix64::new(9);
        let _first = Shoe::new(2, &mut rng_b).unwrap();
        let fresh_again = Shoe::new(2, &mut rng_b).unwrap();

        assert_eq!(shoe, fresh_again);
        assert_eq!(shoe.len(), 104);
        assert_eq!(rng_a, rng_b);
    }
}
