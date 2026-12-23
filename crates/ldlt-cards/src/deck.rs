//! Fixed-capacity decks and deterministic Fisher–Yates shuffling.

use core::fmt;

use ldlt_rng::SplitMix64;

use crate::{Card, Rank, Suit};

/// The maximum number of cards a [`Deck`] can hold.
pub const DECK_CAPACITY: usize = 52;

/// The card used to initialize unused deck slots.
const PLACEHOLDER_CARD: Card = Card::new(Rank::Two, Suit::Clubs);

/// Errors from [`Deck::from_cards`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeckError {
    /// The input slice had more than [`DECK_CAPACITY`] cards.
    TooManyCards {
        /// The number of cards supplied.
        count: usize,
    },
    /// The input slice contained the same card more than once.
    DuplicateCard(Card),
}

impl fmt::Display for DeckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeckError::TooManyCards { count } => {
                write!(f, "deck holds at most {DECK_CAPACITY} cards, got {count}")
            }
            DeckError::DuplicateCard(card) => write!(f, "duplicate card {card}"),
        }
    }
}

/// Shuffles a slice of cards in place with deterministic Fisher–Yates.
///
/// The exact loop is:
///
/// ```text
/// for i in (1..cards.len()).rev() {
///     let j = rng.next_bounded((i as u64) + 1) as usize;
///     cards.swap(i, j);
/// }
/// ```
///
/// For each index `i` from `len - 1` down to `1`, one bounded draw in
/// `0..=i` selects the swap partner. Slices of length 0 or 1 consume no draws.
pub fn shuffle(cards: &mut [Card], rng: &mut SplitMix64) {
    for i in (1..cards.len()).rev() {
        let j = rng.next_bounded((i as u64) + 1) as usize;
        cards.swap(i, j);
    }
}

/// A fixed-capacity deck of up to 52 distinct cards.
///
/// Live cards occupy the prefix returned by [`cards`](Self::cards), ordered
/// from bottom to top. [`draw`](Self::draw) takes the last card of that slice,
/// i.e. the top/end card.
///
/// `Deck` never allocates. Its capacity is always [`DECK_CAPACITY`] (52).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deck {
    cards: [Card; DECK_CAPACITY],
    len: u8,
}

impl Deck {
    /// Returns an empty deck.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            cards: [PLACEHOLDER_CARD; DECK_CAPACITY],
            len: 0,
        }
    }

    /// Returns a standard 52-card deck in ascending canonical card index
    /// order: all clubs two through ace, then diamonds, hearts, and spades.
    ///
    /// The top/end card before shuffling is the ace of spades.
    #[must_use]
    pub fn standard() -> Self {
        let mut deck = Self::empty();
        for suit in Suit::ALL {
            for rank in Rank::ALL {
                deck.push_unchecked(Card::new(rank, suit));
            }
        }
        deck
    }

    /// Returns a 24-card euchre deck with ranks nine, ten, jack, queen, king,
    /// and ace in every suit.
    ///
    /// Cards are in ascending canonical card index order: for each suit
    /// (clubs, diamonds, hearts, spades) in order nine through ace.
    #[must_use]
    pub fn euchre() -> Self {
        let euchre_ranks = [
            Rank::Nine,
            Rank::Ten,
            Rank::Jack,
            Rank::Queen,
            Rank::King,
            Rank::Ace,
        ];
        let mut deck = Self::empty();
        for suit in Suit::ALL {
            for rank in euchre_ranks {
                deck.push_unchecked(Card::new(rank, suit));
            }
        }
        deck
    }

    /// Builds a deck from distinct cards, preserving their order.
    ///
    /// The first card is the bottom of the deck and the last card is the top,
    /// so [`draw`](Self::draw) returns the supplied cards in reverse order.
    ///
    /// # Errors
    ///
    /// Returns [`DeckError::TooManyCards`] if `cards.len() > 52` and
    /// [`DeckError::DuplicateCard`] if a card appears more than once.
    pub fn from_cards(cards: &[Card]) -> Result<Self, DeckError> {
        if cards.len() > DECK_CAPACITY {
            return Err(DeckError::TooManyCards { count: cards.len() });
        }
        let mut deck = Self::empty();
        for &card in cards {
            if deck.contains(card) {
                return Err(DeckError::DuplicateCard(card));
            }
            deck.push_unchecked(card);
        }
        Ok(deck)
    }

    /// Returns the number of cards remaining in the deck.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` if the deck has no cards.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` if the deck holds 52 cards.
    #[must_use]
    pub fn is_full(&self) -> bool {
        self.len as usize == DECK_CAPACITY
    }

    /// Returns the remaining cards from bottom to top.
    ///
    /// The top/end card is the last element of the slice.
    #[must_use]
    pub fn cards(&self) -> &[Card] {
        &self.cards[..self.len as usize]
    }

    /// Returns the remaining cards from bottom to top.
    ///
    /// This is an alias for [`cards`](Self::cards).
    #[must_use]
    pub fn remaining(&self) -> &[Card] {
        self.cards()
    }

    /// Returns `true` if the deck still contains `card`.
    #[must_use]
    pub fn contains(&self, card: Card) -> bool {
        self.cards().contains(&card)
    }

    /// Removes and returns the top/end card, or `None` if the deck is empty.
    pub fn draw(&mut self) -> Option<Card> {
        if self.len == 0 {
            return None;
        }
        let index = self.len as usize - 1;
        let card = self.cards[index];
        self.cards[index] = PLACEHOLDER_CARD;
        self.len -= 1;
        Some(card)
    }

    /// Removes the first remaining occurrence of `card`, preserving the order
    /// of the other cards.
    ///
    /// Returns `true` if the card was found and removed.
    pub fn remove(&mut self, card: Card) -> bool {
        let len = self.len as usize;
        let Some(index) = self.cards()[..len].iter().position(|&c| c == card) else {
            return false;
        };
        self.cards.copy_within(index + 1..len, index);
        self.cards[len - 1] = PLACEHOLDER_CARD;
        self.len -= 1;
        true
    }

    /// Shuffles the remaining cards in place with Fisher–Yates.
    ///
    /// Uses [`shuffle`] on the live card slice, so only cards still in the
    /// deck participate and the draw count is `max(0, len - 1)`.
    pub fn shuffle(&mut self, rng: &mut SplitMix64) {
        let len = self.len as usize;
        shuffle(&mut self.cards[..len], rng);
    }

    fn push_unchecked(&mut self, card: Card) {
        debug_assert!((self.len as usize) < DECK_CAPACITY);
        self.cards[self.len as usize] = card;
        self.len += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::CardSet;

    fn indices(cards: &[Card]) -> Vec<u8> {
        cards.iter().map(|card| card.index()).collect()
    }

    #[test]
    fn empty_deck() {
        let mut deck = Deck::empty();
        assert_eq!(deck.len(), 0);
        assert!(deck.is_empty());
        assert!(!deck.is_full());
        assert!(deck.cards().is_empty());
        assert!(deck.remaining().is_empty());
        assert_eq!(deck.draw(), None);
        assert!(!deck.remove(Card::new(Rank::Ace, Suit::Spades)));
    }

    #[test]
    fn standard_deck_has_all_52_cards_in_canonical_order() {
        let deck = Deck::standard();
        assert_eq!(deck.len(), 52);
        assert!(!deck.is_empty());
        assert!(deck.is_full());
        assert_eq!(deck.cards().len(), 52);
        assert_eq!(deck.remaining().len(), 52);

        let expected: Vec<u8> = (0..52).collect();
        assert_eq!(indices(deck.cards()), expected);
        assert_eq!(
            deck.cards().last(),
            Some(&Card::new(Rank::Ace, Suit::Spades))
        );

        let mut seen = CardSet::empty();
        for &card in deck.cards() {
            assert!(seen.insert(card), "duplicate card {card}");
        }
        assert_eq!(seen, CardSet::full());
    }

    #[test]
    fn euchre_deck_has_24_cards_with_nine_through_ace() {
        let deck = Deck::euchre();
        assert_eq!(deck.len(), 24);
        assert!(!deck.is_full());

        let expected: Vec<u8> = [0u8, 1, 2, 3]
            .into_iter()
            .flat_map(|suit| (7u8..=12).map(move |rank| suit * 13 + rank))
            .collect();
        assert_eq!(indices(deck.cards()), expected);

        for &card in deck.cards() {
            assert!(card.rank() >= Rank::Nine);
            assert_eq!(Card::new(card.rank(), card.suit()), card);
        }

        let nine_clubs = Card::new(Rank::Nine, Suit::Clubs);
        let eight_clubs = Card::new(Rank::Eight, Suit::Clubs);
        let ten_clubs = Card::new(Rank::Ten, Suit::Clubs);
        assert!(!deck.contains(eight_clubs));
        assert!(deck.contains(nine_clubs));
        assert!(deck.contains(ten_clubs));
    }

    #[test]
    fn draw_takes_top_and_end() {
        let mut deck = Deck::standard();
        assert_eq!(deck.draw(), Some(Card::new(Rank::Ace, Suit::Spades)));
        assert_eq!(deck.draw(), Some(Card::new(Rank::King, Suit::Spades)));
        assert_eq!(deck.len(), 50);
        assert!(!deck.contains(Card::new(Rank::Ace, Suit::Spades)));
        assert!(deck.contains(Card::new(Rank::Ace, Suit::Hearts)));

        while deck.draw().is_some() {}
        assert!(deck.is_empty());
        assert_eq!(deck.draw(), None);

        // Drawing the whole deck yields canonical order in reverse.
        let mut fresh = Deck::standard();
        let mut drawn = Vec::new();
        while let Some(card) = fresh.draw() {
            drawn.push(card.index());
        }
        assert_eq!(drawn, (0..52).rev().collect::<Vec<u8>>());
    }

    #[test]
    fn remove_preserves_order_of_remaining_cards() {
        let mut deck = Deck::standard();
        let seven_diamonds = Card::new(Rank::Seven, Suit::Diamonds);
        let index = seven_diamonds.index();
        assert!(deck.remove(seven_diamonds));
        assert!(!deck.remove(seven_diamonds));
        assert_eq!(deck.len(), 51);
        assert!(!deck.contains(seven_diamonds));
        assert!(deck.cards().windows(2).all(|pair| pair[0] < pair[1]));
        assert!(!deck.cards().iter().any(|&card| card.index() == index));

        let three_hearts = Card::new(Rank::Three, Suit::Hearts);
        let mut small = Deck::from_cards(&[
            Card::new(Rank::Two, Suit::Clubs),
            three_hearts,
            Card::new(Rank::Four, Suit::Clubs),
        ])
        .unwrap();
        assert!(small.remove(three_hearts));
        assert_eq!(
            indices(small.cards()),
            vec![
                Card::new(Rank::Two, Suit::Clubs).index(),
                Card::new(Rank::Four, Suit::Clubs).index(),
            ]
        );
    }

    #[test]
    fn from_cards_preserves_order_and_rejects_errors() {
        let cards = [
            Card::new(Rank::Ace, Suit::Spades),
            Card::new(Rank::Two, Suit::Clubs),
            Card::new(Rank::King, Suit::Hearts),
        ];
        let mut deck = Deck::from_cards(&cards).unwrap();
        assert_eq!(deck.cards(), &cards);
        assert_eq!(deck.draw(), Some(cards[2]));
        assert_eq!(deck.draw(), Some(cards[1]));
        assert_eq!(deck.draw(), Some(cards[0]));

        let duplicate = [cards[0], cards[1], cards[0]];
        assert_eq!(
            Deck::from_cards(&duplicate),
            Err(DeckError::DuplicateCard(cards[0]))
        );

        let too_many = [cards[0]; 53];
        assert_eq!(
            Deck::from_cards(&too_many),
            Err(DeckError::TooManyCards { count: 53 })
        );

        let mut all = [cards[0]; 52];
        for (index, slot) in all.iter_mut().enumerate() {
            *slot = Card::from_index(index as u8).unwrap();
        }
        assert_eq!(Deck::from_cards(&all).unwrap().len(), 52);

        assert!(DeckError::TooManyCards { count: 53 }
            .to_string()
            .contains("52"));
        assert!(DeckError::DuplicateCard(cards[0])
            .to_string()
            .contains("AS"));
    }

    #[test]
    fn shuffle_preserves_permutation_and_draws_expected_count() {
        let mut deck = Deck::standard();
        let mut rng = SplitMix64::new(7);
        deck.shuffle(&mut rng);
        assert_eq!(deck.len(), 52);
        let mut seen = CardSet::empty();
        for &card in deck.cards() {
            assert!(seen.insert(card));
        }
        assert_eq!(seen, CardSet::full());

        // 51 draws for a 52-card shuffle.
        let mut check = SplitMix64::new(7);
        for i in (1..52u64).rev() {
            let _ = check.next_bounded(i + 1);
        }
        assert_eq!(rng, check);

        // Shuffling an empty or one-card deck consumes no draws.
        let mut empty = Deck::empty();
        let before = rng;
        empty.shuffle(&mut rng);
        assert_eq!(rng, before);
        assert!(empty.is_empty());

        let mut single = Deck::from_cards(&[Card::new(Rank::Five, Suit::Clubs)]).unwrap();
        single.shuffle(&mut rng);
        assert_eq!(rng, before);
        assert_eq!(single.cards(), &[Card::new(Rank::Five, Suit::Clubs)]);
    }

    #[test]
    fn shuffle_matches_golden_standard_seed_zero() {
        let mut deck = Deck::standard();
        let mut rng = SplitMix64::new(0);
        deck.shuffle(&mut rng);
        assert_eq!(
            indices(&deck.cards()[..8]),
            vec![46, 36, 8, 40, 14, 24, 44, 9]
        );
        assert_eq!(
            indices(&deck.cards()[44..]),
            vec![51, 3, 32, 43, 18, 29, 12, 35]
        );
        assert_eq!(rng.state(), 0x850D_3FF4_5BD6_B82F);

        let mut draws = Vec::new();
        for _ in 0..5 {
            draws.push(deck.draw().unwrap().index());
        }
        assert_eq!(draws, vec![35, 12, 29, 18, 43]);
    }

    #[test]
    fn shuffle_matches_golden_standard_seed_42() {
        let mut deck = Deck::standard();
        let mut rng = SplitMix64::new(42);
        deck.shuffle(&mut rng);
        assert_eq!(
            indices(&deck.cards()[..8]),
            vec![6, 28, 12, 39, 40, 0, 26, 25]
        );
        assert_eq!(
            indices(&deck.cards()[44..]),
            vec![23, 11, 2, 34, 37, 8, 10, 9]
        );
        assert_eq!(rng.state(), 0x850D_3FF4_5BD6_B859);
    }

    #[test]
    fn shuffle_matches_golden_euchre_seed_42() {
        let mut deck = Deck::euchre();
        let mut rng = SplitMix64::new(42);
        deck.shuffle(&mut rng);
        assert_eq!(
            indices(&deck.cards()[..8]),
            vec![48, 22, 38, 7, 21, 46, 37, 51]
        );
        assert_eq!(
            indices(&deck.cards()[16..]),
            vec![47, 8, 10, 24, 23, 50, 9, 34]
        );
        assert_eq!(rng.state(), 0x36FB_EFAA_6FB1_260D);
    }

    #[test]
    fn same_seed_shuffles_identically() {
        let mut a = Deck::standard();
        let mut b = Deck::standard();
        a.shuffle(&mut SplitMix64::new(0xCAFE));
        b.shuffle(&mut SplitMix64::new(0xCAFE));
        assert_eq!(a, b);

        let mut free_cards: [Card; 52] =
            core::array::from_fn(|i| Card::from_index(i as u8).unwrap());
        let mut c = Deck::standard();
        shuffle(&mut free_cards, &mut SplitMix64::new(0xCAFE));
        c.shuffle(&mut SplitMix64::new(0xCAFE));
        assert_eq!(free_cards, c.cards());
    }
}
