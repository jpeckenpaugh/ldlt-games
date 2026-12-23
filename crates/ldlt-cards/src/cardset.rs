//! A 52-bit set of cards for hands and remaining-card tracking.

use core::iter::FusedIterator;

use crate::Card;

/// The mask covering all 52 valid card bits.
const FULL_MASK: u64 = (1u64 << 52) - 1;

/// A fixed-size set of up to 52 distinct cards.
///
/// Bit `card.index()` is set when the card is present. Bits above bit 51 are
/// always zero, so `CardSet` has exactly `2^52` valid values. All operations
/// are allocation-free and `O(1)` except iteration, which visits one card per
/// set bit.
///
/// ```
/// use ldlt_cards::{Card, CardSet, Rank, Suit};
///
/// let ace = Card::new(Rank::Ace, Suit::Spades);
/// let mut hand = CardSet::empty();
/// assert!(hand.insert(ace));
/// assert!(hand.contains(ace));
/// assert_eq!(hand.len(), 1);
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CardSet(u64);

impl CardSet {
    /// The empty set.
    pub const EMPTY: Self = Self(0);

    /// The set of all 52 cards.
    pub const FULL: Self = Self(FULL_MASK);

    /// Returns the empty set.
    #[must_use]
    pub const fn empty() -> Self {
        Self::EMPTY
    }

    /// Returns the set of all 52 cards.
    #[must_use]
    pub const fn full() -> Self {
        Self::FULL
    }

    /// Returns the empty set.
    ///
    /// `new` is an alias for [`empty`](Self::empty), matching `Default`.
    #[must_use]
    pub const fn new() -> Self {
        Self::EMPTY
    }

    /// Builds a set from raw bits.
    ///
    /// Bits 0 through 51 map to [`Card::from_index`] indices 0 through 51.
    /// Higher bits are ignored.
    #[must_use]
    pub const fn from_bits(bits: u64) -> Self {
        Self(bits & FULL_MASK)
    }

    /// Returns the raw 52-bit mask.
    #[must_use]
    pub const fn bits(self) -> u64 {
        self.0
    }

    /// Inserts a card, returning `true` if it was not already present.
    pub fn insert(&mut self, card: Card) -> bool {
        let mask = 1u64 << card.index();
        let inserted = self.0 & mask == 0;
        self.0 |= mask;
        inserted
    }

    /// Removes a card, returning `true` if it was present.
    pub fn remove(&mut self, card: Card) -> bool {
        let mask = 1u64 << card.index();
        let removed = self.0 & mask != 0;
        self.0 &= !mask;
        removed
    }

    /// Returns `true` if the card is in the set.
    #[must_use]
    pub const fn contains(self, card: Card) -> bool {
        self.0 & (1u64 << card.index()) != 0
    }

    /// Returns the number of cards in the set.
    #[must_use]
    pub const fn len(self) -> usize {
        self.0.count_ones() as usize
    }

    /// Returns `true` if the set contains no cards.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` if the set contains all 52 cards.
    #[must_use]
    pub const fn is_full(self) -> bool {
        self.0 == FULL_MASK
    }

    /// Returns the union of two sets.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns the intersection of two sets.
    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Returns the cards in `self` that are not in `other`.
    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Returns the complement within the 52-card deck.
    #[must_use]
    pub const fn complement(self) -> Self {
        Self(!self.0 & FULL_MASK)
    }

    /// Returns an iterator over the cards in ascending canonical index order.
    #[must_use]
    pub const fn iter(self) -> CardSetIter {
        CardSetIter { remaining: self }
    }
}

impl FromIterator<Card> for CardSet {
    fn from_iter<I: IntoIterator<Item = Card>>(iter: I) -> Self {
        let mut set = Self::EMPTY;
        for card in iter {
            set.insert(card);
        }
        set
    }
}

impl Extend<Card> for CardSet {
    fn extend<I: IntoIterator<Item = Card>>(&mut self, iter: I) {
        for card in iter {
            self.insert(card);
        }
    }
}

impl IntoIterator for CardSet {
    type Item = Card;
    type IntoIter = CardSetIter;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl IntoIterator for &CardSet {
    type Item = Card;
    type IntoIter = CardSetIter;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// An allocation-free iterator over the cards in a [`CardSet`].
///
/// Yields cards in ascending canonical index order from the front and
/// descending order from the back.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CardSetIter {
    remaining: CardSet,
}

impl Iterator for CardSetIter {
    type Item = Card;

    fn next(&mut self) -> Option<Card> {
        if self.remaining.0 == 0 {
            return None;
        }
        let index = self.remaining.0.trailing_zeros() as u8;
        self.remaining.0 &= self.remaining.0 - 1;
        Card::from_index(index)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.remaining.len();
        (remaining, Some(remaining))
    }
}

impl DoubleEndedIterator for CardSetIter {
    fn next_back(&mut self) -> Option<Card> {
        if self.remaining.0 == 0 {
            return None;
        }
        let index = (63 - self.remaining.0.leading_zeros()) as u8;
        self.remaining.0 &= !(1u64 << index);
        Card::from_index(index)
    }
}

impl ExactSizeIterator for CardSetIter {
    fn len(&self) -> usize {
        self.remaining.len()
    }
}

impl FusedIterator for CardSetIter {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Rank, Suit};

    fn card(index: u8) -> Card {
        Card::from_index(index).unwrap()
    }

    #[test]
    fn empty_and_full() {
        let empty = CardSet::empty();
        assert_eq!(empty, CardSet::new());
        assert_eq!(empty, CardSet::default());
        assert_eq!(empty, CardSet::EMPTY);
        assert_eq!(empty.len(), 0);
        assert!(empty.is_empty());
        assert!(!empty.is_full());
        assert_eq!(empty.bits(), 0);

        let full = CardSet::full();
        assert_eq!(full, CardSet::FULL);
        assert_eq!(full.len(), 52);
        assert!(!full.is_empty());
        assert!(full.is_full());
        assert_eq!(full.bits(), FULL_MASK);
        for index in 0..52 {
            assert!(full.contains(card(index)));
        }
        assert_eq!(empty.complement(), full);
        assert_eq!(full.complement(), empty);
        assert_eq!(full.complement().complement(), full);
    }

    #[test]
    fn from_bits_masks_high_bits() {
        assert_eq!(CardSet::from_bits(u64::MAX), CardSet::full());
        assert_eq!(CardSet::from_bits(FULL_MASK), CardSet::full());
        let set = CardSet::from_bits(1u64 << 51 | 1u64 << 60);
        assert_eq!(set.len(), 1);
        assert!(set.contains(card(51)));
        assert_eq!(set.bits(), 1u64 << 51);
    }

    #[test]
    fn insert_remove_contains() {
        let mut set = CardSet::empty();
        let ace_spades = Card::new(Rank::Ace, Suit::Spades);
        assert!(set.insert(ace_spades));
        assert!(!set.insert(ace_spades));
        assert!(set.contains(ace_spades));
        assert_eq!(set.len(), 1);
        assert!(set.remove(ace_spades));
        assert!(!set.remove(ace_spades));
        assert!(!set.contains(ace_spades));
        assert!(set.is_empty());
    }

    #[test]
    fn set_algebra() {
        let a = CardSet::from_iter([card(0), card(1), card(2)]);
        let b = CardSet::from_iter([card(2), card(3)]);

        assert_eq!(
            a.union(b),
            CardSet::from_iter([card(0), card(1), card(2), card(3)])
        );
        assert_eq!(a.intersection(b), CardSet::from_iter([card(2)]));
        assert_eq!(a.difference(b), CardSet::from_iter([card(0), card(1)]));
        assert_eq!(b.difference(a), CardSet::from_iter([card(3)]));
        assert_eq!(a.len(), 3);
        assert_eq!(b.len(), 2);
        assert_eq!(a.union(b).len(), 4);
        assert_eq!(a.intersection(b).len(), 1);
        assert_eq!(a.difference(b).len(), 2);

        let mut extended = CardSet::empty();
        extended.extend([card(5), card(5), card(6)]);
        assert_eq!(extended, CardSet::from_iter([card(5), card(6)]));
    }

    #[test]
    fn iteration_is_ordered_and_bidirectional() {
        let set = CardSet::from_iter([card(0), card(7), card(51)]);
        let forward: Vec<u8> = set.iter().map(Card::index).collect();
        assert_eq!(forward, vec![0, 7, 51]);
        let backward: Vec<u8> = set.iter().rev().map(Card::index).collect();
        assert_eq!(backward, vec![51, 7, 0]);

        let mut iter = set.iter();
        assert_eq!(iter.len(), 3);
        assert_eq!(iter.next(), Some(card(0)));
        assert_eq!(iter.next_back(), Some(card(51)));
        assert_eq!(iter.len(), 1);
        assert_eq!(iter.next(), Some(card(7)));
        assert_eq!(iter.next(), None);
        assert_eq!(iter.next_back(), None);
        assert_eq!(iter.len(), 0);

        let collected: Vec<u8> = (&set).into_iter().map(Card::index).collect();
        assert_eq!(collected, vec![0, 7, 51]);
        let owned: Vec<u8> = set.into_iter().map(Card::index).collect();
        assert_eq!(owned, vec![0, 7, 51]);
    }

    #[test]
    fn full_set_iterates_every_card_once() {
        let indices: Vec<u8> = CardSet::full().iter().map(Card::index).collect();
        let expected: Vec<u8> = (0..52).collect();
        assert_eq!(indices, expected);
        assert_eq!(CardSet::empty().iter().next(), None);
    }
}
