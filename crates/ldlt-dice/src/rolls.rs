//! Fixed-capacity roll results.

use core::ops::Index;

use crate::MAX_DICE;

/// The result of rolling a [`crate::Dice`] pool.
///
/// `Rolls` stores at most [`MAX_DICE`] faces in a fixed array. Pools larger
/// than that cannot be constructed, so results are never truncated. Slice
/// access, iteration, indexing, and sum helpers require no allocation.
///
/// ```
/// use ldlt_dice::{Dice, Rolls};
/// use ldlt_rng::SplitMix64;
///
/// let rolls = Dice::new(5, 6).unwrap().roll(&mut SplitMix64::new(0));
/// assert_eq!(rolls.len(), 5);
/// assert_eq!(rolls[0], 2);
/// assert_eq!(rolls.as_slice(), &[2, 1, 2, 5, 2]);
/// assert_eq!(rolls.sum(), 12);
/// assert_eq!(Rolls::new().sum(), 0);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rolls {
    values: [u8; MAX_DICE],
    len: u8,
}

impl Rolls {
    /// Creates an empty result.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            values: [0; MAX_DICE],
            len: 0,
        }
    }

    /// Returns the number of rolled dice.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` if no dice were rolled.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the rolled faces in roll order.
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.values[..self.len as usize]
    }

    /// Returns the face at `index`, or `None` if it is out of bounds.
    #[must_use]
    pub fn get(&self, index: usize) -> Option<u8> {
        self.as_slice().get(index).copied()
    }

    /// Returns an iterator over the rolled faces in roll order.
    pub fn iter(&self) -> core::slice::Iter<'_, u8> {
        self.as_slice().iter()
    }

    /// Returns the sum of all rolled faces.
    ///
    /// An empty result sums to `0`. The maximum possible sum for a full pool
    /// is `16 * 255 = 4080`, so the result cannot overflow.
    #[must_use]
    pub fn sum(&self) -> u32 {
        self.as_slice().iter().map(|&face| u32::from(face)).sum()
    }

    /// Returns the sum of all rolled faces.
    ///
    /// This is an alias for [`sum`](Self::sum).
    #[must_use]
    pub fn total(&self) -> u32 {
        self.sum()
    }

    pub(crate) fn push(&mut self, face: u8) {
        debug_assert!((self.len as usize) < MAX_DICE);
        self.values[self.len as usize] = face;
        self.len += 1;
    }
}

impl Default for Rolls {
    fn default() -> Self {
        Self::new()
    }
}

impl Index<usize> for Rolls {
    type Output = u8;

    fn index(&self, index: usize) -> &Self::Output {
        &self.as_slice()[index]
    }
}

impl<'a> IntoIterator for &'a Rolls {
    type Item = &'a u8;
    type IntoIter = core::slice::Iter<'a, u8>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Dice;
    use ldlt_rng::SplitMix64;

    #[test]
    fn empty_rolls() {
        let rolls = Rolls::new();
        assert_eq!(rolls, Rolls::default());
        assert_eq!(rolls.len(), 0);
        assert!(rolls.is_empty());
        assert!(rolls.as_slice().is_empty());
        assert_eq!(rolls.get(0), None);
        assert_eq!(rolls.iter().next(), None);
        assert_eq!(rolls.sum(), 0);
        assert_eq!(rolls.total(), 0);
    }

    #[test]
    fn accessors_and_sum() {
        let rolls = Dice::new(5, 6).unwrap().roll(&mut SplitMix64::new(0));
        assert_eq!(rolls.len(), 5);
        assert!(!rolls.is_empty());
        assert_eq!(rolls.as_slice(), &[2, 1, 2, 5, 2]);
        assert_eq!(rolls.get(0), Some(2));
        assert_eq!(rolls.get(4), Some(2));
        assert_eq!(rolls.get(5), None);
        assert_eq!(rolls[0], 2);
        assert_eq!(rolls[3], 5);
        assert_eq!(rolls.sum(), 12);
        assert_eq!(rolls.total(), 12);

        let collected: Vec<u8> = rolls.iter().copied().collect();
        assert_eq!(collected, vec![2, 1, 2, 5, 2]);
        let by_ref: Vec<u8> = (&rolls).into_iter().copied().collect();
        assert_eq!(by_ref, collected);
    }

    #[test]
    #[should_panic]
    fn index_out_of_bounds_panics() {
        let rolls = Dice::d6().roll(&mut SplitMix64::new(0));
        let _ = rolls[1];
    }

    #[test]
    fn maximum_pool_sums_without_overflow() {
        let mut pool = Dice::new(MAX_DICE as u8, 255).unwrap();
        let rolls = pool.roll(&mut SplitMix64::new(0x1234));
        assert_eq!(rolls.len(), MAX_DICE);
        let expected: u32 = rolls.iter().map(|&face| u32::from(face)).sum();
        assert_eq!(rolls.sum(), expected);
        assert_eq!(rolls.total(), expected);
        assert!(rolls.sum() <= MAX_DICE as u32 * 255);
    }
}
