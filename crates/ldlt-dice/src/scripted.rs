//! Deterministic scripted rolls for tests and replay.

use crate::MIN_SIDES;

/// The maximum number of entries a [`ScriptedRolls`] source can hold.
pub const MAX_SCRIPTED_ROLLS: usize = 256;

/// A fixed-capacity sequence of pre-recorded die faces.
///
/// `ScriptedRolls` replays a deterministic list of values in order. It is
/// intended for tests and replay verification; unlike [`crate::Dice`] it does
/// not consume random draws.
///
/// [`from_slice`](Self::from_slice) copies at most [`MAX_SCRIPTED_ROLLS`]
/// entries and rejects longer slices rather than truncating them.
/// [`roll`](Self::roll) checks that the next entry is a legal face for the
/// requested number of sides (`1..=sides`) and leaves the cursor unchanged on
/// rejection.
///
/// ```
/// use ldlt_dice::ScriptedRolls;
///
/// let mut script = ScriptedRolls::from_slice(&[2, 1, 2, 5, 2]).unwrap();
/// assert_eq!(script.roll(6), Some(2));
/// assert_eq!(script.len(), 5);
/// assert_eq!(script.remaining(), 4);
/// assert_eq!(script.roll(6), Some(1));
/// assert_eq!(script.roll(1), None); // invalid side count, not consumed
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScriptedRolls {
    values: [u8; MAX_SCRIPTED_ROLLS],
    len: usize,
    position: usize,
}

impl ScriptedRolls {
    /// Creates an empty script.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            values: [0; MAX_SCRIPTED_ROLLS],
            len: 0,
            position: 0,
        }
    }

    /// Copies a slice into a script, or returns `None` if it is longer than
    /// [`MAX_SCRIPTED_ROLLS`].
    ///
    /// Entries are not validated here; [`roll`](Self::roll) verifies faces
    /// against a requested side count.
    #[must_use]
    pub fn from_slice(values: &[u8]) -> Option<Self> {
        if values.len() > MAX_SCRIPTED_ROLLS {
            return None;
        }
        let mut script = Self::empty();
        script.values[..values.len()].copy_from_slice(values);
        script.len = values.len();
        Some(script)
    }

    /// Returns the total number of scripted entries, consumed or not.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the script has no entries.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the number of unread entries.
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.len - self.position
    }

    /// Returns the cursor position, i.e. the number of entries consumed.
    #[must_use]
    pub const fn position(&self) -> usize {
        self.position
    }

    /// Returns `true` if every entry has been consumed.
    #[must_use]
    pub const fn is_finished(&self) -> bool {
        self.position >= self.len
    }

    /// Rewinds the script to its first entry.
    pub fn reset(&mut self) {
        self.position = 0;
    }

    /// Consumes and returns the next scripted value, or `None` when exhausted.
    ///
    /// This method is the [`Iterator::next`] implementation.
    fn take_next(&mut self) -> Option<u8> {
        if self.position >= self.len {
            return None;
        }
        let value = self.values[self.position];
        self.position += 1;
        Some(value)
    }

    /// Consumes the next value only if it is a legal face in `1..=sides`.
    ///
    /// Returns `None` when the script is exhausted, when `sides < 2`, or when
    /// the next scripted value is `0` or greater than `sides`. On any `None`
    /// the cursor does not move, so the same entry can be retried.
    pub fn roll(&mut self, sides: u8) -> Option<u8> {
        if sides < MIN_SIDES || self.position >= self.len {
            return None;
        }
        let value = self.values[self.position];
        if value == 0 || value > sides {
            return None;
        }
        self.position += 1;
        Some(value)
    }
}

impl Iterator for ScriptedRolls {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        self.take_next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.remaining();
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for ScriptedRolls {
    fn len(&self) -> usize {
        self.remaining()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Dice, Rolls};
    use ldlt_rng::SplitMix64;

    #[test]
    fn from_slice_and_replay() {
        let mut script = ScriptedRolls::from_slice(&[2, 1, 2, 5, 2]).unwrap();
        assert_eq!(script.len(), 5);
        assert!(!script.is_empty());
        assert_eq!(script.remaining(), 5);
        assert_eq!(script.position(), 0);
        assert!(!script.is_finished());

        for expected in [2, 1, 2, 5, 2] {
            assert_eq!(script.roll(6), Some(expected));
        }
        assert!(script.is_finished());
        assert_eq!(script.remaining(), 0);
        assert_eq!(script.roll(6), None);
        assert_eq!(script.next(), None);

        script.reset();
        assert_eq!(script.position(), 0);
        assert_eq!(script.remaining(), 5);
        let collected: Vec<u8> = script.by_ref().take(3).collect();
        assert_eq!(collected, vec![2, 1, 2]);
        assert_eq!(script.position(), 3);
    }

    #[test]
    fn scripted_replay_matches_dice_golden_vector() {
        let mut dice = Dice::new(5, 6).unwrap();
        let rolled: Rolls = dice.roll(&mut SplitMix64::new(0));
        let mut script = ScriptedRolls::from_slice(rolled.as_slice()).unwrap();

        for &expected in rolled.as_slice() {
            assert_eq!(script.roll(6), Some(expected));
        }
        assert!(script.is_finished());
    }

    #[test]
    fn roll_verifies_faces_without_consuming_on_error() {
        let mut script = ScriptedRolls::from_slice(&[0, 7, 6, 1]).unwrap();
        // 0 is never a valid face.
        assert_eq!(script.roll(6), None);
        assert_eq!(script.position(), 0);
        // 7 exceeds d6 sides.
        assert_eq!(script.roll(6), None);
        assert_eq!(script.position(), 0);
        // Invalid side counts never consume.
        assert_eq!(script.roll(1), None);
        assert_eq!(script.roll(0), None);
        assert_eq!(script.position(), 0);

        // The first entry is 0, so even d8 rejects it without advancing.
        assert_eq!(script.roll(8), None);
        assert_eq!(script.position(), 0);

        let mut script = ScriptedRolls::from_slice(&[5, 7, 6, 1]).unwrap();
        assert_eq!(script.roll(6), Some(5));
        assert_eq!(script.position(), 1);
        assert_eq!(script.roll(6), None); // 7 too large for d6
        assert_eq!(script.position(), 1);
        assert_eq!(script.roll(8), Some(7)); // legal for d8
        assert_eq!(script.position(), 2);
        assert_eq!(script.next(), Some(6));
        assert_eq!(script.next(), Some(1));
        assert_eq!(script.next(), None);
    }

    #[test]
    fn empty_and_capacity_limits() {
        let mut empty = ScriptedRolls::empty();
        assert!(empty.is_empty());
        assert!(empty.is_finished());
        assert_eq!(empty.len(), 0);
        assert_eq!(empty.remaining(), 0);
        assert_eq!(empty.next(), None);
        assert_eq!(empty.roll(6), None);
        empty.reset();
        assert_eq!(empty.next(), None);

        let values = vec![3u8; MAX_SCRIPTED_ROLLS];
        let mut script = ScriptedRolls::from_slice(&values).unwrap();
        assert_eq!(script.len(), MAX_SCRIPTED_ROLLS);
        assert_eq!(script.remaining(), MAX_SCRIPTED_ROLLS);
        assert_eq!(script.next(), Some(3));
        assert_eq!(script.remaining(), MAX_SCRIPTED_ROLLS - 1);
        assert_eq!(script.clone().count(), MAX_SCRIPTED_ROLLS - 1);
        assert_eq!(script.next(), Some(3));

        let too_long = vec![3u8; MAX_SCRIPTED_ROLLS + 1];
        assert!(ScriptedRolls::from_slice(&too_long).is_none());
    }

    #[test]
    fn iterator_len_tracks_remaining() {
        let mut script = ScriptedRolls::from_slice(&[1, 2, 3]).unwrap();
        assert_eq!(ExactSizeIterator::len(&script), 3);
        assert_eq!(script.next(), Some(1));
        assert_eq!(ExactSizeIterator::len(&script), 2);
        assert_eq!(script.size_hint(), (2, Some(2)));
        script.reset();
        assert_eq!(ExactSizeIterator::len(&script), 3);
        let rest: Vec<u8> = script.collect();
        assert_eq!(rest, vec![1, 2, 3]);
    }
}
