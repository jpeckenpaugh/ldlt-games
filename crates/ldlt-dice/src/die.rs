//! A single die.

use ldlt_rng::SplitMix64;

/// The minimum number of sides a die must have.
pub const MIN_SIDES: u8 = 2;

/// A single die with a fixed number of sides.
///
/// Faces are numbered `1..=sides`. The die stores only its side count;
/// rolling takes a caller-supplied [`SplitMix64`] so results are reproducible.
///
/// ```
/// use ldlt_dice::Die;
/// use ldlt_rng::SplitMix64;
///
/// let mut rng = SplitMix64::new(0);
/// let die = Die::d6();
/// assert_eq!(die.roll(&mut rng), 2);
/// assert!(Die::new(1).is_none());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Die {
    sides: u8,
}

impl Die {
    /// Creates a die with `sides` faces, or `None` if `sides < 2`.
    ///
    /// Any `sides` from 2 through 255 is valid.
    #[must_use]
    pub const fn new(sides: u8) -> Option<Self> {
        if sides >= MIN_SIDES {
            Some(Self { sides })
        } else {
            None
        }
    }

    /// Creates a standard six-sided die.
    #[must_use]
    pub const fn d6() -> Self {
        Self { sides: 6 }
    }

    /// Creates a standard twenty-sided die.
    #[must_use]
    pub const fn d20() -> Self {
        Self { sides: 20 }
    }

    /// Returns the number of sides.
    #[must_use]
    pub const fn sides(&self) -> u8 {
        self.sides
    }

    /// Rolls the die, returning a value in `1..=sides`.
    ///
    /// The face is `rng.next_bounded(sides as u64) + 1`, consuming one
    /// unbiased bounded draw.
    pub fn roll(&self, rng: &mut SplitMix64) -> u8 {
        (rng.next_bounded(self.sides as u64) + 1) as u8
    }
}

impl Default for Die {
    fn default() -> Self {
        Self::d6()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_rejects_fewer_than_two_sides() {
        assert!(Die::new(0).is_none());
        assert!(Die::new(1).is_none());
        assert_eq!(Die::new(2).unwrap().sides(), 2);
        assert_eq!(Die::new(6).unwrap().sides(), 6);
        assert_eq!(Die::new(255).unwrap().sides(), 255);
    }

    #[test]
    fn standard_constructors() {
        assert_eq!(Die::d6().sides(), 6);
        assert_eq!(Die::d20().sides(), 20);
        assert_eq!(Die::default(), Die::d6());
    }

    #[test]
    fn roll_matches_golden_vectors() {
        let mut rng = SplitMix64::new(0);
        let d6 = Die::d6();
        let expected = [2, 1, 2, 5, 2];
        for value in expected {
            assert_eq!(d6.roll(&mut rng), value);
        }

        let mut rng = SplitMix64::new(42);
        let d20 = Die::d20();
        let expected = [14, 12, 19];
        for value in expected {
            assert_eq!(d20.roll(&mut rng), value);
        }
    }

    #[test]
    fn roll_stays_in_face_range() {
        let mut rng = SplitMix64::new(0x5EED);
        for sides in [2u8, 3, 4, 6, 8, 10, 12, 20, 100, 255] {
            let die = Die::new(sides).unwrap();
            let mut saw_min = false;
            let mut saw_max = false;
            for _ in 0..512 {
                let value = die.roll(&mut rng);
                assert!((1..=sides).contains(&value), "{value} out of 1..={sides}");
                saw_min |= value == 1;
                saw_max |= value == sides;
            }
            assert!(saw_min, "never rolled 1 on d{sides}");
            assert!(saw_max, "never rolled {sides} on d{sides}");
        }
    }
}
