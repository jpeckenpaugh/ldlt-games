//! A fixed-capacity pool of identical dice.

use ldlt_rng::SplitMix64;

use crate::{Die, Rolls, MIN_SIDES};

/// The maximum number of dice in one pool.
///
/// Pools with more than 16 dice are rejected by [`Dice::new`] so results always
/// fit in a stack-allocated [`Rolls`] without truncation.
pub const MAX_DICE: usize = 16;

/// A pool of `count` identical dice with `sides` faces each.
///
/// The pool is configuration only; [`roll`](Self::roll) produces a fresh
/// [`Rolls`] on every call and consumes `count` bounded draws.
///
/// ```
/// use ldlt_dice::Dice;
/// use ldlt_rng::SplitMix64;
///
/// let mut dice = Dice::new(3, 20).unwrap();
/// let rolls = dice.roll(&mut SplitMix64::new(42));
/// assert_eq!(rolls.as_slice(), &[14, 12, 19]);
/// assert_eq!(rolls.total(), 45);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Dice {
    count: u8,
    sides: u8,
}

impl Dice {
    /// Creates a pool of `count` dice with `sides` faces each.
    ///
    /// Returns `None` when `count == 0`, when `count` exceeds [`MAX_DICE`],
    /// or when `sides < 2`. The constructor rejects oversized pools rather
    /// than truncating them.
    #[must_use]
    pub fn new(count: u8, sides: u8) -> Option<Self> {
        if count == 0 || count as usize > MAX_DICE || sides < MIN_SIDES {
            return None;
        }
        Some(Self { count, sides })
    }

    /// Creates a pool of one six-sided die (`1d6`).
    #[must_use]
    pub const fn d6() -> Self {
        Self { count: 1, sides: 6 }
    }

    /// Creates a pool of one twenty-sided die (`1d20`).
    #[must_use]
    pub const fn d20() -> Self {
        Self {
            count: 1,
            sides: 20,
        }
    }

    /// Returns the number of dice in the pool.
    #[must_use]
    pub const fn count(&self) -> u8 {
        self.count
    }

    /// Returns the number of faces on each die.
    #[must_use]
    pub const fn sides(&self) -> u8 {
        self.sides
    }

    /// Rolls every die in the pool once.
    ///
    /// Each die is sampled as `rng.next_bounded(sides as u64) + 1` in order,
    /// so the pool consumes exactly `count` bounded draws. The result always
    /// has exactly `count` entries and contains values in `1..=sides`.
    pub fn roll(&mut self, rng: &mut SplitMix64) -> Rolls {
        let mut rolls = Rolls::new();
        for _ in 0..self.count {
            let face = (rng.next_bounded(self.sides as u64) + 1) as u8;
            rolls.push(face);
        }
        rolls
    }

    /// Returns the single [`Die`] shape used by this pool.
    ///
    /// The returned die has the pool's side count; it does not encode the
    /// number of dice.
    #[must_use]
    pub fn die(&self) -> Die {
        Die::new(self.sides).expect("Dice always has at least MIN_SIDES")
    }
}

impl Default for Dice {
    fn default() -> Self {
        Self::d6()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_validates_count_and_sides() {
        assert!(Dice::new(0, 6).is_none());
        assert!(Dice::new(1, 0).is_none());
        assert!(Dice::new(1, 1).is_none());
        assert!(Dice::new(MAX_DICE as u8 + 1, 6).is_none());
        assert!(Dice::new(255, 6).is_none());

        let pool = Dice::new(1, 2).unwrap();
        assert_eq!(pool.count(), 1);
        assert_eq!(pool.sides(), 2);

        let pool = Dice::new(MAX_DICE as u8, 255).unwrap();
        assert_eq!(pool.count(), 16);
        assert_eq!(pool.sides(), 255);
    }

    #[test]
    fn standard_constructors() {
        let d6 = Dice::d6();
        assert_eq!(d6.count(), 1);
        assert_eq!(d6.sides(), 6);

        let d20 = Dice::d20();
        assert_eq!(d20.count(), 1);
        assert_eq!(d20.sides(), 20);

        assert_eq!(Dice::default(), d6);
    }

    #[test]
    fn die_reports_pool_shape() {
        let pool = Dice::new(5, 8).unwrap();
        let die = pool.die();
        assert_eq!(die.sides(), 8);
        assert_eq!(die, Die::new(8).unwrap());
        assert_eq!(Dice::d6().die(), Die::d6());
        assert_eq!(Dice::d20().die(), Die::d20());
    }

    #[test]
    fn roll_matches_golden_vectors() {
        let mut rng = SplitMix64::new(0);
        let mut pool = Dice::new(5, 6).unwrap();
        let rolls = pool.roll(&mut rng);
        assert_eq!(rolls.as_slice(), &[2, 1, 2, 5, 2]);
        assert_eq!(rng.state(), 0x1715_609F_7C74_6C69);

        let mut rng = SplitMix64::new(42);
        let mut pool = Dice::new(3, 20).unwrap();
        let rolls = pool.roll(&mut rng);
        assert_eq!(rolls.as_slice(), &[14, 12, 19]);
        assert_eq!(rng.state(), 0xDAA6_6D2C_7DDF_7469);
    }

    #[test]
    fn repeated_rolls_are_deterministic_and_sequential() {
        let mut a = Dice::new(4, 6).unwrap();
        let mut b = Dice::new(4, 6).unwrap();
        let mut rng_a = SplitMix64::new(99);
        let mut rng_b = SplitMix64::new(99);

        let first_a = a.roll(&mut rng_a);
        let first_b = b.roll(&mut rng_b);
        assert_eq!(first_a, first_b);

        let second_a = a.roll(&mut rng_a);
        let second_b = b.roll(&mut rng_b);
        assert_eq!(second_a, second_b);
        assert_ne!(first_a.as_slice(), second_a.as_slice());

        // Two consecutive 4d6 rolls equal one 8d6 roll.
        let mut rng_single = SplitMix64::new(99);
        let combined = Dice::new(8, 6).unwrap().roll(&mut rng_single);
        let expected: Vec<u8> = first_a.iter().chain(second_a.iter()).copied().collect();
        assert_eq!(combined.as_slice(), expected.as_slice());
    }

    #[test]
    fn roll_respects_count_and_face_bounds() {
        for count in 1..=MAX_DICE as u8 {
            for sides in [2u8, 6, 20, 255] {
                let mut pool = Dice::new(count, sides).unwrap();
                let mut rng = SplitMix64::new(0xABCD);
                for _ in 0..32 {
                    let rolls = pool.roll(&mut rng);
                    assert_eq!(rolls.len(), count as usize);
                    for &face in rolls.as_slice() {
                        assert!((1..=sides).contains(&face));
                    }
                }
            }
        }
    }
}
