//! Deterministic, allocation-free SplitMix64 pseudo-random number generation.
//!
//! `ldlt-rng` is a tiny `no_std`, zero-dependency primitive shared by the
//! seeded constructors and shuffles in the Lodolite game crates. Its output
//! stream and bounded-sampling algorithm are part of the crate's stable
//! contract: the same seed and call sequence produce the same values on every
//! target.
//!
//! # Algorithm
//!
//! [`SplitMix64`] advances its 64-bit state by the golden-ratio increment and
//! mixes the result with the standard SplitMix64 finalizer:
//!
//! ```text
//! state = state.wrapping_add(0x9E37_79B9_7F4A_7C15)
//! z = state
//! z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9)
//! z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB)
//! return z ^ (z >> 31)
//! ```
//!
//! This matches the generator used in `ldlt-color-cube`.
//!
//! # Bounded sampling
//!
//! [`SplitMix64::next_bounded`] is unbiased. For a bound `b > 1` it rejects
//! draws below `2^64 mod b` and reduces accepted draws modulo `b`. Bound `1`
//! returns `0` without consuming a draw, and bound `0` panics.
//!
//! ```
//! use ldlt_rng::SplitMix64;
//!
//! let mut rng = SplitMix64::new(0);
//! assert_eq!(rng.next_u64(), 0xE220_A839_7B1D_CDAF);
//! ```
//!
//! Normal builds are `no_std`; tests use `std` only for the harness.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

/// The SplitMix64 state increment, the 64-bit golden-ratio constant.
pub const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

/// The first SplitMix64 finalizer multiplier.
pub const MUL_A: u64 = 0xBF58_476D_1CE4_E5B9;

/// The second SplitMix64 finalizer multiplier.
pub const MUL_B: u64 = 0x94D0_49BB_1331_11EB;

/// A deterministic SplitMix64 pseudo-random number generator.
///
/// The generator holds one `u64` of state and consumes no heap or OS
/// resources. Cloning or copying the generator produces an independent stream
/// at the same position. Equality compares the raw state, so two generators
/// are equal exactly when they would produce the same future outputs.
///
/// ```
/// use ldlt_rng::SplitMix64;
///
/// let mut a = SplitMix64::new(42);
/// let mut b = a; // Copy: b and a advance independently
/// assert_eq!(a.next_u64(), b.next_u64());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    /// Creates a generator whose state starts at `seed`.
    ///
    /// Any seed, including `0`, is valid. The first call to
    /// [`next_u64`](Self::next_u64) advances the state before mixing.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Creates a generator from a raw internal state value.
    ///
    /// This is equivalent to [`new`](Self::new) and is useful when restoring a
    /// checkpoint captured with [`state`](Self::state).
    #[must_use]
    pub const fn from_state(state: u64) -> Self {
        Self { state }
    }

    /// Returns the current raw state.
    ///
    /// The state is the seed plus the sum of all state increments so far.
    #[must_use]
    pub const fn state(&self) -> u64 {
        self.state
    }

    /// Replaces the raw state, repositioning the generator.
    pub const fn set_state(&mut self, state: u64) {
        self.state = state;
    }

    /// Advances the state as if [`next_u64`](Self::next_u64) had been called
    /// `steps` times, without producing or returning the skipped outputs.
    pub const fn skip(&mut self, steps: u64) {
        self.state = self.state.wrapping_add(GAMMA.wrapping_mul(steps));
    }

    /// Returns the next 64 pseudo-random bits.
    ///
    /// Each call adds [`GAMMA`] to the state and applies the SplitMix64
    /// finalizer to the updated state.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(GAMMA);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(MUL_A);
        z = (z ^ (z >> 27)).wrapping_mul(MUL_B);
        z ^ (z >> 31)
    }

    /// Returns an unbiased value in `0..bound`.
    ///
    /// The exact algorithm is rejection sampling on the 64-bit draw:
    ///
    /// 1. Panic if `bound == 0`.
    /// 2. If `bound == 1`, return `0` without consuming a draw.
    /// 3. Compute `threshold = 2^64 mod bound`, expressed as
    ///    `bound.wrapping_neg() % bound`.
    /// 4. Repeatedly draw `r = next_u64()` until `r >= threshold`, then return
    ///    `r % bound`.
    ///
    /// The accepted range `threshold..2^64` has size `2^64 - threshold`, which
    /// is an exact multiple of `bound`, so every result has probability
    /// `1 / bound`. Rejected draws consume state normally.
    ///
    /// # Panics
    ///
    /// Panics if `bound == 0`.
    ///
    /// ```
    /// use ldlt_rng::SplitMix64;
    ///
    /// let mut rng = SplitMix64::new(0);
    /// assert_eq!(rng.next_bounded(1), 0);
    /// assert_eq!(rng.next_bounded(6), 1);
    /// ```
    pub fn next_bounded(&mut self, bound: u64) -> u64 {
        assert!(bound > 0, "bound must be non-zero");
        if bound == 1 {
            return 0;
        }
        let threshold = bound.wrapping_neg() % bound;
        loop {
            let value = self.next_u64();
            if value >= threshold {
                return value % bound;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn next_u64_seed_zero_golden() {
        let mut rng = SplitMix64::new(0);
        let expected = [
            0xE220_A839_7B1D_CDAF,
            0x6E78_9E6A_A1B9_65F4,
            0x06C4_5D18_8009_454F,
            0xF88B_B8A8_724C_81EC,
            0x1B39_896A_51A8_749B,
        ];
        for value in expected {
            assert_eq!(rng.next_u64(), value);
        }
        assert_eq!(rng.state(), 0x1715_609F_7C74_6C69);
    }

    #[test]
    fn next_u64_seed_42_golden() {
        let mut rng = SplitMix64::new(42);
        let expected = [
            0xBDD7_3226_2FEB_6E95,
            0x28EF_E333_B266_F103,
            0x4752_6757_130F_9F52,
            0x581C_E1FF_0E4A_E394,
            0x09BC_585A_2448_23F2,
        ];
        for value in expected {
            assert_eq!(rng.next_u64(), value);
        }
    }

    #[test]
    fn next_bounded_golden() {
        let mut rng = SplitMix64::new(0);
        let expected = [1, 0, 1, 4, 1, 0, 5, 2, 5, 2];
        for value in expected {
            assert_eq!(rng.next_bounded(6), value);
        }
        assert_eq!(rng.state(), 0x2E2A_C13E_F8E8_D8D2);

        let mut rng = SplitMix64::new(42);
        let expected = [9, 27, 10, 16, 46, 46, 49, 12];
        for value in expected {
            assert_eq!(rng.next_bounded(52), value);
        }
        assert_eq!(rng.state(), 0xF1BB_CDCB_FA53_E0D2);
    }

    #[test]
    fn next_bounded_power_of_two_golden() {
        let mut rng = SplitMix64::new(7);
        let expected = [1, 0, 0, 1, 0, 1, 0, 0, 1, 1];
        for value in expected {
            assert_eq!(rng.next_bounded(2), value);
        }
        assert_eq!(rng.state(), 0x2E2A_C13E_F8E8_D8D9);
    }

    #[test]
    fn bound_one_is_zero_and_does_not_consume() {
        let mut rng = SplitMix64::new(1);
        assert_eq!(rng.next_bounded(1), 0);
        assert_eq!(rng.next_bounded(1), 0);
        assert_eq!(rng.next_bounded(1), 0);
        assert_eq!(rng.state(), 1);
        // The next real draw still matches a fresh generator.
        let mut fresh = SplitMix64::new(1);
        assert_eq!(rng.next_u64(), fresh.next_u64());
    }

    #[test]
    #[should_panic(expected = "bound must be non-zero")]
    fn bound_zero_panics() {
        let mut rng = SplitMix64::new(0);
        let _ = rng.next_bounded(0);
    }

    #[test]
    fn bounded_values_stay_in_range_and_cover_edges() {
        let mut rng = SplitMix64::new(0x1234_5678_9ABC_DEF0);
        let mut seen_zero = false;
        let mut seen_max = false;
        for bound in 2..=64u64 {
            for _ in 0..256 {
                let value = rng.next_bounded(bound);
                assert!(value < bound, "value {value} out of range 0..{bound}");
                if value == 0 {
                    seen_zero = true;
                }
                if value == bound - 1 {
                    seen_max = true;
                }
            }
        }
        assert!(seen_zero);
        assert!(seen_max);

        // Large bounds, including the full u64 range, stay in range.
        let full = rng.next_bounded(u64::MAX);
        assert!(full < u64::MAX);
        let near_u64 = rng.next_bounded(1 << 63);
        assert!(near_u64 < (1 << 63));
    }

    #[test]
    fn same_seed_is_reproducible_and_clone_is_independent() {
        let mut a = SplitMix64::new(0xDEAD_BEEF);
        let mut b = SplitMix64::new(0xDEAD_BEEF);
        for _ in 0..32 {
            assert_eq!(a.next_bounded(37), b.next_bounded(37));
        }
        assert_eq!(a, b);

        let before = a.state();
        let mut clone = a;
        let cloned_draw = clone.next_u64();
        assert_eq!(a.state(), before);
        assert_ne!(clone.state(), before);
        assert_eq!(a.next_u64(), cloned_draw);
        assert_eq!(a, clone);
    }

    #[test]
    fn state_accessors_round_trip() {
        let mut rng = SplitMix64::new(99);
        for _ in 0..3 {
            let _ = rng.next_u64();
        }
        let saved = rng.state();
        let restored = SplitMix64::from_state(saved);
        assert_eq!(rng, restored);

        let mut reset = rng;
        reset.set_state(0);
        assert_eq!(reset.next_u64(), 0xE220_A839_7B1D_CDAF);
        assert_eq!(rng.state(), saved);
    }

    #[test]
    fn skip_matches_drawing() {
        let mut skipped = SplitMix64::new(0);
        skipped.skip(3);
        let mut drawn = SplitMix64::new(0);
        for _ in 0..3 {
            let _ = drawn.next_u64();
        }
        assert_eq!(skipped.state(), drawn.state());
        assert_eq!(skipped.next_u64(), 0xF88B_B8A8_724C_81EC);

        skipped.skip(0);
        assert_eq!(skipped.next_u64(), 0x1B39_896A_51A8_749B);

        // skip wraps like repeated state increments.
        let mut wrapped = SplitMix64::new(u64::MAX);
        wrapped.skip(2);
        let mut drawn = SplitMix64::new(u64::MAX);
        let _ = drawn.next_u64();
        let _ = drawn.next_u64();
        assert_eq!(wrapped.state(), drawn.state());
    }
}
