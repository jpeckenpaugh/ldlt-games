//! Deterministic, allocation-free dice rolling built on SplitMix64.
//!
//! The crate provides:
//!
//! - [`Die`]: one die with `sides >= 2`.
//! - [`Dice`]: a pool of up to [`MAX_DICE`] identical dice.
//! - [`Rolls`]: a fixed-capacity result buffer with iterator, indexing, and
//!   sum helpers.
//! - [`ScriptedRolls`]: a deterministic replay source for tests.
//!
//! Every random face is sampled as
//! `SplitMix64::next_bounded(sides as u64) + 1`, so results are unbiased and
//! reproducible from the seed and call order.
//!
//! ```
//! use ldlt_dice::Dice;
//! use ldlt_rng::SplitMix64;
//!
//! let mut pool = Dice::new(5, 6).unwrap(); // 5d6
//! let rolls = pool.roll(&mut SplitMix64::new(0));
//! assert_eq!(rolls.as_slice(), &[2, 1, 2, 5, 2]);
//! assert_eq!(rolls.sum(), 12);
//! ```
//!
//! Normal builds are `no_std`; tests use `std` only for the harness.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod dice;
pub mod die;
pub mod rolls;
pub mod scripted;

pub use dice::{Dice, MAX_DICE};
pub use die::{Die, MIN_SIDES};
pub use rolls::Rolls;
pub use scripted::{ScriptedRolls, MAX_SCRIPTED_ROLLS};
