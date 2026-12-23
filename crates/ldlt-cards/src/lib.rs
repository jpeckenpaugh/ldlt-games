//! Deterministic, allocation-free playing-card primitives.
//!
//! The crate provides compact card values, a 52-bit [`CardSet`] for hands and
//! remaining-card tracking, and fixed-capacity [`Deck`] values with seeded
//! Fisher–Yates shuffling.
//!
//! # Encoding
//!
//! A [`Card`] stores a single byte:
//!
//! ```text
//! index = suit.index() * 13 + rank.index()
//! ```
//!
//! Suits are ordered `Clubs (0)`, `Diamonds (1)`, `Hearts (2)`, `Spades (3)`.
//! Ranks are ordered `Two (0)` through `Ace (12)`. Card ordering is therefore
//! canonical encoding order: clubs before diamonds before hearts before
//! spades, and within a suit two before ace.
//!
//! Game-specific orderings are deliberately **not** baked in. Euchre bowers
//! (the jack of trumps and its partner) and poker straight/high-card rules
//! belong in the games that use this crate.
//!
//! # Determinism
//!
//! Shuffling consumes draws only from a caller-supplied
//! [`ldlt_rng::SplitMix64`]. The exact shuffle loop is documented on
//! [`shuffle`] and covered by golden tests.
//!
//! ```
//! use ldlt_cards::{CardSet, Deck, Rank, Suit};
//! use ldlt_rng::SplitMix64;
//!
//! let ace_of_spades = ldlt_cards::Card::new(Rank::Ace, Suit::Spades);
//! let mut deck = Deck::standard();
//! assert_eq!(deck.len(), 52);
//! deck.shuffle(&mut SplitMix64::new(0));
//! assert!(deck.contains(ace_of_spades));
//!
//! let hand: CardSet = [ldlt_cards::Card::new(Rank::King, Suit::Hearts)].into_iter().collect();
//! assert_eq!(hand.len(), 1);
//! ```
//!
//! Normal builds are `no_std`; tests use `std` only for the harness.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod card;
pub mod cardset;
pub mod deck;

pub use card::{Card, Color, Rank, Suit};
pub use cardset::{CardSet, CardSetIter};
pub use deck::{shuffle, Deck, DeckError, DECK_CAPACITY};
