//! Deterministic, allocation-free four-player Hearts rules and match state.
//!
//! `ldlt-hearts` implements a four-seat Hearts state machine in `no_std` Rust
//! with fixed-capacity storage. It uses the standard 52-card deck from
//! [`ldlt_cards`] and `SplitMix64` from [`ldlt_rng`] for seeded shuffling.
//!
//! # Rules summary
//!
//! - Seats are `0..=3` clockwise (`Seat::Zero` through `Seat::Three`), each
//!   playing for themselves. Thirteen cards are dealt to each seat.
//! - Passing starts left of the dealer and proceeds clockwise. The standard
//!   rotation is Left, Right, Across, Hold by hand number; the first direction
//!   can be changed or passing disabled in [`Config`]. Each active seat applies
//!   [`Action::Pass`] with three distinct cards. All four selections are
//!   transferred simultaneously after the fourth submission.
//! - Play starts left of the dealer. Followers must follow the led suit if
//!   possible. The highest card of the led suit wins the trick and leads the
//!   next one. Hearts may not be led until broken (a heart has been played)
//!   unless the leader holds only hearts. On the first trick, hearts and the
//!   queen of spades may not be played unless the player has no non-point
//!   card; follow-suit still takes precedence.
//! - Each heart is worth 1 point and `Q♠` is worth 13. A player who takes all
//!   26 points shoots the moon: by default that player scores 0 and each
//!   opponent scores 26 ([`MoonRule::AddToOpponents`]); the
//!   [`MoonRule::AddToShooter`] variant scores the shooter 26 instead.
//! - The match ends after a scored hand when any score is at least
//!   `winning_score` (default 100) or the configured hand limit is reached.
//!   The lowest cumulative score wins; ties are broken by lowest seat index.
//!
//! # Deterministic dealing
//!
//! [`shuffled_permutation`] constructs [`ldlt_cards::Deck::standard`] in
//! canonical ascending order, shuffles it in place with
//! [`ldlt_cards::Deck::shuffle`] using `SplitMix64::new(seed)`, and returns the
//! resulting 52-card order. Card `i` goes to seat `i % 4` (13 rounds of
//! `0, 1, 2, 3`), and each hand is sorted in canonical card order.
//! [`Game::new_with_permutation`] (alias [`Game::from_permutation`]),
//! [`Game::from_deck`], and [`Game::deal_with_permutation`] accept explicit
//! deal orders for golden tests.
//!
//! # Example
//!
//! ```
//! use ldlt_hearts::{Action, Config, Game, Phase, Seat};
//!
//! let mut game = Game::new(Config::new(42));
//! assert_eq!(game.phase(), Phase::Passing);
//! assert_eq!(game.current_player(), Some(Seat::One));
//!
//! let hand = *game.hand(Seat::One);
//! let cards = hand.as_slice();
//! let event = game.apply(Action::Pass([cards[0], cards[1], cards[2]])).unwrap();
//! assert_eq!(event.actor, Seat::One);
//! assert_eq!(game.current_player(), Some(Seat::Two));
//! ```
//!
//! # Masked views
//!
//! [`Game::masked_view`] returns a [`MaskedView`] with the viewer's own hand,
//! public state and histories, the viewer's own pending pass, and the viewer's
//! legal moves. Other hands are present only as counts, other pending pass
//! selections are absent, and no seed or RNG state is included.
//!
//! Normal builds are `no_std`; tests use `std` only for the harness.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

mod hash;

pub mod game;
pub mod rules;
pub mod state;
pub mod view;

pub use game::{shuffled_permutation, Game};
pub use rules::{
    is_heart, is_point_card, is_queen_of_spades, points_for_card, Action, DealError, IllegalMove,
    PassDirection, Phase, Reject, Seat, DECK_LEN, DEFAULT_WINNING_SCORE, HAND_SIZE, MAX_HAND_SIZE,
    MAX_LEGAL_MOVES, MAX_TRICKS, PASS_CARD_COUNT, POINTS_PER_HEART, POINTS_QUEEN_OF_SPADES,
    QUEEN_OF_SPADES, TOTAL_HAND_POINTS, TRICKS_PER_HAND,
};
pub use state::{
    Config, Event, Hand, HandResult, LegalActions, MoonRule, MoveList, PassedCards, Trick,
    TrickHistory, TrickPlay, TrickRecord,
};
pub use view::MaskedView;
