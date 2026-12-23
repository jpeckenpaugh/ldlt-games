//! Deterministic, allocation-free four-player partnership Spades rules and
//! match state.
//!
//! `ldlt-spades` implements a four-seat partnership Spades state machine in
//! `no_std` Rust with fixed-capacity storage. It uses the 52-card standard deck
//! from [`ldlt_cards`] and `SplitMix64` from [`ldlt_rng`] for seeded shuffling.
//!
//! # Rules summary
//!
//! - Seats are `0..=3` clockwise. Seats `0` and `2` form team `0`; seats `1`
//!   and `3` form team `1`. Partners are `0 <-> 2` and `1 <-> 3`.
//! - A hand deals all 52 cards, 13 to each seat, sorted in canonical card
//!   order. The initial dealer is [`Config::dealer`] (default seat `0`); each
//!   next hand rotates the dealer clockwise.
//! - Bidding starts left of the dealer and proceeds clockwise. Each seat bids
//!   `0..=13`; `0` is a nil bid. Bids of zero may be disabled with
//!   [`Config::nil_bids_enabled`].
//! - After four bids, the higher partnership total is the contract. Ties go
//!   to the team whose running partnership total first reached the tied final
//!   total during bidding (for an all-zero auction, the team of the seat left
//!   of the dealer).
//! - Play starts left of the dealer. Spades are permanent trump. A player must
//!   follow the led suit if able, and may not lead spades until a spade has
//!   been played unless their hand contains only spades. The highest spade
//!   wins a trick containing a spade; otherwise the highest card of the led
//!   suit wins. The trick winner leads the next trick.
//! - Scoring after thirteen tricks: a team scores `10 * bid` when its non-nil
//!   bidders take at least the team's regular bid, with one bag per overtrick,
//!   and loses `10 * bid` when set. Each nil bidder scores `+100` for zero
//!   tricks or `-100` for one or more tricks. Nil bidders' tricks never count
//!   toward the regular contract or bags. Every ten bags deducts `100` points.
//!   A ten-for-two-hundred bonus is out of scope.
//! - The default winning score is `500`. A match ends when at least one team
//!   reaches it after a hand. If both reach it, the higher score wins and an
//!   equal score ends in [`MatchResult::Tie`].
//!
//! # Deterministic dealing
//!
//! [`shuffled_permutation`] constructs [`ldlt_cards::Deck::standard`] in
//! canonical ascending order, shuffles it in place with [`ldlt_cards::Deck::shuffle`]
//! using `SplitMix64::new(seed)`, and returns the 52-card slice order. Card
//! `i` is dealt to seat `i % 4` and each hand is sorted canonically.
//! [`Game::from_permutation`], [`Game::from_deck`],
//! [`Game::start_next_hand_with_permutation`], [`Game::deal_with_permutation`],
//! and [`Game::deal_with_deck`] support scripted and golden tests.
//!
//! # Example
//!
//! ```
//! use ldlt_spades::{Action, Config, Game, Phase, Seat};
//!
//! let mut game = Game::new(Config::new(42));
//! assert_eq!(game.phase(), Phase::Bidding);
//! assert_eq!(game.current_player(), Some(Seat::One));
//! let event = game.apply(Action::Bid(3)).unwrap();
//! assert_eq!(event.actor, Seat::One);
//! assert_eq!(game.bid(Seat::One), Some(3));
//! assert_eq!(game.current_player(), Some(Seat::Two));
//! ```
//!
//! # Masked views
//!
//! [`Game::masked_view`] returns a [`MaskedView`] that contains the viewer's
//! own hand, public state and histories, and the viewer's legal moves, while
//! other hands are represented only by counts. No seed, deck order, or hidden
//! card identity is included.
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
    trick_winner, Action, DealError, IllegalMove, MatchResult, Phase, Reject, Seat, Team,
    BAGS_PER_PENALTY, BAG_PENALTY, DECK_LEN, DEFAULT_WINNING_SCORE, HAND_SIZE, MAX_BIDS,
    MAX_LEGAL_MOVES, MAX_TRICKS, NIL_BONUS, TRICKS_PER_HAND,
};
pub use state::{
    BidRecord, BiddingHistory, Config, Event, Hand, HandResult, LegalActions, MoveList, NilResult,
    TeamHandScore, Trick, TrickHistory, TrickPlay, TrickRecord,
};
pub use view::MaskedView;
