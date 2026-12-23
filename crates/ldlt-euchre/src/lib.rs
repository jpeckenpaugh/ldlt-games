//! Deterministic, allocation-free Euchre rules and match state.
//!
//! `ldlt-euchre` implements a four-seat partnership Euchre state machine in
//! `no_std` Rust with fixed-capacity storage. It uses the 24-card Euchre deck
//! from [`ldlt_cards`] (`9` through `A` in four suits) and `SplitMix64` from
//! [`ldlt_rng`] for seeded shuffling.
//!
//! # Rules summary
//!
//! - Seats are `0..=3` clockwise. Seats `0` and `2` form team 0; seats `1`
//!   and `3` form team 1. Partners are `0 <-> 2` and `1 <-> 3`.
//! - Each hand deals five cards to each seat round-robin, reveals an upcard,
//!   and buries three cards.
//! - In [`Phase::OrderUp`], starting left of the dealer, each seat may pass or
//!   order up the upcard. Ordering up makes the upcard's suit trump, gives the
//!   upcard to the dealer (who now has six cards), and moves to
//!   [`Phase::DealerDiscard`] with the caller as maker.
//! - If the dealer passes in round one, [`Phase::CallTrump`] starts left of
//!   the dealer with `calling_round == 2`. Any suit except the upcard's suit
//!   may be called. When `stick_the_dealer` is enabled the dealer may not
//!   pass. If all seats pass and stick-the-dealer is disabled, the hand is
//!   passed out with no score.
//! - After ordering up, the dealer discards one of six cards into the buried
//!   pile (now four cards). The upcard remains recorded for history.
//! - Play starts left of the dealer. Players must follow the effective led
//!   suit if they can. The left bower (the jack of the same-color suit as
//!   trump) counts as trump. The right bower is the highest trump, followed by
//!   the left bower, then `A K Q T 9` of trump; trump beats any non-trump, and
//!   the led suit beats off-suit discards.
//! - The maker's team scores 1 point for three or four tricks, 2 for all five
//!   (a march), and the defenders score 2 if the makers take fewer than three
//!   (euchred). The match ends when a team reaches `winning_score`.
//!
//! # Deterministic dealing
//!
//! [`shuffled_permutation`] constructs [`ldlt_cards::Deck::euchre`] in
//! canonical ascending order, shuffles it in place with
//! [`ldlt_cards::Deck::shuffle`] using `SplitMix64::new(seed)` (descending
//! Fisher-Yates), and returns the resulting 24-card slice order. From that
//! permutation:
//!
//! - card `i` for `i` in `0..20` goes to seat `i % 4` (five rounds of
//!   `0,1,2,3`), and each hand is sorted in canonical card order
//!   (`Clubs`, `Diamonds`, `Hearts`, `Spades`, then `9..A`),
//! - index `20` is the upcard,
//! - indices `21..24` are the three buried cards.
//!
//! [`Game::new_with_permutation`] and [`Game::deal_with_permutation`] accept
//! an explicit permutation for golden vectors and scripted conformance tests.
//!
//! # Example
//!
//! ```
//! use ldlt_euchre::{Action, Config, Game, Phase, Seat};
//!
//! let mut game = Game::new(Config::new(42));
//! assert_eq!(game.phase(), Phase::OrderUp);
//! assert_eq!(game.current_player(), Some(Seat::One));
//! let event = game.apply(Action::OrderUp).unwrap();
//! assert_eq!(event.actor, Seat::One);
//! assert_eq!(game.phase(), Phase::DealerDiscard);
//! assert_eq!(game.maker(), Some(Seat::One));
//! assert_eq!(game.hand(Seat::Zero).len(), 6);
//! ```
//!
//! # Masked views
//!
//! [`Game::masked_view`] returns a [`MaskedView`] that contains the viewer's
//! own hand, public state and histories, and the viewer's legal moves, while
//! other hands are represented only by counts and buried cards only by count.
//! No seed or RNG state is included.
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
    effective_suit, is_left_bower, is_right_bower, non_trump_strength, trick_strength,
    trump_strength, Action, DealError, IllegalMove, Phase, Reject, Seat, Team,
    DEFAULT_WINNING_SCORE, EUCHRE_DECK_LEN, HAND_SIZE, MAX_BIDDING_HISTORY, MAX_HAND_SIZE,
    MAX_LEGAL_MOVES, MAX_TRICKS, TRICKS_PER_HAND,
};
pub use state::{
    BidAction, BidRecord, BiddingHistory, Config, Event, Hand, HandResult, MoveList, Rules,
    ScoredHand, Trick, TrickHistory, TrickPlay, TrickRecord,
};
pub use view::MaskedView;
