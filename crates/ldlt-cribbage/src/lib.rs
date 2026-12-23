//! Deterministic, allocation-free two-player standard Cribbage.
//!
//! `ldlt-cribbage` implements a two-seat standard Cribbage state machine in
//! `no_std` Rust with fixed-capacity storage. It uses the standard 52-card
//! deck from [`ldlt_cards`] and `SplitMix64` from [`ldlt_rng`] for seeded
//! shuffling.
//!
//! # Rules summary
//!
//! - **Seats and dealer**: seats `0` and `1`. The dealer alternates each hand;
//!   the first dealer is configurable ([`Config::first_dealer`], default
//!   [`Seat::Zero`]). The non-dealer is the other seat.
//! - **Deal**: six cards to each player, one at a time starting with the
//!   non-dealer, then each hand is sorted canonically. The starter (cut card)
//!   is the next card in the shuffled deck, but it is revealed only after
//!   both players discard.
//! - **Discard** ([`Phase::Discard`]): the non-dealer discards two cards to
//!   the dealer's crib first, then the dealer discards two, via
//!   [`Action::Discard`]. Each player keeps four cards. The crib is owned by
//!   the dealer and hidden from both players while cards are being played.
//! - **Starter and heels**: after both discards the starter is turned up. If
//!   it is a jack, the dealer immediately scores 2 for "his heels".
//! - **Pegging** ([`Phase::Pegging`]): the non-dealer leads and players
//!   alternate [`Action::PlayCard`], with a running count starting at 0 that
//!   may never exceed 31. A player with no card that fits must take
//!   [`Action::Go`]. Once a player has said go, they are skipped for the rest
//!   of that count; the other player continues playing. The count ends when a
//!   player reaches exactly 31 or both players cannot play (both have said go,
//!   or the other player is out of cards). It then resets to 0, and the player
//!   who laid the last card leads the next count. Play continues until all
//!   eight cards have been played; if one player runs out first, the other
//!   continues alone.
//! - **Pegging scores**: exactly 15 scores 2; exactly 31 scores 2 (this
//!   includes the last-card point, so 31 never scores an extra 1); pairs score
//!   2, three of a kind 6, four of a kind 12; a run scores its length using
//!   the longest consecutive-rank suffix of three or more cards in the
//!   current count; the last card of a count that ends below 31 scores 1 for
//!   the player who laid it.
//! - **Show** ([`Phase::Show`]): starting with the non-dealer's hand, then
//!   the dealer's hand, then the dealer's crib, [`Action::CountNext`] scores
//!   each stage automatically (no muggins). Hands consist of the four kept
//!   cards plus the shared starter. Fifteens score 2 each; pairs, runs, and
//!   flushes follow standard Cribbage; nobs scores 1 only in a hand, never in
//!   the crib; a hand flush scores 4 or 5, while a crib flush scores only 5
//!   when all five cards match. See [`score_hand`] and [`score_crib`].
//! - **Match end**: the match ends immediately when a player's score reaches
//!   or exceeds the winning score (default 121, configurable). This can happen
//!   on heels, during pegging, or on any show stage. Remaining cards and show
//!   stages are not played, and [`HandResult`] records the components counted
//!   so far and `stages_counted`.
//!
//! # Deterministic dealing
//!
//! [`shuffled_permutation`] takes [`ldlt_cards::Deck::standard`] in canonical
//! order, shuffles it in place with [`ldlt_cards::Deck::shuffle`] using
//! `SplitMix64::new(seed)`, and returns the 52-card slice order. Index `i` in
//! `0..12` is dealt to the non-dealer when `i` is even and to the dealer when
//! `i` is odd; index `12` is the starter; indices `13..52` are unused.
//! [`Game::new_with_permutation`], [`Game::from_permutation`],
//! [`Game::from_deck`], [`Game::start_next_hand_with_permutation`], and
//! [`Game::deal_with_permutation`] accept explicit deck orders for golden
//! vectors and conformance tests.
//!
//! # Example
//!
//! ```
//! use ldlt_cribbage::{Action, Config, Game, Phase, Seat};
//!
//! let mut game = Game::new(Config::new(42));
//! assert_eq!(game.phase(), Phase::Discard);
//! assert_eq!(game.dealer(), Seat::Zero);
//! assert_eq!(game.current_player(), Some(Seat::One)); // non-dealer discards first
//! assert_eq!(game.hand(Seat::One).len(), 6);
//!
//! let non_dealer_cards = *game.hand(Seat::One);
//! let first = non_dealer_cards.as_slice()[0];
//! let second = non_dealer_cards.as_slice()[1];
//! let event = game.apply(Action::Discard(first, second)).unwrap();
//! assert_eq!(event.phase_after, Phase::Discard);
//! assert_eq!(game.current_player(), Some(Seat::Zero));
//! assert_eq!(game.crib().len(), 2);
//! ```
//!
//! # Masked views
//!
//! [`Game::masked_view`] returns a [`MaskedView`] containing the viewer's own
//! cards, public state and pegging history, and the viewer's legal moves.
//! Opponent cards and crib contents are hidden until they are revealed in the
//! show, and no seed or remaining deck order is included.
//!
//! Normal builds are `no_std`; tests use `std` only for the harness.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

mod hash;

pub mod game;
pub mod rules;
pub mod scoring;
pub mod state;
pub mod view;

pub use game::{shuffled_permutation, Game};
pub use rules::{
    card_value, is_heels, Action, DealError, IllegalMove, Phase, Player, Reject, Seat, ShowStage,
    CRIB_SIZE, DECK_LEN, DEFAULT_WINNING_SCORE, HAND_SIZE, KEPT_HAND_SIZE, MAX_HAND_SIZE,
    MAX_LEGAL_MOVES, MAX_PEG_PLAYS, STARTER_INDEX,
};
pub use scoring::{score_crib, score_hand, HandScore, SCORING_CARDS};
pub use state::{
    Config, Event, Hand, HandResult, LegalActions, MoveList, PegPlay, PeggingHistory, Rules,
};
pub use view::MaskedView;
