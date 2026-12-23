//! Deterministic, allocation-free single-player Blackjack.
//!
//! The crate implements one player against a dealer from a seeded multi-deck
//! shoe. It owns the rules and state machine only: no UI, no bankroll, no
//! operating-system randomness, and no heap allocation.
//!
//! # Rules
//!
//! - **Shoe**: 1 to 8 standard 52-card decks in one fixed-capacity shoe
//!   ([`MAX_SHOE_CARDS`] = 416 cards). The shoe is shuffled with
//!   [`ldlt_cards::shuffle`] and a seeded [`ldlt_rng::SplitMix64`].
//! - **Deal order**: player first card, dealer upcard, player second card,
//!   dealer hole card. The top of the shoe is the end of the remaining slice.
//! - **Totals**: aces count 1 or 11; [`hand_value`] reports the best total
//!   not over 21 when one exists, plus whether an ace is still counted as 11.
//! - **Naturals**: a two-card 21 is a natural blackjack and settles
//!   immediately after the deal. Dealer naturals beat non-natural hands and
//!   push against player naturals. A 21 made after a hit is an ordinary 21.
//! - **Player actions**: [`Action::Hit`], [`Action::Stand`], and, when enabled
//!   by [`GameConfig`], [`Action::DoubleDown`] on the first two cards.
//! - **Dealer**: stands on all 17s by default (S17); [`DealerRule::HitsSoft17`]
//!   selects H17. Dealer play runs automatically during settlement.
//! - **Busts**: a player bust loses immediately and the dealer does not draw.
//! - **Cut card**: before a hand is dealt, the shoe is rebuilt and reshuffled
//!   from all configured decks when fewer than `cut_card` cards remain, or
//!   fewer than four cards remain to complete the deal. If the shoe ever runs
//!   out during a hand, it is rebuilt and reshuffled on the spot. Every
//!   shuffle consumes draws from the game's single [`ldlt_rng::SplitMix64`]
//!   stream.
//! - **Settlement**: [`Outcome`] names the result; no chip balance is kept.
//!   Splitting is out of scope and a hand is always a single player hand.
//!
//! # Determinism and views
//!
//! [`Game`] is a pure function of its configuration and the actions applied.
//! [`Game::state_hash`] is FNV-1a 64 over a canonical byte encoding of the
//! complete state, including all cards, the remaining shoe order, the RNG
//! state, and counters.
//!
//! [`Game::masked_view`] (also [`Game::player_view`]) returns a [`PlayerView`]
//! that exposes the player's hand, the dealer upcard, card counts, and the
//! number of cards left in the shoe. It never contains the dealer hole card,
//! the seed, or the remaining shoe order. The full state is available through
//! [`Game::dealer_hand`], [`Game::shoe`], and [`Game::rng_state`].
//!
//! ```
//! use ldlt_blackjack::{Action, Event, Game, GameConfig, Outcome, Status};
//!
//! let mut game = Game::new(GameConfig::new(0)).unwrap();
//! assert_eq!(game.status(), Status::PlayerTurn);
//! assert_eq!(game.player_hand().cards().len(), 2);
//! assert_eq!(game.dealer_hand().cards().len(), 2);
//! assert_eq!(game.dealer_upcard().index(), 12);
//!
//! let view = game.masked_view();
//! assert_eq!(view.dealer_card_count(), 2);
//! assert_eq!(view.dealer_upcard(), game.dealer_upcard());
//!
//! let event = game.apply(Action::Stand).unwrap();
//! assert!(matches!(event, Event::Stand { .. }));
//! assert!(matches!(
//!     game.outcome(),
//!     Some(Outcome::PlayerWin | Outcome::Push | Outcome::DealerWin)
//! ));
//! ```
//!
//! Normal builds are `no_std`; tests use `std` only for the harness.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod config;
pub mod game;
pub mod hand;
pub mod hash;
pub mod shoe;

pub use config::{ConfigError, DealerRule, GameConfig, DEFAULT_CUT_CARD, MAX_DECKS, MIN_DECKS};
pub use game::{Action, Event, Game, LegalActions, Outcome, PlayerView, Reject, Status};
pub use hand::{card_value, hand_value, Hand, HandValue, MAX_HAND_CARDS};
pub use hash::{fnv1a64, Fnv1a64};
pub use shoe::{Shoe, MAX_SHOE_CARDS};
