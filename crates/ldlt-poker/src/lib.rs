//! Deterministic, allocation-free heads-up fixed-limit Texas Hold'em.
//!
//! `ldlt-poker` is a clean-room, `no_std` two-player Texas Hold'em engine
//! built on [`ldlt_cards`] and [`ldlt_rng`]. It owns the rules, hand
//! evaluator, betting state machine, chip accounting, masked views, and
//! canonical state hashing. It performs no I/O, uses no heap allocation, and
//! never touches ambient randomness.
//!
//! # Scope
//!
//! - **Heads-up only**: two seats, [`Seat::Zero`] and [`Seat::One`]. No
//!   multi-way pots, side pots, or split-pot side chips beyond the documented
//!   odd-chip rule.
//! - **Fixed-limit betting** with four streets: [`Street::Preflop`],
//!   [`Street::Flop`], [`Street::Turn`], [`Street::River`]. Small bet on
//!   preflop/flop, big bet on turn/river.
//! - **Actions**: [`Action::Fold`], [`Action::Check`], [`Action::Call`],
//!   [`Action::Bet`], [`Action::Raise`], and [`Action::NextHand`].
//! - **Limits**: no-limit, pot-limit, straddles, ante, insurance, run-it-twice,
//!   and multi-table/match tournament structure are out of scope. A match
//!   ends when one seat has no chips after a settled hand.
//! - **Hand evaluation**: best five of seven cards, high card through
//!   straight flush, with wheel `A-2-3-4-5`, kickers, and split ties.
//!
//! # Defaults and betting order
//!
//! [`Config::new`] uses starting stacks of 200, blinds 1/2, fixed-limit bets
//! 1/2 (small/big), and a per-street cap of 4 bet units. Seat 0 starts on the
//! button; the button rotates every hand.
//!
//! - The button posts the small blind and acts first preflop.
//! - The non-button posts the big blind and acts first on the flop, turn, and
//!   river.
//! - The preflop big blind counts as bet unit 1 (the opening bet). An opening
//!   postflop bet counts as unit 1. Each raise adds the street bet size and
//!   one unit. With the default cap of 4, there can be at most three raises
//!   after the opening bet/blind (four bet units total per street).
//! - A raise must be a full raise increment. A short stack may call all-in
//!   for less than `to_call` (any opponent excess is returned immediately)
//!   and may not make a short raise or short opening bet.
//! - [`Action::Fold`] is always legal on the actor's turn. When a hand ends
//!   by fold, the winner's uncalled current-street excess is returned and the
//!   matched pot is awarded to the winner.
//! - When either player is all-in and the wager is matched, betting stops,
//!   the remaining board is run out with standard burns, and the hand goes
//!   to showdown. Facing an all-in wager the opponent may only fold or call.
//! - Ties split the pot. An odd chip, if one could exist, goes to the
//!   non-button seat (first seat left of the button). With equal starting
//!   stacks and matched heads-up contributions every showdown pot is even, so
//!   the odd-chip rule is defended in code and unit-tested but unreachable in
//!   ordinary play.
//!
//! # Deterministic deal
//!
//! A standard 52-card [`ldlt_cards::Deck`] is shuffled with
//! [`ldlt_cards::Deck::shuffle`] using `SplitMix64::new(seed)` and dealt from
//! the top (end) of the deck:
//!
//! 1. Button/SB hole card, BB hole card, button/SB second card, BB second
//!    card.
//! 2. Before the flop, turn, and river one burn card is discarded, then the
//!    board cards for that street are dealt (3, 1, 1).
//!
//! A hand therefore consumes 12 cards from the top of the deck (4 hole, 3
//! burns, 5 board), leaving 40 undealt cards. Burn cards are hidden,
//! deterministic, and never enter the board or any view.
//!
//! [`Game::from_deck`] and [`Game::from_permutation`] accept an explicit
//! bottom-to-top deck for golden tests; passing
//! [`shuffled_deck`]`(config.seed)` reproduces [`Game::new`] exactly.
//! [`Game::start_next_hand`] takes an explicit next seed, while
//! [`Action::NextHand`] derives one with [`hand_seed_for`].
//!
//! # Masked views
//!
//! [`Game::masked_view`] returns a [`MaskedView`] for one seat. It contains
//! the viewer's own hole cards, the public board, stacks, pot, betting state,
//! legal actions, and a redacted [`MaskedResult`]. Opponent hole cards are
//! never stored in it: they appear only as a count and
//! [`HoleCardView::Hidden`] sentinels. The shuffle seed, RNG state, burn
//! cards, and remaining deck order are absent as well.
//!
//! # State hash
//!
//! [`Game::state_hash`] is FNV-1a 64 over a canonical encoding of the complete
//! state, including hidden cards and deck order. It is deterministic across
//! targets and suitable for replay checks, not for security.
//!
//! # Example
//!
//! ```
//! use ldlt_poker::{
//!     best_five, Action, Config, Event, Game, HandCategory, Seat, Street,
//! };
//!
//! let mut game = Game::new(Config::new(7)).unwrap();
//! assert_eq!(game.hand_number(), 1);
//! assert_eq!(game.button(), Seat::Zero);
//! assert_eq!(game.current_player(), Some(Seat::Zero));
//!
//! // Button calls the extra chip; big blind checks.
//! game.apply(Action::Call).unwrap();
//! let event = game.apply(Action::Check).unwrap();
//! assert!(matches!(event, Event::Check { street_complete: true, .. }));
//! assert_eq!(game.street(), Street::Flop);
//! assert_eq!(game.board().len(), 3);
//! assert_eq!(game.current_player(), Some(Seat::One));
//!
//! // The masked view for seat 0 exposes only seat 0's hole cards.
//! let view = game.masked_view(Seat::Zero);
//! assert_eq!(view.hole_cards(), game.hole_cards(Seat::Zero));
//! assert!(view.opponent_hole_cards().iter().all(|c| c.is_hidden()));
//! assert!(view.opponent_hole_count == 2);
//!
//! // Evaluate any five cards.
//! let cards = [
//!     ldlt_cards::Card::new(ldlt_cards::Rank::Ace, ldlt_cards::Suit::Spades),
//!     ldlt_cards::Card::new(ldlt_cards::Rank::King, ldlt_cards::Suit::Spades),
//!     ldlt_cards::Card::new(ldlt_cards::Rank::Queen, ldlt_cards::Suit::Spades),
//!     ldlt_cards::Card::new(ldlt_cards::Rank::Jack, ldlt_cards::Suit::Spades),
//!     ldlt_cards::Card::new(ldlt_cards::Rank::Ten, ldlt_cards::Suit::Spades),
//! ];
//! let best = best_five(&cards).unwrap();
//! assert_eq!(best.value.category(), HandCategory::StraightFlush);
//! ```
//!
//! Normal builds are `no_std`; tests use `std` only for the harness.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod config;
pub mod evaluate;
pub mod game;
pub mod hash;
pub mod rules;
pub mod state;
pub mod view;

pub use config::{
    Config, ConfigError, SetupError, DEFAULT_BIG_BET, DEFAULT_BIG_BLIND, DEFAULT_MAX_RAISES,
    DEFAULT_SMALL_BET, DEFAULT_SMALL_BLIND, DEFAULT_STARTING_STACK,
};
pub use evaluate::{
    best_five, evaluate, evaluate_five, evaluate_seven, BestFive, HandCategory, HandValue,
    MAX_EVALUATED_CARDS, MIN_EVALUATED_CARDS,
};
pub use game::{hand_seed_for, shuffled_deck, Game};
pub use hash::{fnv1a64, Fnv1a64, FNV_OFFSET_BASIS, FNV_PRIME, STATE_HASH_VERSION};
pub use rules::{
    Action, BettingState, IllegalMove, LegalActions, Phase, Reject, Seat, Street, MAX_LEGAL_ACTIONS,
};
pub use state::{Event, HandResult, Player, Showdown, ShowdownHand};
pub use view::{HoleCardView, MaskedResult, MaskedView};
