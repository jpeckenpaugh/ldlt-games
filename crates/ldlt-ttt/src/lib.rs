//! lodolite-ttt — a deterministic `no_std` tic-tac-toe match machine.
//!
//! The crate is split into a tiny state machine and a self-describing contract:
//!
//! - [`game::Game`] owns a best-of-N match and exposes one mutator,
//!   [`game::Game::apply`].
//! - [`round::Round`] owns one 3×3 round.
//! - [`contract`] declares the action vocabulary, manifest, help, and manual.
//! - [`hash`] provides the FNV-1a primitive used by both.
//!
//! Normal builds are `no_std`; tests use `std` only for the harness and
//! convenient string assertions.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod contract;
pub mod game;
pub mod hash;
pub mod round;

pub use contract::{
    contract_fingerprint, write_help, write_manifest, write_manual, ActionSpec, ArgSpec, Contract,
    ABI_VERSION, ACTIONS, ACTION_NEXT_ROUND, ACTION_PLACE, ACTION_RESET, CONTRACT, GAME_NAME,
    MANIFEST, VARIANT, VERSION,
};
pub use game::{
    Action, ConfigError, Game, MatchStatus, Reject, Score, DEFAULT_ROUNDS, MAX_ROUNDS, MIN_ROUNDS,
};
pub use hash::{fnv1a64, Fnv1a64};
pub use round::{Mark, Round, RoundReject, RoundStatus, Square, BOARD_LEN, WIN_LINES};
