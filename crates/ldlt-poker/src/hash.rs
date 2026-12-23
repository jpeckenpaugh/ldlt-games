//! FNV-1a 64-bit hashing for canonical full-state identity.
//!
//! FNV-1a is deterministic, dependency-free, and suitable for replay
//! identity and regression checks. It is not a cryptographic hash and must
//! not be used for security.

use core::fmt;

use crate::game::Game;
use crate::rules::{Phase, Seat};
use crate::state::HandResult;

/// FNV-1a 64-bit offset basis.
pub const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;

/// FNV-1a 64-bit prime.
pub const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// State-hash encoding version. Incremented when the canonical encoding
/// changes.
pub const STATE_HASH_VERSION: u8 = 1;

/// Incremental FNV-1a 64-bit hasher.
#[derive(Clone, Copy, Debug)]
pub struct Fnv1a64 {
    hash: u64,
}

impl Fnv1a64 {
    /// Starts a new hash at [`FNV_OFFSET_BASIS`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            hash: FNV_OFFSET_BASIS,
        }
    }

    /// Adds bytes to the hash.
    pub fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.hash ^= u64::from(*byte);
            self.hash = self.hash.wrapping_mul(FNV_PRIME);
        }
    }

    /// Adds one byte to the hash.
    pub fn write_u8(&mut self, value: u8) {
        self.write(&[value]);
    }

    /// Adds a little-endian `u32` to the hash.
    pub fn write_u32(&mut self, value: u32) {
        self.write(&value.to_le_bytes());
    }

    /// Adds a little-endian `u64` to the hash.
    pub fn write_u64(&mut self, value: u64) {
        self.write(&value.to_le_bytes());
    }

    /// Finishes and returns the hash.
    #[must_use]
    pub const fn finish(self) -> u64 {
        self.hash
    }
}

impl Default for Fnv1a64 {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Write for Fnv1a64 {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        self.write(value.as_bytes());
        Ok(())
    }
}

/// Hashes a byte slice with FNV-1a 64 in one call.
#[must_use]
pub fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut hasher = Fnv1a64::new();
    hasher.write(bytes);
    hasher.finish()
}

fn write_seat(hasher: &mut Fnv1a64, seat: Seat) {
    hasher.write_u8(seat.index() as u8);
}

fn write_optional_seat(hasher: &mut Fnv1a64, seat: Option<Seat>) {
    match seat {
        Some(seat) => {
            hasher.write_u8(1);
            write_seat(hasher, seat);
        }
        None => hasher.write_u8(0),
    }
}

fn write_card(hasher: &mut Fnv1a64, card: ldlt_cards::Card) {
    hasher.write_u8(card.index());
}

fn write_hand_result(hasher: &mut Fnv1a64, result: &HandResult) {
    hasher.write_u32(result.hand_number);
    hasher.write_u32(result.pot);
    hasher.write_u32(result.awards[0]);
    hasher.write_u32(result.awards[1]);
    write_optional_seat(hasher, result.folded);
    write_optional_seat(hasher, result.odd_chip);
    match result.showdown {
        None => hasher.write_u8(0),
        Some(showdown) => {
            hasher.write_u8(1);
            for card in showdown.board {
                write_card(hasher, card);
            }
            for hand in showdown.hands {
                write_seat(hasher, hand.seat);
                write_card(hasher, hand.hole_cards[0]);
                write_card(hasher, hand.hole_cards[1]);
                hasher.write_u8(hand.value.category().index());
                for kicker in hand.value.kickers() {
                    hasher.write_u8(kicker);
                }
                for card in hand.best_five {
                    write_card(hasher, card);
                }
            }
        }
    }
}

/// Computes the canonical full-state FNV-1a hash for `game`.
///
/// The byte encoding is documented on
/// [`Game::state_hash`](crate::Game::state_hash) and in `docs/POKER.md`.
pub(crate) fn game_state_hash(game: &Game) -> u64 {
    let mut hasher = Fnv1a64::new();
    hasher.write(b"LDLTPOKER");
    hasher.write_u8(STATE_HASH_VERSION);

    let config = game.config();
    hasher.write_u64(config.seed());
    hasher.write_u32(config.starting_stack());
    hasher.write_u32(config.small_blind());
    hasher.write_u32(config.big_blind());
    hasher.write_u32(config.small_bet());
    hasher.write_u32(config.big_bet());
    hasher.write_u8(config.max_raises());

    hasher.write_u32(game.hand_number());
    hasher.write_u64(game.hand_seed());
    hasher.write_u64(game.rng_state());
    write_seat(&mut hasher, game.button());
    hasher.write_u8(game.street().index());
    match game.phase() {
        Phase::Betting(street) => {
            hasher.write_u8(0);
            hasher.write_u8(street.index());
        }
        Phase::HandComplete => {
            hasher.write_u8(1);
            hasher.write_u8(0);
        }
    }
    match game.current_player() {
        Some(seat) => {
            hasher.write_u8(1);
            write_seat(&mut hasher, seat);
        }
        None => hasher.write_u8(0),
    }

    let board = game.board();
    hasher.write_u8(board.len() as u8);
    for &card in board {
        write_card(&mut hasher, card);
    }

    let players = game.players();
    for player in &players {
        let hole = player.hole_cards();
        write_card(&mut hasher, hole[0]);
        write_card(&mut hasher, hole[1]);
    }

    let deck = game.remaining_deck();
    hasher.write_u8(deck.len() as u8);
    for &card in deck {
        write_card(&mut hasher, card);
    }

    for player in &players {
        hasher.write_u32(player.stack());
        hasher.write_u32(player.committed());
        hasher.write_u32(player.street_committed());
        hasher.write_u8(u8::from(player.is_folded()));
    }

    let betting = game.betting_state();
    hasher.write_u32(betting.current_bet);
    hasher.write_u8(betting.bet_units);
    hasher.write_u8(u8::from(betting.needs_to_act[0]));
    hasher.write_u8(u8::from(betting.needs_to_act[1]));

    match game.hand_result() {
        None => hasher.write_u8(0),
        Some(result) => {
            hasher.write_u8(1);
            write_hand_result(&mut hasher, &result);
        }
    }

    hasher.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::fmt::Write as _;

    #[test]
    fn fnv_vectors() {
        assert_eq!(fnv1a64(b""), FNV_OFFSET_BASIS);
        assert_eq!(fnv1a64(b"a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(fnv1a64(b"foobar"), 0x8594_4171_f739_67e8);
    }

    #[test]
    fn writer_matches_slice_and_primitives_are_little_endian() {
        let mut hasher = Fnv1a64::new();
        write!(&mut hasher, "foobar").unwrap();
        assert_eq!(hasher.finish(), fnv1a64(b"foobar"));

        let mut bytes = Fnv1a64::new();
        bytes.write_u8(0x12);
        bytes.write_u32(0x3456_789a);
        bytes.write_u64(0xbcde_f012_3456_789a);
        let mut expected = Fnv1a64::new();
        expected.write(&[0x12]);
        expected.write(&0x3456_789au32.to_le_bytes());
        expected.write(&0xbcde_f012_3456_789au64.to_le_bytes());
        assert_eq!(bytes.finish(), expected.finish());
        assert_eq!(Fnv1a64::default().finish(), FNV_OFFSET_BASIS);
    }
}
