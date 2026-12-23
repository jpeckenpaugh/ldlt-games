//! Deterministic FNV-1a hashing over the complete canonical game state.

use crate::game::Game;
use crate::rules::{PassDirection, Phase, Seat};
use crate::state::{HandResult, MoonRule, PassedCards};

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

struct Fnv1a64 {
    hash: u64,
}

impl Fnv1a64 {
    const fn new() -> Self {
        Self {
            hash: FNV_OFFSET_BASIS,
        }
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.hash ^= u64::from(byte);
            self.hash = self.hash.wrapping_mul(FNV_PRIME);
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.write(&[value]);
    }

    fn write_bool(&mut self, value: bool) {
        self.write_u8(u8::from(value));
    }

    fn write_u16(&mut self, value: u16) {
        self.write(&value.to_le_bytes());
    }

    fn write_u32(&mut self, value: u32) {
        self.write(&value.to_le_bytes());
    }

    fn write_u64(&mut self, value: u64) {
        self.write(&value.to_le_bytes());
    }

    fn write_option_seat(&mut self, value: Option<Seat>) {
        match value {
            None => self.write_u8(0),
            Some(seat) => self.write_u8(seat.index() + 1),
        }
    }

    const fn finish(self) -> u64 {
        self.hash
    }
}

fn phase_tag(phase: Phase) -> u8 {
    match phase {
        Phase::Passing => 0,
        Phase::Playing => 1,
        Phase::HandComplete => 2,
    }
}

fn pass_direction_tag(direction: PassDirection) -> u8 {
    match direction {
        PassDirection::Left => 0,
        PassDirection::Right => 1,
        PassDirection::Across => 2,
        PassDirection::Hold => 3,
    }
}

fn moon_rule_tag(rule: MoonRule) -> u8 {
    match rule {
        MoonRule::AddToOpponents => 0,
        MoonRule::AddToShooter => 1,
    }
}

fn hash_hand_result(hasher: &mut Fnv1a64, result: Option<HandResult>) {
    match result {
        None => hasher.write_u8(0),
        Some(result) => {
            hasher.write_u8(1);
            hasher.write_u32(result.hand_number);
            for points in result.points_taken {
                hasher.write_u8(points);
            }
            for delta in result.score_deltas {
                hasher.write_u16(delta);
            }
            hasher.write_option_seat(result.shooter);
            for score in result.scores {
                hasher.write_u16(score);
            }
            hasher.write_bool(result.match_over);
            hasher.write_option_seat(result.winner);
        }
    }
}

fn hash_passed_cards(hasher: &mut Fnv1a64, passed: Option<PassedCards>) {
    match passed {
        None => hasher.write_u8(0),
        Some(passed) => {
            hasher.write_u8(1);
            for seat in Seat::ALL {
                for card in passed.by_seat[seat.index() as usize] {
                    hasher.write_u8(card.index());
                }
            }
        }
    }
}

pub(crate) fn game_state_hash(game: &Game) -> u64 {
    let mut hasher = Fnv1a64::new();
    hasher.write(b"ldlt-hearts:state:v1");

    let config = game.config();
    hasher.write_u64(config.seed);
    hasher.write_u8(config.dealer.index());
    hasher.write_u16(config.winning_score);
    hasher.write_bool(config.passing_enabled);
    hasher.write_u8(pass_direction_tag(config.first_pass_direction));
    hasher.write_u32(config.max_hands);
    hasher.write_u8(moon_rule_tag(config.moon_rule));

    hasher.write_u64(game.seed());
    hasher.write_u32(game.hand_number());
    hasher.write_u8(phase_tag(game.phase()));
    hasher.write_u8(game.dealer().index());
    hasher.write_option_seat(game.leader());
    hasher.write_option_seat(game.current_player());
    hasher.write_u8(pass_direction_tag(game.pass_direction()));
    hasher.write_bool(game.hearts_broken());

    for score in game.scores() {
        hasher.write_u16(score);
    }
    for tricks in game.tricks_won() {
        hasher.write_u8(tricks);
    }
    for points in game.points_taken() {
        hasher.write_u8(points);
    }

    for hand in game.hands() {
        hasher.write_u8(hand.len() as u8);
        for &card in hand.as_slice() {
            hasher.write_u8(card.index());
        }
    }

    let submitted = game.pass_submitted();
    for seat in Seat::ALL {
        let index = seat.index() as usize;
        hasher.write_bool(submitted[index]);
        match game.pending_pass(seat) {
            None => hasher.write_u8(0),
            Some(cards) => {
                hasher.write_u8(3);
                for card in cards {
                    hasher.write_u8(card.index());
                }
            }
        }
    }
    hash_passed_cards(&mut hasher, game.passed_cards());

    let current_trick = game.current_trick();
    hasher.write_u8(current_trick.len() as u8);
    for play in current_trick.as_slice() {
        hasher.write_u8(play.player.index());
        hasher.write_u8(play.card.index());
    }

    let trick_history = game.trick_history();
    hasher.write_u8(trick_history.len() as u8);
    for record in trick_history.as_slice() {
        hasher.write_u8(record.leader.index());
        hasher.write_u8(record.winner.index());
        hasher.write_u8(record.led_suit.index());
        hasher.write_u8(record.points);
        for play in record.plays {
            hasher.write_u8(play.player.index());
            hasher.write_u8(play.card.index());
        }
    }

    hash_hand_result(&mut hasher, game.hand_result());
    hasher.write_option_seat(game.winner());
    hasher.write_bool(game.is_match_over());
    hasher.finish()
}
