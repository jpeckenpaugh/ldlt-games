//! Deterministic FNV-1a hashing over the complete canonical game state.

use crate::game::Game;
use crate::rules::{Phase, Seat, ShowStage};
use crate::scoring::HandScore;
use crate::state::{Hand, HandResult, PeggingHistory};

/// Incremental FNV-1a 64-bit hasher.
pub(crate) struct Fnv1a64 {
    hash: u64,
}

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

impl Fnv1a64 {
    pub(crate) const fn new() -> Self {
        Self {
            hash: FNV_OFFSET_BASIS,
        }
    }

    pub(crate) fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.hash ^= u64::from(byte);
            self.hash = self.hash.wrapping_mul(FNV_PRIME);
        }
    }

    pub(crate) fn write_u8(&mut self, value: u8) {
        self.write(&[value]);
    }

    pub(crate) fn write_bool(&mut self, value: bool) {
        self.write_u8(u8::from(value));
    }

    pub(crate) fn write_u16(&mut self, value: u16) {
        self.write(&value.to_le_bytes());
    }

    pub(crate) fn write_u32(&mut self, value: u32) {
        self.write(&value.to_le_bytes());
    }

    pub(crate) fn write_u64(&mut self, value: u64) {
        self.write(&value.to_le_bytes());
    }

    pub(crate) fn write_option_seat(&mut self, value: Option<Seat>) {
        match value {
            None => self.write_u8(0),
            Some(seat) => self.write_u8(seat.index() + 1),
        }
    }

    pub(crate) fn finish(self) -> u64 {
        self.hash
    }
}

fn phase_tag(phase: Phase) -> u8 {
    match phase {
        Phase::Discard => 0,
        Phase::Pegging => 1,
        Phase::Show => 2,
        Phase::HandComplete => 3,
    }
}

fn show_stage_tag(stage: Option<ShowStage>) -> u8 {
    match stage {
        None => 0,
        Some(ShowStage::NonDealerHand) => 1,
        Some(ShowStage::DealerHand) => 2,
        Some(ShowStage::Crib) => 3,
    }
}

fn hash_hand(hasher: &mut Fnv1a64, hand: &Hand) {
    hasher.write_u8(hand.len() as u8);
    for &card in hand.as_slice() {
        hasher.write_u8(card.index());
    }
}

fn hash_score(hasher: &mut Fnv1a64, score: &HandScore) {
    hasher.write_u8(score.fifteens);
    hasher.write_u8(score.pairs);
    hasher.write_u8(score.runs);
    hasher.write_u8(score.flush);
    hasher.write_u8(score.nobs);
    hasher.write_u8(score.total);
}

fn hash_u8_pair(hasher: &mut Fnv1a64, pair: [u8; 2]) {
    hasher.write_u8(pair[0]);
    hasher.write_u8(pair[1]);
}

fn hash_pegging(hasher: &mut Fnv1a64, pegging: &PeggingHistory) {
    hasher.write_u8(pegging.len() as u8);
    for play in pegging.as_slice() {
        hasher.write_u8(play.player.index());
        hasher.write_u8(play.card.index());
        hasher.write_u8(play.count);
        hasher.write_bool(play.fifteen);
        hasher.write_bool(play.thirty_one);
        hasher.write_u8(play.pairs);
        hasher.write_u8(play.runs);
        hasher.write_u8(play.last_card);
        hasher.write_u8(play.points);
    }
}

fn hash_hand_result(hasher: &mut Fnv1a64, result: &HandResult) {
    hasher.write_u8(result.dealer.index());
    hasher.write_u8(result.starter.index());
    hasher.write_u8(result.heels);
    hash_u8_pair(hasher, result.pegging_points);
    hash_u8_pair(hasher, result.pegging_fifteens);
    hash_u8_pair(hasher, result.pegging_thirty_ones);
    hash_u8_pair(hasher, result.pegging_pairs);
    hash_u8_pair(hasher, result.pegging_runs);
    hash_u8_pair(hasher, result.pegging_last_card);
    for score in &result.hand_scores {
        hash_score(hasher, score);
    }
    hash_score(hasher, &result.crib_score);
    hasher.write_u8(result.crib_owner.index());
    for points in result.points_this_hand {
        hasher.write_u16(points);
    }
    for score in result.final_scores {
        hasher.write_u16(score);
    }
    hasher.write_option_seat(result.winner);
    hasher.write_bool(result.game_over);
    hasher.write_u8(result.stages_counted);
}

pub(crate) fn game_state_hash(game: &Game) -> u64 {
    let mut hasher = Fnv1a64::new();
    hasher.write(b"ldlt-cribbage:state:v1");

    let config = game.config();
    hasher.write_u64(config.seed);
    hasher.write_u16(config.winning_score);
    hasher.write_u8(config.first_dealer.index());

    hasher.write_u64(game.seed());
    hasher.write_u32(game.hand_number());
    hasher.write_u8(phase_tag(game.phase()));
    hasher.write_u8(show_stage_tag(game.show_stage()));
    hasher.write_u8(game.dealer().index());
    hasher.write_option_seat(game.current_player());
    hasher.write_u8(game.raw_starter().index());
    hasher.write_u8(game.running_count());
    hasher.write_u8(game.round_start());
    hasher.write_option_seat(game.round_last_player());

    let go_flags = game.go_flags();
    hasher.write_bool(go_flags[0]);
    hasher.write_bool(go_flags[1]);
    let discarded = game.discarded_flags();
    hasher.write_bool(discarded[0]);
    hasher.write_bool(discarded[1]);

    for score in game.scores() {
        hasher.write_u16(score);
    }
    for hand in game.hands() {
        hash_hand(&mut hasher, hand);
    }
    for hand in game.kept_hands() {
        hash_hand(&mut hasher, hand);
    }
    hash_hand(&mut hasher, game.crib());
    hash_pegging(&mut hasher, game.pegging_history());

    match game.hand_result() {
        None => hasher.write_u8(0),
        Some(result) => {
            hasher.write_u8(1);
            hash_hand_result(&mut hasher, &result);
        }
    }

    hasher.write_option_seat(game.winner());
    hasher.finish()
}
