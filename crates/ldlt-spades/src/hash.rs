//! Deterministic FNV-1a hashing over the complete canonical game state.

use crate::game::Game;
use crate::rules::{MatchResult, Phase, Seat, Team};
use crate::state::{HandResult, NilResult, TeamHandScore};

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

    fn write_i32(&mut self, value: i32) {
        self.write(&value.to_le_bytes());
    }

    fn write_u64(&mut self, value: u64) {
        self.write(&value.to_le_bytes());
    }

    fn write_option_u8(&mut self, value: Option<u8>) {
        match value {
            None => self.write_u8(0),
            Some(inner) => {
                self.write_u8(1);
                self.write_u8(inner);
            }
        }
    }

    fn write_option_seat(&mut self, value: Option<Seat>) {
        match value {
            None => self.write_u8(0),
            Some(seat) => self.write_u8(seat.index() + 1),
        }
    }

    fn write_option_team(&mut self, value: Option<Team>) {
        match value {
            None => self.write_u8(0),
            Some(team) => self.write_u8(team.index() + 1),
        }
    }

    fn finish(self) -> u64 {
        self.hash
    }
}

const fn phase_tag(phase: Phase) -> u8 {
    match phase {
        Phase::Bidding => 0,
        Phase::Playing => 1,
        Phase::HandComplete => 2,
    }
}

fn write_match_result(hasher: &mut Fnv1a64, result: MatchResult) {
    match result {
        MatchResult::Ongoing => hasher.write_u8(0),
        MatchResult::Win(Team::Zero) => hasher.write_u8(1),
        MatchResult::Win(Team::One) => hasher.write_u8(2),
        MatchResult::Tie => hasher.write_u8(3),
    }
}

fn write_nil_result(hasher: &mut Fnv1a64, result: Option<NilResult>) {
    match result {
        None => hasher.write_u8(0),
        Some(NilResult::Success) => hasher.write_u8(1),
        Some(NilResult::Failed) => hasher.write_u8(2),
    }
}

fn write_team_score(hasher: &mut Fnv1a64, score: &TeamHandScore) {
    hasher.write_u8(score.team.index());
    hasher.write_u8(score.bid);
    hasher.write_u8(score.tricks);
    hasher.write_u8(score.total_tricks);
    hasher.write_bool(score.made);
    hasher.write_i32(score.contract_points);
    hasher.write_u8(score.overtricks);
    hasher.write_i32(score.nil_points);
    hasher.write_i32(score.bag_penalty);
    hasher.write_i32(score.score_delta);
    hasher.write_u16(score.bags_before);
    hasher.write_u16(score.bags_after);
}

fn write_hand_result(hasher: &mut Fnv1a64, result: &HandResult) {
    for bid in result.bids {
        hasher.write_u8(bid);
    }
    for tricks in result.tricks {
        hasher.write_u8(tricks);
    }
    hasher.write_u8(result.contract_team.index());
    hasher.write_u8(result.contract_bid);
    for nil in result.nil_results {
        write_nil_result(hasher, nil);
    }
    for team in &result.teams {
        write_team_score(hasher, team);
    }
    for score in result.scores {
        hasher.write_i32(score);
    }
    write_match_result(hasher, result.match_result);
}

pub(crate) fn game_state_hash(game: &Game) -> u64 {
    let mut hasher = Fnv1a64::new();
    hasher.write(b"ldlt-spades:state:v1");

    let config = game.config();
    hasher.write_i32(config.winning_score);
    hasher.write_bool(config.nil_bids_enabled);
    hasher.write_u64(config.seed);
    hasher.write_u8(config.dealer.index());

    hasher.write_u64(game.seed());
    hasher.write_u32(game.hand_number());
    hasher.write_u8(phase_tag(game.phase()));
    hasher.write_u8(game.dealer().index());
    hasher.write_option_seat(game.leader());
    hasher.write_option_seat(game.current_player());

    for bid in game.bids() {
        hasher.write_option_u8(*bid);
    }
    hasher.write_option_team(game.contract_team());
    hasher.write_option_u8(game.contract_bid());

    for score in game.scores() {
        hasher.write_i32(score);
    }
    for bags in game.bags() {
        hasher.write_u16(bags);
    }
    for tricks in game.tricks_by_seat() {
        hasher.write_u8(tricks);
    }
    hasher.write_bool(game.spades_broken());

    for hand in game.hands() {
        hasher.write_u8(hand.len() as u8);
        for &card in hand.as_slice() {
            hasher.write_u8(card.index());
        }
    }

    let bidding = game.bidding_history();
    hasher.write_u8(bidding.len() as u8);
    for record in bidding.as_slice() {
        hasher.write_u8(record.player.index());
        hasher.write_u8(record.bid);
    }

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
        for play in record.plays {
            hasher.write_u8(play.player.index());
            hasher.write_u8(play.card.index());
        }
    }

    match game.hand_result() {
        None => hasher.write_u8(0),
        Some(result) => {
            hasher.write_u8(1);
            write_hand_result(&mut hasher, &result);
        }
    }
    write_match_result(&mut hasher, game.match_result());
    hasher.finish()
}
