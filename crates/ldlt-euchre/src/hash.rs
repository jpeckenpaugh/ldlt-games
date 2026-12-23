//! Deterministic FNV-1a hashing over the complete canonical game state.

use crate::game::Game;
use crate::rules::{Phase, Seat, Team};
use crate::state::{BidAction, BidRecord, HandResult};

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

    pub(crate) fn write_option_team(&mut self, value: Option<Team>) {
        match value {
            None => self.write_u8(0),
            Some(team) => self.write_u8(team.index() + 1),
        }
    }

    pub(crate) fn finish(self) -> u64 {
        self.hash
    }
}

fn phase_tag(phase: Phase) -> u8 {
    match phase {
        Phase::OrderUp => 0,
        Phase::CallTrump => 1,
        Phase::DealerDiscard => 2,
        Phase::Playing => 3,
        Phase::HandComplete => 4,
    }
}

fn hash_bid(hasher: &mut Fnv1a64, record: &BidRecord) {
    hasher.write_u8(record.player.index());
    hasher.write_u8(record.round);
    match record.action {
        BidAction::Pass => hasher.write_u8(0),
        BidAction::OrderUp { trump, dealer } => {
            hasher.write_u8(1);
            hasher.write_u8(trump.index());
            hasher.write_u8(dealer.index());
        }
        BidAction::CallTrump { trump } => {
            hasher.write_u8(2);
            hasher.write_u8(trump.index());
        }
    }
}

pub(crate) fn game_state_hash(game: &Game) -> u64 {
    let mut hasher = Fnv1a64::new();
    hasher.write(b"ldlt-euchre:state:v1");

    let config = game.config();
    hasher.write_u16(config.winning_score);
    hasher.write_bool(config.stick_the_dealer);
    hasher.write_u64(config.seed);
    hasher.write_u8(config.dealer.index());

    hasher.write_u64(game.seed());
    hasher.write_u32(game.hand_number());
    hasher.write_u8(phase_tag(game.phase()));
    hasher.write_u8(game.calling_round());
    hasher.write_u8(game.dealer().index());
    hasher.write_option_seat(game.leader());
    hasher.write_option_seat(game.current_player());

    match game.upcard() {
        None => hasher.write_u8(0),
        Some(card) => {
            hasher.write_u8(1);
            hasher.write_u8(card.index());
        }
    }
    match game.trump() {
        None => hasher.write_u8(0),
        Some(suit) => {
            hasher.write_u8(1);
            hasher.write_u8(suit.index());
        }
    }
    hasher.write_option_seat(game.maker());
    hasher.write_option_seat(game.ordered_up_by());

    for score in game.scores() {
        hasher.write_u16(score);
    }
    for tricks in game.tricks_won() {
        hasher.write_u8(tricks);
    }

    for hand in game.hands() {
        hasher.write_u8(hand.len() as u8);
        for &card in hand.as_slice() {
            hasher.write_u8(card.index());
        }
    }

    let buried = game.buried();
    hasher.write_u8(buried.len() as u8);
    for &card in buried {
        hasher.write_u8(card.index());
    }

    let bidding = game.bidding_history();
    hasher.write_u8(bidding.len() as u8);
    for record in bidding.as_slice() {
        hash_bid(&mut hasher, record);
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
        Some(HandResult::PassedOut) => hasher.write_u8(1),
        Some(HandResult::Scored(scored)) => {
            hasher.write_u8(2);
            hasher.write_u8(scored.winner_team.index());
            hasher.write_u8(scored.maker_team.index());
            hasher.write_u8(scored.maker_tricks);
            hasher.write_u8(scored.defender_tricks);
            hasher.write_u8(scored.points);
            hasher.write_bool(scored.euchred);
            hasher.write_bool(scored.march);
            hasher.write_bool(scored.game_over);
        }
    }

    hasher.write_option_team(game.winning_team());
    hasher.finish()
}
