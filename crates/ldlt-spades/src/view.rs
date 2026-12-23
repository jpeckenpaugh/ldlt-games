//! Viewer-specific masked game views.
//!
//! A [`MaskedView`] contains only information that `viewer` is allowed to
//! know: the viewer's own hand, public table state, public bidding and trick
//! histories, and the legal moves available to the viewer. Other hands are
//! represented only by card counts, and no seed, deck order, RNG state, or
//! hidden card identity is present.

use ldlt_cards::Suit;

use crate::game::Game;
use crate::rules::{MatchResult, Phase, Seat, Team};
use crate::state::{BiddingHistory, Hand, HandResult, MoveList, Trick, TrickHistory};

/// A redacted snapshot of a game from one seat's point of view.
///
/// Hidden card identities are not stored anywhere in this struct: other
/// seats contribute only entries in [`MaskedView::hand_counts`], and the
/// viewer's own cards are in [`MaskedView::viewer_hand`]. Cards that have
/// already been played are public and appear in [`MaskedView::current_trick`]
/// and [`MaskedView::trick_history`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskedView {
    /// The seat this view was built for.
    pub viewer: Seat,
    /// The viewer's team.
    pub viewer_team: Team,
    /// The viewer's partner seat.
    pub partner: Seat,
    /// Current hand phase.
    pub phase: Phase,
    /// Current dealer seat.
    pub dealer: Seat,
    /// Current or next trick leader.
    pub leader: Option<Seat>,
    /// Active seat, when defined.
    pub current_player: Option<Seat>,
    /// One-based hand number within the match.
    pub hand_number: u32,
    /// Match winning score.
    pub winning_score: i32,
    /// Whether nil bids are enabled.
    pub nil_bids_enabled: bool,
    /// Bids by seat (`None` before a seat bids).
    pub bids: [Option<u8>; 4],
    /// Running partnership bid totals indexed by team.
    pub team_bids: [u8; 2],
    /// Contract team, once bidding is complete.
    pub contract_team: Option<Team>,
    /// Contract bid, once bidding is complete.
    pub contract_bid: Option<u8>,
    /// Scores indexed by team.
    pub scores: [i32; 2],
    /// Accumulated bags indexed by team.
    pub bags: [u16; 2],
    /// Tricks won in this hand indexed by team.
    pub tricks_won: [u8; 2],
    /// Tricks won in this hand by each seat.
    pub tricks_by_seat: [u8; 4],
    /// Whether spades have been broken in this hand.
    pub spades_broken: bool,
    /// Number of cards currently held by each seat (public counts).
    pub hand_counts: [u8; 4],
    /// The viewer's own hand, sorted canonically.
    pub viewer_hand: Hand,
    /// Legal moves available to the viewer at this state.
    pub legal_moves: MoveList,
    /// Public bidding history for this hand.
    pub bidding_history: BiddingHistory,
    /// Public trick currently in progress.
    pub current_trick: Trick,
    /// Public history of completed tricks.
    pub trick_history: TrickHistory,
    /// Result of this hand, once complete.
    pub hand_result: Option<HandResult>,
    /// Match result as of this state.
    pub match_result: MatchResult,
    /// Whether the match is over.
    pub is_match_over: bool,
}

impl MaskedView {
    pub(crate) fn build(game: &Game, viewer: Seat) -> Self {
        // Keep this struct limited to public information plus the viewer hand.
        let mut hand_counts = [0u8; 4];
        for (index, hand) in game.hands().iter().enumerate() {
            hand_counts[index] = hand.len() as u8;
        }
        let config = game.config();
        Self {
            viewer,
            viewer_team: viewer.team(),
            partner: viewer.partner(),
            phase: game.phase(),
            dealer: game.dealer(),
            leader: game.leader(),
            current_player: game.current_player(),
            hand_number: game.hand_number(),
            winning_score: config.winning_score,
            nil_bids_enabled: config.nil_bids_enabled,
            bids: *game.bids(),
            team_bids: game.team_bids(),
            contract_team: game.contract_team(),
            contract_bid: game.contract_bid(),
            scores: game.scores(),
            bags: game.bags(),
            tricks_won: game.tricks_won(),
            tricks_by_seat: game.tricks_by_seat(),
            spades_broken: game.spades_broken(),
            hand_counts,
            viewer_hand: *game.hand(viewer),
            legal_moves: game.legal_moves_for(viewer),
            bidding_history: *game.bidding_history(),
            current_trick: *game.current_trick(),
            trick_history: *game.trick_history(),
            hand_result: game.hand_result(),
            match_result: game.match_result(),
            is_match_over: game.is_match_over(),
        }
    }

    /// Returns how many cards `seat` currently holds.
    #[must_use]
    pub const fn hand_count(&self, seat: Seat) -> u8 {
        self.hand_counts[seat.index() as usize]
    }

    /// Returns `true` only for the viewer's own seat.
    #[must_use]
    pub const fn hand_is_visible(&self, seat: Seat) -> bool {
        self.viewer.index() == seat.index()
    }

    /// Returns the led suit of the current trick, or `None` when no card has
    /// been played in the current trick.
    #[must_use]
    pub fn led_suit(&self) -> Option<Suit> {
        self.current_trick.first().map(|play| play.card.suit())
    }
}
