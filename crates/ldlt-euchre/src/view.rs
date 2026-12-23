//! Viewer-specific masked game views.
//!
//! A [`MaskedView`] contains only information that `viewer` is allowed to
//! know: the viewer's own hand, public table state, public bidding and trick
//! histories, and the legal moves available to the viewer. Other hands are
//! represented only by card counts, buried cards are represented only by a
//! count, and no seed or RNG state is present.

use ldlt_cards::{Card, Suit};

use crate::game::Game;
use crate::rules::{Phase, Seat, Team};
use crate::state::{BiddingHistory, Hand, HandResult, MoveList, Trick, TrickHistory};

/// A redacted snapshot of a game from one seat's point of view.
///
/// Hidden card identities are not stored anywhere in this struct: other
/// seats contribute only entries in [`MaskedView::hand_counts`], and the
/// buried pile contributes only [`MaskedView::buried_count`]. The viewer's
/// own cards are in [`MaskedView::viewer_hand`]. Cards that have already
/// been played are public and appear in [`MaskedView::current_trick`] and
/// [`MaskedView::trick_history`].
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
    /// Current trick leader, when defined.
    pub leader: Option<Seat>,
    /// Active seat, when defined.
    pub current_player: Option<Seat>,
    /// Bidding round (`1` for order-up, `2` for call-trump).
    pub calling_round: u8,
    /// One-based hand number within the match.
    pub hand_number: u32,
    /// Match winning score.
    pub winning_score: u16,
    /// Whether stick-the-dealer is enabled.
    pub stick_the_dealer: bool,
    /// Scores indexed by team index (`[team 0, team 1]`).
    pub scores: [u16; 2],
    /// Tricks won in this hand indexed by team index.
    pub tricks_won: [u8; 2],
    /// The public upcard, retained even after it is picked up or discarded.
    pub upcard: Option<Card>,
    /// Trump suit, once named.
    pub trump: Option<Suit>,
    /// The seat that ordered up or called trump.
    pub maker: Option<Seat>,
    /// The seat that ordered up the upcard, if any.
    pub ordered_up_by: Option<Seat>,
    /// Number of cards currently held by each seat (public counts).
    pub hand_counts: [u8; 4],
    /// The viewer's own hand, sorted canonically.
    pub viewer_hand: Hand,
    /// Number of cards hidden in the buried pile.
    pub buried_count: u8,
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
    /// Winning team, once the match is over.
    pub winning_team: Option<Team>,
    /// Whether the match is over.
    pub is_match_over: bool,
}

impl MaskedView {
    pub(crate) fn build(game: &Game, viewer: Seat) -> Self {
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
            calling_round: game.calling_round(),
            hand_number: game.hand_number(),
            winning_score: config.winning_score,
            stick_the_dealer: config.stick_the_dealer,
            scores: game.scores(),
            tricks_won: game.tricks_won(),
            upcard: game.upcard(),
            trump: game.trump(),
            maker: game.maker(),
            ordered_up_by: game.ordered_up_by(),
            hand_counts,
            viewer_hand: *game.hand(viewer),
            buried_count: game.buried().len() as u8,
            legal_moves: game.legal_moves_for(viewer),
            bidding_history: *game.bidding_history(),
            current_trick: *game.current_trick(),
            trick_history: *game.trick_history(),
            hand_result: game.hand_result(),
            winning_team: game.winning_team(),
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
}
