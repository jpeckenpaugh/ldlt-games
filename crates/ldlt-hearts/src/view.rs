//! Viewer-specific masked game views.
//!
//! A [`MaskedView`] contains only information that `viewer` is allowed to
//! know: the viewer's own hand, public table state, public trick and pass
//! histories, the viewer's own pending pass while passing, and the legal
//! moves available to the viewer. Other hands are represented only by card
//! counts, other seats' pending pass selections are never stored, and no seed
//! or RNG state is present.

use ldlt_cards::Card;

use crate::game::Game;
use crate::rules::{PassDirection, Phase, Seat};
use crate::state::{Hand, HandResult, MoveList, PassedCards, Trick, TrickHistory};

/// A redacted snapshot of a game from one seat's point of view.
///
/// Hidden card identities are not stored anywhere in this struct: other seats
/// contribute only entries in [`MaskedView::hand_counts`], other seats'
/// pending pass selections are absent, and the viewer's own pending pass is
/// the only pending selection present. Cards that have already been played
/// are public and appear in [`MaskedView::current_trick`] and
/// [`MaskedView::trick_history`]. Completed pass selections are public and
/// appear in [`MaskedView::passed_cards`] only after all four seats submitted
/// and the cards were transferred.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskedView {
    /// The seat this view was built for.
    pub viewer: Seat,
    /// Current hand phase.
    pub phase: Phase,
    /// Current dealer seat.
    pub dealer: Seat,
    /// Current trick leader, when defined.
    pub leader: Option<Seat>,
    /// Active seat, when defined.
    pub current_player: Option<Seat>,
    /// One-based hand number within the match.
    pub hand_number: u32,
    /// Match winning score (normalized to at least one).
    pub winning_score: u16,
    /// Configured maximum number of hands (`0` means unlimited).
    pub max_hands: u32,
    /// Whether passing is enabled by configuration.
    pub passing_enabled: bool,
    /// Resolved pass direction for the current hand.
    pub pass_direction: PassDirection,
    /// Which seats have submitted their pass this hand (public turn order).
    pub pass_submitted: [bool; 4],
    /// The viewer's own pending pass while passing, if already submitted.
    pub viewer_pending_pass: Option<[Card; 3]>,
    /// Cumulative match scores indexed by seat.
    pub scores: [u16; 4],
    /// Tricks won in this hand indexed by seat.
    pub tricks_won: [u8; 4],
    /// Penalty points taken in this hand indexed by seat.
    pub points_taken: [u8; 4],
    /// Whether any heart has been played in this hand.
    pub hearts_broken: bool,
    /// Number of cards currently held by each seat (public counts).
    pub hand_counts: [u8; 4],
    /// The viewer's own hand, sorted canonically.
    pub viewer_hand: Hand,
    /// Completed public pass selections, once all four seats have passed.
    pub passed_cards: Option<PassedCards>,
    /// Legal moves available to the viewer at this state.
    pub legal_moves: MoveList,
    /// Public trick currently in progress.
    pub current_trick: Trick,
    /// Public history of completed tricks.
    pub trick_history: TrickHistory,
    /// Result of this hand, once complete.
    pub hand_result: Option<HandResult>,
    /// Whether the match is over.
    pub is_match_over: bool,
    /// Match winner, once the match is over.
    pub winner: Option<Seat>,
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
            phase: game.phase(),
            dealer: game.dealer(),
            leader: game.leader(),
            current_player: game.current_player(),
            hand_number: game.hand_number(),
            winning_score: config.winning_score,
            max_hands: config.max_hands,
            passing_enabled: config.passing_enabled,
            pass_direction: game.pass_direction(),
            pass_submitted: game.pass_submitted(),
            viewer_pending_pass: game.pending_pass(viewer),
            scores: game.scores(),
            tricks_won: game.tricks_won(),
            points_taken: game.points_taken(),
            hearts_broken: game.hearts_broken(),
            hand_counts,
            viewer_hand: *game.hand(viewer),
            passed_cards: game.passed_cards(),
            legal_moves: game.legal_moves_for(viewer),
            current_trick: *game.current_trick(),
            trick_history: *game.trick_history(),
            hand_result: game.hand_result(),
            is_match_over: game.is_match_over(),
            winner: game.winner(),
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
