//! Viewer-specific masked game views.
//!
//! A [`MaskedView`] contains only information that `viewer` is allowed to
//! know: the viewer's own cards, public table state, the public pegging
//! history, and the legal moves available to the viewer. Hidden opponent
//! cards and the crib are represented only by counts until they are revealed
//! in the show. No seed, RNG state, or remaining deck order is present.

use ldlt_cards::Card;

use crate::game::Game;
use crate::rules::{Phase, Seat, ShowStage};
use crate::state::{Hand, HandResult, MoveList, PegPlay, PeggingHistory};

/// A redacted snapshot of a game from one seat's point of view.
///
/// Hidden card identities are not stored anywhere in this struct. The crib is
/// `Some` only while it is being counted or after the hand completes, and the
/// opponent's hand is `Some` only during the show and after the hand
/// completes. Before the starter is turned up, `starter` is `None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskedView {
    /// The seat this view was built for.
    pub viewer: Seat,
    /// Current hand phase.
    pub phase: Phase,
    /// Current dealer seat.
    pub dealer: Seat,
    /// Active seat, when defined.
    pub current_player: Option<Seat>,
    /// One-based hand number within the match.
    pub hand_number: u32,
    /// Match winning score.
    pub winning_score: u16,
    /// Match scores indexed by seat.
    pub scores: [u16; 2],
    /// Current pegging running count.
    pub running_count: u8,
    /// The public starter, once turned up.
    pub starter: Option<Card>,
    /// The viewer's own cards: current hand during discards and pegging, or
    /// the four-card kept hand during the show and after the hand completes.
    pub viewer_hand: Hand,
    /// The viewer's four-card kept hand, populated once the viewer discards.
    pub viewer_kept_hand: Hand,
    /// Number of cards in the opponent's current hand.
    pub opponent_hand_count: u8,
    /// The opponent's four-card kept hand, revealed during the show and after
    /// the hand completes; `None` while hidden.
    pub opponent_hand: Option<Hand>,
    /// Number of cards in the crib.
    pub crib_count: u8,
    /// The four crib cards when revealed (while the crib stage is counted or
    /// after the hand completes); `None` while hidden.
    pub crib: Option<Hand>,
    /// Public pegging history for this hand.
    pub pegging: PeggingHistory,
    /// Show stage being counted, when in [`Phase::Show`].
    pub show_stage: Option<ShowStage>,
    /// Result of this hand, once complete.
    pub hand_result: Option<HandResult>,
    /// Winning seat, once the match is over.
    pub winner: Option<Seat>,
    /// Whether the match is over.
    pub is_match_over: bool,
    /// Legal moves available to the viewer at this state.
    pub legal_moves: MoveList,
}

impl MaskedView {
    pub(crate) fn build(game: &Game, viewer: Seat) -> Self {
        let phase = game.phase();
        let opponent = viewer.other();
        let show_or_done = matches!(phase, Phase::Show | Phase::HandComplete);
        let viewer_hand = if show_or_done {
            *game.kept_hand(viewer)
        } else {
            *game.hand(viewer)
        };
        let opponent_hand = if show_or_done {
            Some(*game.kept_hand(opponent))
        } else {
            None
        };
        let crib_revealed = phase == Phase::HandComplete
            || (phase == Phase::Show && game.show_stage() == Some(ShowStage::Crib));
        let crib = if crib_revealed {
            Some(*game.crib())
        } else {
            None
        };
        Self {
            viewer,
            phase,
            dealer: game.dealer(),
            current_player: game.current_player(),
            hand_number: game.hand_number(),
            winning_score: game.config().winning_score,
            scores: game.scores(),
            running_count: game.running_count(),
            starter: game.starter(),
            viewer_hand,
            viewer_kept_hand: *game.kept_hand(viewer),
            opponent_hand_count: game.hand(opponent).len() as u8,
            opponent_hand,
            crib_count: game.crib().len() as u8,
            crib,
            pegging: *game.pegging_history(),
            show_stage: game.show_stage(),
            hand_result: game.hand_result(),
            winner: game.winner(),
            is_match_over: game.is_match_over(),
            legal_moves: game.legal_moves_for(viewer),
        }
    }

    /// Returns the public pegging sequence in chronological order.
    #[must_use]
    pub fn pegging_sequence(&self) -> &[PegPlay] {
        self.pegging.as_slice()
    }

    /// Returns how many cards `seat` holds in this view.
    ///
    /// For the viewer this is the size of [`viewer_hand`](Self::viewer_hand).
    /// For the opponent it is the remaining unplayed card count while hidden,
    /// and the four-card kept hand size once revealed during the show.
    #[must_use]
    pub const fn hand_count(&self, seat: Seat) -> u8 {
        if self.viewer.index() == seat.index() {
            self.viewer_hand.len() as u8
        } else {
            match self.opponent_hand {
                Some(hand) => hand.len() as u8,
                None => self.opponent_hand_count,
            }
        }
    }

    /// Returns `true` when `seat`'s four-card hand is visible in this view.
    ///
    /// The viewer's own cards are always visible; the opponent's kept hand
    /// becomes visible during the show and after the hand completes.
    #[must_use]
    pub const fn hand_is_visible(&self, seat: Seat) -> bool {
        self.viewer.index() == seat.index() || self.opponent_hand.is_some()
    }

    /// Returns `true` when the crib contents are revealed in this view.
    #[must_use]
    pub const fn crib_is_revealed(&self) -> bool {
        self.crib.is_some()
    }
}
