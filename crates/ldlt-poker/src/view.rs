//! Viewer-specific masked views.
//!
//! A [`MaskedView`] contains the viewer's own hole cards, the public table
//! state, and public results, but never stores the opponent's hole cards,
//! the shuffle seed, the RNG state, burn cards, or the remaining deck order.

use core::fmt;

use ldlt_cards::Card;

use crate::evaluate::HandValue;
use crate::game::Game;
use crate::rules::{LegalActions, Phase, Seat, Street};
use crate::state::HandResult;

/// How a seat's hole card appears in a masked view.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HoleCardView {
    /// The card is visible to the viewer (the viewer's own hole cards).
    Visible(Card),
    /// The card exists but is hidden from the viewer.
    Hidden,
}

impl HoleCardView {
    /// Returns the visible card, or `None` for [`HoleCardView::Hidden`].
    #[must_use]
    pub const fn card(self) -> Option<Card> {
        match self {
            Self::Visible(card) => Some(card),
            Self::Hidden => None,
        }
    }

    /// Returns `true` when the card is hidden.
    #[must_use]
    pub const fn is_hidden(self) -> bool {
        matches!(self, Self::Hidden)
    }
}

impl fmt::Display for HoleCardView {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Visible(card) => write!(f, "{card}"),
            Self::Hidden => f.write_str("[hidden]"),
        }
    }
}

/// A redacted hand result that never includes opponent hole cards.
///
/// `winners` and `awards` are indexed by seat. `viewer_hand_value` is the
/// viewer's own showdown hand value when the hand reached showdown and the
/// opponent's value is not present.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MaskedResult {
    /// One-based hand number within the match.
    pub hand_number: u32,
    /// Total pot awarded, after uncalled bets were returned.
    pub pot: u32,
    /// Chips awarded to each seat, indexed by seat.
    pub awards: [u32; 2],
    /// The folding seat when the hand ended by fold.
    pub folded: Option<Seat>,
    /// Whether the hand ended at showdown.
    pub is_showdown: bool,
    /// Whether each seat received a share of the pot, indexed by seat.
    pub winners: [bool; 2],
    /// The viewer's own best five-card hand value at showdown, if any.
    pub viewer_hand_value: Option<HandValue>,
    /// Seat receiving the odd chip on an odd split pot, if any.
    pub odd_chip: Option<Seat>,
}

impl MaskedResult {
    /// Returns the single winning seat, or `None` for a split pot.
    #[must_use]
    pub const fn winner(&self) -> Option<Seat> {
        if self.awards[0] > 0 && self.awards[1] == 0 {
            Some(Seat::Zero)
        } else if self.awards[1] > 0 && self.awards[0] == 0 {
            Some(Seat::One)
        } else {
            None
        }
    }

    /// Returns `true` when both seats were awarded chips.
    #[must_use]
    pub const fn is_split(&self) -> bool {
        self.awards[0] > 0 && self.awards[1] > 0
    }

    /// Returns `true` when `seat` received a share of the pot.
    #[must_use]
    pub const fn won(&self, seat: Seat) -> bool {
        self.awards[seat.index()] > 0
    }
}

/// A redacted snapshot of a game from one seat's point of view.
///
/// Opponent hole cards are **not stored anywhere** in this struct. The
/// opponent contributes only [`MaskedView::opponent_hole_count`], and
/// [`MaskedView::opponent_hole_cards`] returns two
/// [`HoleCardView::Hidden`] sentinels. The shuffle seed, RNG state, burn
/// cards, and the remaining deck order are likewise absent.
///
/// This redaction is intentional even at showdown: full revealed showdown
/// hands and hole cards are available only from the full [`Game`] and
/// [`HandResult`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskedView {
    /// The seat this view was built for.
    pub viewer: Seat,
    /// One-based hand number within the match.
    pub hand_number: u32,
    /// Current (or final) street.
    pub street: Street,
    /// Current phase.
    pub phase: Phase,
    /// Button seat for the current hand (small blind preflop).
    pub button: Seat,
    /// Small blind posted by the button.
    pub small_blind: u32,
    /// Big blind posted by the non-button.
    pub big_blind: u32,
    /// Fixed-limit small bet (preflop and flop).
    pub small_bet: u32,
    /// Fixed-limit big bet (turn and river).
    pub big_bet: u32,
    /// Per-street cap on bet units.
    pub max_raises: u8,
    /// Board slots: the first [`board_len`](Self::board_len) are `Some`, the
    /// rest are `None`. Unused slots never carry placeholder cards.
    pub board: [Option<Card>; 5],
    /// Number of live board cards (`0`, `3`, `4`, or `5`).
    pub board_len: u8,
    /// The viewer's own two hole cards.
    pub viewer_hole_cards: [Card; 2],
    /// Number of opponent hole cards (always `2`; identities are hidden).
    pub opponent_hole_count: u8,
    /// Stacks indexed by seat.
    pub stacks: [u32; 2],
    /// Total chips committed to the pot this hand, indexed by seat.
    pub committed: [u32; 2],
    /// Chips committed on the current street, indexed by seat.
    pub street_committed: [u32; 2],
    /// Current pot (`committed[0] + committed[1]`), or `0` once settled.
    pub pot: u32,
    /// Current street bet level.
    pub current_bet: u32,
    /// Amount the active seat must call.
    pub to_call: u32,
    /// Bet units used on the current street.
    pub bet_units: u8,
    /// Seat to act, or `None` when the hand is complete.
    pub current_player: Option<Seat>,
    /// Legal actions for the active seat (empty when the hand is complete
    /// and the match is over; `[NextHand]` when complete and still live).
    pub legal_actions: LegalActions,
    /// Whether the current hand has settled.
    pub is_hand_complete: bool,
    /// Whether the match is over because one seat has no chips.
    pub is_match_over: bool,
    /// Match winner once `is_match_over` is `true`.
    pub match_winner: Option<Seat>,
    /// Redacted hand result, once the hand has settled.
    pub hand_result: Option<MaskedResult>,
}

impl MaskedView {
    pub(crate) fn build(game: &Game, viewer: Seat) -> Self {
        let config = game.config();
        let mut board = [None; 5];
        for (slot, &card) in board.iter_mut().zip(game.board()) {
            *slot = Some(card);
        }
        let players = game.players();
        let betting = game.betting_state();
        let legal_actions = game.legal_actions();
        let hand_result = game
            .hand_result()
            .map(|result| masked_result(&result, viewer));
        let viewer_hole_cards = game.hole_cards(viewer);
        let opponent_hole_count = 2u8;
        Self {
            viewer,
            hand_number: game.hand_number(),
            street: game.street(),
            phase: game.phase(),
            button: game.button(),
            small_blind: config.small_blind(),
            big_blind: config.big_blind(),
            small_bet: config.small_bet(),
            big_bet: config.big_bet(),
            max_raises: config.max_raises(),
            board,
            board_len: game.board().len() as u8,
            viewer_hole_cards,
            opponent_hole_count,
            stacks: [players[0].stack(), players[1].stack()],
            committed: [players[0].committed(), players[1].committed()],
            street_committed: betting.street_committed,
            pot: game.pot(),
            current_bet: betting.current_bet,
            to_call: betting.to_call,
            bet_units: betting.bet_units,
            current_player: game.current_player(),
            legal_actions,
            is_hand_complete: game.is_hand_complete(),
            is_match_over: game.is_match_over(),
            match_winner: game.match_winner(),
            hand_result,
        }
    }

    /// Returns the visible board slots (`Some` for dealt cards).
    #[must_use]
    pub const fn board_cards(&self) -> [Option<Card>; 5] {
        self.board
    }

    /// Returns the viewer's own two hole cards.
    #[must_use]
    pub const fn hole_cards(&self) -> [Card; 2] {
        self.viewer_hole_cards
    }

    /// Returns the opponent's seat.
    #[must_use]
    pub const fn opponent_seat(&self) -> Seat {
        self.viewer.other()
    }

    /// Returns the two opponent hole-card slots, always hidden.
    #[must_use]
    pub const fn opponent_hole_cards(&self) -> [HoleCardView; 2] {
        [HoleCardView::Hidden, HoleCardView::Hidden]
    }

    /// Returns `seat`'s hole cards as visible-or-hidden sentinels.
    ///
    /// Only the viewer's own seat yields [`HoleCardView::Visible`]; every
    /// other seat yields [`HoleCardView::Hidden`].
    #[must_use]
    pub const fn seat_hole_cards(&self, seat: Seat) -> [HoleCardView; 2] {
        if seat.index() == self.viewer.index() {
            [
                HoleCardView::Visible(self.viewer_hole_cards[0]),
                HoleCardView::Visible(self.viewer_hole_cards[1]),
            ]
        } else {
            [HoleCardView::Hidden, HoleCardView::Hidden]
        }
    }

    /// Returns the stack of `seat`.
    #[must_use]
    pub const fn stack(&self, seat: Seat) -> u32 {
        self.stacks[seat.index()]
    }

    /// Returns the actions available to the viewer right now.
    ///
    /// Empty when it is the opponent's turn. When the viewer is the active
    /// seat this equals [`legal_actions`](Self::legal_actions); after the hand
    /// settles it includes [`Action::NextHand`](crate::Action::NextHand) while
    /// the match is still live.
    #[must_use]
    pub fn viewer_legal_actions(&self) -> LegalActions {
        if self.is_hand_complete || self.current_player == Some(self.viewer) {
            self.legal_actions
        } else {
            LegalActions::empty()
        }
    }

    /// Returns the button seat's small-blind status for this hand.
    #[must_use]
    pub const fn small_blind_seat(&self) -> Seat {
        self.button
    }

    /// Returns the big-blind seat for this hand.
    #[must_use]
    pub const fn big_blind_seat(&self) -> Seat {
        self.button.other()
    }
}

fn masked_result(result: &HandResult, viewer: Seat) -> MaskedResult {
    let viewer_hand_value = result
        .showdown
        .map(|showdown| showdown.hands[viewer.index()].value);
    MaskedResult {
        hand_number: result.hand_number,
        pot: result.pot,
        awards: result.awards,
        folded: result.folded,
        is_showdown: result.is_showdown(),
        winners: result.winners(),
        viewer_hand_value,
        odd_chip: result.odd_chip,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ldlt_cards::{Rank, Suit};

    #[test]
    fn hole_card_view_helpers() {
        let card = Card::new(Rank::Ace, Suit::Spades);
        assert_eq!(HoleCardView::Visible(card).card(), Some(card));
        assert_eq!(HoleCardView::Hidden.card(), None);
        assert!(!HoleCardView::Visible(card).is_hidden());
        assert!(HoleCardView::Hidden.is_hidden());
        assert_eq!(HoleCardView::Visible(card).to_string(), "AS");
        assert_eq!(HoleCardView::Hidden.to_string(), "[hidden]");
    }

    #[test]
    fn masked_result_helpers() {
        let split = MaskedResult {
            hand_number: 1,
            pot: 8,
            awards: [4, 4],
            folded: None,
            is_showdown: true,
            winners: [true, true],
            viewer_hand_value: None,
            odd_chip: None,
        };
        assert!(split.is_split());
        assert_eq!(split.winner(), None);
        assert!(split.won(Seat::Zero));
        assert!(split.won(Seat::One));

        let win = MaskedResult {
            awards: [8, 0],
            ..split
        };
        assert_eq!(win.winner(), Some(Seat::Zero));
        assert!(!win.is_split());
        assert!(win.won(Seat::Zero));
        assert!(!win.won(Seat::One));

        let other = MaskedResult {
            awards: [0, 8],
            ..split
        };
        assert_eq!(other.winner(), Some(Seat::One));

        let none = MaskedResult {
            awards: [0, 0],
            ..split
        };
        assert_eq!(none.winner(), None);
    }
}
