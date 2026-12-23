//! Per-player snapshots, showdown records, hand results, and events.

use core::fmt;

use ldlt_cards::{Card, Rank, Suit};

use crate::evaluate::HandValue;
use crate::rules::{Action, Seat, Street};

/// Placeholder used in uninitialized slots. It is a valid card and never part
/// of a live hand.
pub(crate) const PLACEHOLDER_CARD: Card = Card::new(Rank::Two, Suit::Clubs);

/// A snapshot of one seat's state in the current hand.
///
/// `stack` is chips behind (not including `committed`). At hand settlement,
/// committed chips are moved into stacks and the committed counters return
/// to zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Player {
    pub(crate) seat: Seat,
    pub(crate) stack: u32,
    pub(crate) committed: u32,
    pub(crate) street_committed: u32,
    pub(crate) hole: [Card; 2],
    pub(crate) folded: bool,
}

impl Player {
    pub(crate) const fn new(seat: Seat, stack: u32) -> Self {
        Self {
            seat,
            stack,
            committed: 0,
            street_committed: 0,
            hole: [PLACEHOLDER_CARD; 2],
            folded: false,
        }
    }

    /// Returns this player's seat.
    #[must_use]
    pub const fn seat(&self) -> Seat {
        self.seat
    }

    /// Returns chips behind, excluding chips committed to the current pot.
    #[must_use]
    pub const fn stack(&self) -> u32 {
        self.stack
    }

    /// Returns total chips this seat has committed to the current hand's pot.
    #[must_use]
    pub const fn committed(&self) -> u32 {
        self.committed
    }

    /// Returns chips this seat has committed on the current street.
    #[must_use]
    pub const fn street_committed(&self) -> u32 {
        self.street_committed
    }

    /// Returns this seat's two hole cards.
    #[must_use]
    pub const fn hole_cards(&self) -> [Card; 2] {
        self.hole
    }

    /// Returns `true` when this seat folded the current hand.
    #[must_use]
    pub const fn is_folded(&self) -> bool {
        self.folded
    }

    /// Returns `true` when this seat has no chips behind (`stack == 0`).
    ///
    /// While a hand is in progress this means the seat is all-in. After the
    /// hand settles it means the seat has been eliminated from the match.
    #[must_use]
    pub const fn is_all_in(&self) -> bool {
        self.stack == 0
    }
}

/// One seat's evaluated showdown hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ShowdownHand {
    /// The seat that showed this hand.
    pub seat: Seat,
    /// The seat's two hole cards.
    pub hole_cards: [Card; 2],
    /// Best five-card hand value from the seven available cards.
    pub value: HandValue,
    /// The exact five cards selected for `value`.
    pub best_five: [Card; 5],
}

/// Public showdown details for both seats, including revealed hole cards.
///
/// The full [`Game`](crate::Game) exposes this in [`HandResult::showdown`].
/// [`MaskedView`](crate::MaskedView) deliberately omits opponent hole cards
/// and exposes only [`MaskedResult`](crate::MaskedResult).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Showdown {
    /// The five community cards.
    pub board: [Card; 5],
    /// Evaluated hands indexed by seat (`hands[0]` is seat 0, `hands[1]` is seat 1).
    pub hands: [ShowdownHand; 2],
}

/// The settled result of one hand.
///
/// `pot` and `awards` describe chips actually awarded after any uncalled
/// portion of a bet was returned to the bettor. `awards` is indexed by seat.
/// On a split pot with an odd number of chips, the odd chip goes to the
/// non-button seat (first seat left of the button) and is recorded in
/// `odd_chip`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HandResult {
    /// One-based hand number within the match.
    pub hand_number: u32,
    /// Total pot awarded, after uncalled bets were returned.
    pub pot: u32,
    /// Chips awarded to each seat from the pot, indexed by seat.
    pub awards: [u32; 2],
    /// The folding seat, when the hand ended by fold.
    pub folded: Option<Seat>,
    /// Showdown hands and board, when the hand reached showdown.
    pub showdown: Option<Showdown>,
    /// Seat receiving the odd chip on an odd split pot, if any.
    pub odd_chip: Option<Seat>,
}

impl HandResult {
    /// Returns `true` when the hand ended by a fold.
    #[must_use]
    pub const fn is_fold(&self) -> bool {
        self.folded.is_some()
    }

    /// Returns `true` when the hand ended at showdown.
    #[must_use]
    pub const fn is_showdown(&self) -> bool {
        self.showdown.is_some()
    }

    /// Returns `true` when both seats were awarded chips.
    #[must_use]
    pub const fn is_split(&self) -> bool {
        self.awards[0] > 0 && self.awards[1] > 0
    }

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

    /// Returns whether each seat won a share of the pot, indexed by seat.
    #[must_use]
    pub const fn winners(&self) -> [bool; 2] {
        [self.awards[0] > 0, self.awards[1] > 0]
    }

    /// Returns `true` when `seat` received a share of the pot.
    #[must_use]
    pub const fn won(&self, seat: Seat) -> bool {
        self.awards[seat.index()] > 0
    }

    /// Returns the showdown hand for `seat`, if the hand reached showdown.
    #[must_use]
    pub const fn showdown_hand(&self, seat: Seat) -> Option<ShowdownHand> {
        match self.showdown {
            Some(showdown) => Some(showdown.hands[seat.index()]),
            None => None,
        }
    }
}

/// A successfully applied action and its public consequences.
///
/// State after the event is always available from the [`Game`](crate::Game)
/// accessors; events carry the immediate amounts and transitions for callers
/// that consume a game as a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Event {
    /// `seat` folded, settling the hand with `result`.
    Fold {
        /// The folding seat.
        seat: Seat,
        /// Street on which the fold occurred.
        street: Street,
        /// The settled hand result.
        result: HandResult,
    },
    /// `seat` checked. `street_complete` is `true` when the betting round
    /// closed (which may have advanced the board or settled the hand).
    Check {
        /// The checking seat.
        seat: Seat,
        /// Street on which the check occurred.
        street: Street,
        /// Whether the betting round closed.
        street_complete: bool,
    },
    /// `seat` called `amount` chips. `all_in` is `true` when the call used
    /// the seat's last chip. `street_complete` is `true` when the betting
    /// round closed or an all-in runout settled the hand.
    Call {
        /// The calling seat.
        seat: Seat,
        /// Street on which the call occurred.
        street: Street,
        /// Chips the caller put in (never more than their remaining stack).
        amount: u32,
        /// Whether the caller is now all-in.
        all_in: bool,
        /// Whether the betting round closed.
        street_complete: bool,
    },
    /// `seat` opened the postflop betting for `amount` chips, making the
    /// street bet `to`.
    Bet {
        /// The betting seat.
        seat: Seat,
        /// Street on which the bet occurred.
        street: Street,
        /// Chips put in by the bettor.
        amount: u32,
        /// Resulting street bet level.
        to: u32,
        /// Whether the bettor is now all-in.
        all_in: bool,
    },
    /// `seat` raised by `amount` chips, making the street bet `to`.
    Raise {
        /// The raising seat.
        seat: Seat,
        /// Street on which the raise occurred.
        street: Street,
        /// Chips put in by the raiser (call plus raise increment).
        amount: u32,
        /// Resulting street bet level.
        to: u32,
        /// Whether the raiser is now all-in.
        all_in: bool,
    },
    /// A new hand was dealt, rotating the button to `button` with `seed`.
    NextHand {
        /// One-based hand number of the new hand.
        hand_number: u32,
        /// Button seat for the new hand.
        button: Seat,
        /// Shuffle seed used for the new hand.
        seed: u64,
    },
}

impl Event {
    /// Returns the action that produced this event.
    #[must_use]
    pub const fn action(&self) -> Action {
        match self {
            Self::Fold { .. } => Action::Fold,
            Self::Check { .. } => Action::Check,
            Self::Call { .. } => Action::Call,
            Self::Bet { .. } => Action::Bet,
            Self::Raise { .. } => Action::Raise,
            Self::NextHand { .. } => Action::NextHand,
        }
    }

    /// Returns the acting seat, or `None` for [`Event::NextHand`], which is
    /// not tied to a seat.
    #[must_use]
    pub const fn seat(&self) -> Option<Seat> {
        match self {
            Self::Fold { seat, .. }
            | Self::Check { seat, .. }
            | Self::Call { seat, .. }
            | Self::Bet { seat, .. }
            | Self::Raise { seat, .. } => Some(*seat),
            Self::NextHand { .. } => None,
        }
    }
}

impl fmt::Display for Event {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fold { seat, street, .. } => write!(f, "{seat} folds on {street:?}"),
            Self::Check { seat, street, .. } => write!(f, "{seat} checks on {street:?}"),
            Self::Call { seat, amount, .. } => write!(f, "{seat} calls {amount}"),
            Self::Bet {
                seat, amount, to, ..
            } => write!(f, "{seat} bets {amount} to {to}"),
            Self::Raise {
                seat, amount, to, ..
            } => {
                write!(f, "{seat} raises {amount} to {to}")
            }
            Self::NextHand {
                hand_number,
                button,
                ..
            } => write!(f, "hand {hand_number} begins with {button} on the button"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_value() -> HandValue {
        let five = [
            Card::new(Rank::Ace, Suit::Spades),
            Card::new(Rank::King, Suit::Spades),
            Card::new(Rank::Queen, Suit::Spades),
            Card::new(Rank::Jack, Suit::Spades),
            Card::new(Rank::Ten, Suit::Spades),
        ];
        crate::evaluate::evaluate_five(&five)
    }

    fn sample_result(showdown: bool, awards: [u32; 2]) -> HandResult {
        let value = sample_value();
        let five = [
            Card::new(Rank::Ace, Suit::Spades),
            Card::new(Rank::King, Suit::Spades),
            Card::new(Rank::Queen, Suit::Spades),
            Card::new(Rank::Jack, Suit::Spades),
            Card::new(Rank::Ten, Suit::Spades),
        ];
        let hand = ShowdownHand {
            seat: Seat::Zero,
            hole_cards: [five[0], five[1]],
            value,
            best_five: five,
        };
        HandResult {
            hand_number: 1,
            pot: awards[0] + awards[1],
            awards,
            folded: if showdown { None } else { Some(Seat::One) },
            showdown: if showdown {
                Some(Showdown {
                    board: five,
                    hands: [
                        hand,
                        ShowdownHand {
                            seat: Seat::One,
                            ..hand
                        },
                    ],
                })
            } else {
                None
            },
            odd_chip: None,
        }
    }

    #[test]
    fn hand_result_helpers() {
        let fold = sample_result(false, [10, 0]);
        assert!(fold.is_fold());
        assert!(!fold.is_showdown());
        assert!(!fold.is_split());
        assert_eq!(fold.winner(), Some(Seat::Zero));
        assert_eq!(fold.winners(), [true, false]);
        assert!(fold.won(Seat::Zero));
        assert!(!fold.won(Seat::One));
        assert!(fold.showdown_hand(Seat::Zero).is_none());

        let win = sample_result(true, [0, 12]);
        assert!(!win.is_fold());
        assert!(win.is_showdown());
        assert_eq!(win.winner(), Some(Seat::One));
        assert!(win.showdown_hand(Seat::One).is_some());

        let split = sample_result(true, [6, 6]);
        assert!(split.is_split());
        assert_eq!(split.winner(), None);
        assert_eq!(split.winners(), [true, true]);
    }

    #[test]
    fn player_and_event_helpers() {
        let player = Player::new(Seat::One, 10);
        assert_eq!(player.seat(), Seat::One);
        assert_eq!(player.stack(), 10);
        assert_eq!(player.committed(), 0);
        assert_eq!(player.street_committed(), 0);
        assert_eq!(player.hole_cards(), [PLACEHOLDER_CARD; 2]);
        assert!(!player.is_folded());
        assert!(!player.is_all_in());

        let result = sample_result(false, [10, 0]);
        let fold = Event::Fold {
            seat: Seat::Zero,
            street: Street::Preflop,
            result,
        };
        assert_eq!(fold.action(), Action::Fold);
        assert_eq!(fold.seat(), Some(Seat::Zero));
        assert!(fold.to_string().contains("folds"));

        let next = Event::NextHand {
            hand_number: 2,
            button: Seat::One,
            seed: 7,
        };
        assert_eq!(next.action(), Action::NextHand);
        assert_eq!(next.seat(), None);
        assert!(next.to_string().contains("hand 2"));

        let check = Event::Check {
            seat: Seat::Zero,
            street: Street::Flop,
            street_complete: false,
        };
        let call = Event::Call {
            seat: Seat::One,
            street: Street::Flop,
            amount: 2,
            all_in: false,
            street_complete: true,
        };
        let bet = Event::Bet {
            seat: Seat::Zero,
            street: Street::Flop,
            amount: 1,
            to: 1,
            all_in: false,
        };
        let raise = Event::Raise {
            seat: Seat::One,
            street: Street::Turn,
            amount: 4,
            to: 4,
            all_in: true,
        };
        for event in [check, call, bet, raise] {
            assert!(event.seat().is_some());
            assert!(!event.to_string().is_empty());
        }
    }
}
