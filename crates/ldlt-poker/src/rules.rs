//! Core game types: seats, streets, actions, legal-action lists, and
//! rejection errors.

use core::fmt;

/// The maximum number of legal actions available to one player at a time.
pub const MAX_LEGAL_ACTIONS: usize = 3;

/// One of the two heads-up seats.
///
/// Seats are fixed labels `Zero` and `One`. The button alternates between
/// them each hand; the button is the small blind and acts first preflop, and
/// the other seat is the big blind and acts first on every postflop street.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Seat {
    /// Seat 0.
    Zero,
    /// Seat 1.
    One,
}

impl Seat {
    /// Both seats in index order.
    pub const ALL: [Seat; 2] = [Seat::Zero, Seat::One];

    /// Returns the seat index (`Zero = 0`, `One = 1`).
    #[must_use]
    pub const fn index(self) -> usize {
        match self {
            Self::Zero => 0,
            Self::One => 1,
        }
    }

    /// Converts an index to a seat, or `None` when it is above 1.
    #[must_use]
    pub const fn from_index(index: usize) -> Option<Self> {
        match index {
            0 => Some(Self::Zero),
            1 => Some(Self::One),
            _ => None,
        }
    }

    /// Returns the other seat.
    #[must_use]
    pub const fn other(self) -> Self {
        match self {
            Self::Zero => Self::One,
            Self::One => Self::Zero,
        }
    }
}

impl fmt::Display for Seat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Zero => f.write_str("seat 0"),
            Self::One => f.write_str("seat 1"),
        }
    }
}

/// One of the four Texas Hold'em betting streets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Street {
    /// Two hole cards each; the board is empty.
    Preflop,
    /// Three board cards.
    Flop,
    /// Four board cards.
    Turn,
    /// Five board cards.
    River,
}

impl Street {
    /// All four streets in order.
    pub const ALL: [Street; 4] = [Street::Preflop, Street::Flop, Street::Turn, Street::River];

    /// Returns the zero-based street index (`Preflop = 0`, ..., `River = 3`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            Self::Preflop => 0,
            Self::Flop => 1,
            Self::Turn => 2,
            Self::River => 3,
        }
    }

    /// Returns the next street, or `None` after the river.
    #[must_use]
    pub const fn next(self) -> Option<Self> {
        match self {
            Self::Preflop => Some(Self::Flop),
            Self::Flop => Some(Self::Turn),
            Self::Turn => Some(Self::River),
            Self::River => None,
        }
    }

    /// Returns how many board cards are visible on this street.
    #[must_use]
    pub const fn board_cards(self) -> u8 {
        match self {
            Self::Preflop => 0,
            Self::Flop => 3,
            Self::Turn => 4,
            Self::River => 5,
        }
    }
}

/// The coarse phase of the current hand.
///
/// While [`Phase::Betting`] is active, a seat must act. [`Phase::HandComplete`]
/// is set once the hand has settled by fold or showdown; only
/// [`Action::NextHand`] or [`Game::start_next_hand`](crate::Game::start_next_hand)
/// may then start another hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    /// Betting is open on the named street.
    Betting(Street),
    /// The hand has settled.
    HandComplete,
}

impl Phase {
    /// Returns the betting street, or `None` when the hand is complete.
    #[must_use]
    pub const fn street(self) -> Option<Street> {
        match self {
            Self::Betting(street) => Some(street),
            Self::HandComplete => None,
        }
    }

    /// Returns `true` when the hand has settled.
    #[must_use]
    pub const fn is_complete(self) -> bool {
        matches!(self, Self::HandComplete)
    }
}

/// A player action accepted by [`Game::apply`](crate::Game::apply).
///
/// Bet and raise amounts are implicit fixed-limit amounts: [`Action::Bet`]
/// wagers the street's bet size and [`Action::Raise`] increases the current
/// bet by the street's bet size. Neither carries an amount argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Surrender the hand. Always legal when it is the player's turn.
    Fold,
    /// Pass without wagering when nothing is owed (`to_call == 0`).
    Check,
    /// Match the current bet (`to_call > 0`). May be a short all-in call when
    /// the player's remaining stack is smaller than `to_call`.
    Call,
    /// Open the betting postflop for the street's bet size. Not legal
    /// preflop, where the big blind is already the opening bet unit.
    Bet,
    /// Increase the current bet by the street's bet size. Requires a full
    /// raise increment in the player's stack and room under the street cap.
    Raise,
    /// Start the next hand after the current hand has settled, deriving its
    /// seed with [`hand_seed_for`](crate::hand_seed_for).
    NextHand,
}

impl Action {
    /// Returns the conventional snake-case name of the action.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Fold => "fold",
            Self::Check => "check",
            Self::Call => "call",
            Self::Bet => "bet",
            Self::Raise => "raise",
            Self::NextHand => "next_hand",
        }
    }
}

impl fmt::Display for Action {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A fixed-capacity list of legal actions for the current player.
///
/// At most [`MAX_LEGAL_ACTIONS`] actions can be legal in this game: fold,
/// check or call, and bet or raise. A completed hand exposes a singleton
/// [`Action::NextHand`] list when the match is not over, and an empty list
/// when it is over.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LegalActions {
    actions: [Action; MAX_LEGAL_ACTIONS],
    len: u8,
}

impl LegalActions {
    /// Returns an empty list.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            actions: [Action::Fold; MAX_LEGAL_ACTIONS],
            len: 0,
        }
    }

    /// Returns a list containing only `action`.
    #[must_use]
    pub(crate) const fn single(action: Action) -> Self {
        let mut list = Self::empty();
        list.actions[0] = action;
        list.len = 1;
        list
    }

    pub(crate) fn push(&mut self, action: Action) {
        debug_assert!((self.len as usize) < MAX_LEGAL_ACTIONS);
        self.actions[self.len as usize] = action;
        self.len += 1;
    }

    /// Returns the legal actions in canonical order (fold, check/call,
    /// bet/raise).
    #[must_use]
    pub fn as_slice(&self) -> &[Action] {
        &self.actions[..self.len as usize]
    }

    /// Returns the number of legal actions.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when no action is legal.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` when `action` is in the list.
    #[must_use]
    pub fn contains(&self, action: Action) -> bool {
        self.as_slice().contains(&action)
    }

    /// Iterates the legal actions in canonical order.
    pub fn iter(&self) -> core::slice::Iter<'_, Action> {
        self.as_slice().iter()
    }
}

impl<'a> IntoIterator for &'a LegalActions {
    type Item = &'a Action;
    type IntoIter = core::slice::Iter<'a, Action>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

/// A snapshot of the public betting state of the current hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BettingState {
    /// Current street.
    pub street: Street,
    /// Fixed-limit wager unit for this street (`small_bet` preflop/flop,
    /// `big_bet` turn/river).
    pub bet_size: u32,
    /// Highest amount any player has committed on this street.
    pub current_bet: u32,
    /// Amount the player to act must put in to call; `0` when nobody is to
    /// act or the current player has already matched.
    pub to_call: u32,
    /// Bet units used on this street. The preflop big blind counts as unit
    /// one; an opening postflop bet counts as unit one.
    pub bet_units: u8,
    /// Cap on bet units for one street, counting the opening bet/blind.
    pub max_raises: u8,
    /// Chips committed on this street by seat 0 and seat 1.
    pub street_committed: [u32; 2],
    /// `true` for each seat that still owes an action on this street.
    pub needs_to_act: [bool; 2],
}

impl BettingState {
    /// Returns the number of bet units still available under the cap.
    #[must_use]
    pub const fn bet_units_remaining(&self) -> u8 {
        self.max_raises.saturating_sub(self.bet_units)
    }
}

/// Reasons an action or hand-start request is rejected without changing state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reject {
    /// [`Game::apply_as`](crate::Game::apply_as) was called with a seat that
    /// is not the current actor.
    WrongPlayer {
        /// The seat whose turn it actually is.
        expected: Seat,
        /// The seat supplied by the caller.
        actual: Seat,
    },
    /// The action is not in [`Game::legal_actions`](crate::Game::legal_actions).
    IllegalAction {
        /// The rejected action.
        action: Action,
    },
    /// The hand has not settled yet, so a next-hand request is premature.
    HandInProgress,
    /// A betting action was submitted after the hand settled.
    HandComplete,
    /// The match is over because one seat has no chips left.
    MatchOver,
}

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongPlayer { expected, actual } => {
                write!(f, "wrong_player: expected {expected}, got {actual}")
            }
            Self::IllegalAction { action } => write!(f, "illegal_action: {action}"),
            Self::HandInProgress => f.write_str("hand_in_progress"),
            Self::HandComplete => f.write_str("hand_complete"),
            Self::MatchOver => f.write_str("match_over"),
        }
    }
}

/// Alias for [`Reject`], matching the rejection naming used by sibling crates.
pub type IllegalMove = Reject;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seat_helpers() {
        assert_eq!(Seat::Zero.index(), 0);
        assert_eq!(Seat::One.index(), 1);
        assert_eq!(Seat::from_index(0), Some(Seat::Zero));
        assert_eq!(Seat::from_index(1), Some(Seat::One));
        assert_eq!(Seat::from_index(2), None);
        assert_eq!(Seat::Zero.other(), Seat::One);
        assert_eq!(Seat::One.other(), Seat::Zero);
        assert_eq!(Seat::Zero.to_string(), "seat 0");
    }

    #[test]
    fn street_and_phase_helpers() {
        for (index, street) in Street::ALL.into_iter().enumerate() {
            assert_eq!(street.index(), index as u8);
        }
        assert_eq!(Street::Preflop.next(), Some(Street::Flop));
        assert_eq!(Street::Flop.next(), Some(Street::Turn));
        assert_eq!(Street::Turn.next(), Some(Street::River));
        assert_eq!(Street::River.next(), None);
        assert_eq!(Street::Preflop.board_cards(), 0);
        assert_eq!(Street::Flop.board_cards(), 3);
        assert_eq!(Street::Turn.board_cards(), 4);
        assert_eq!(Street::River.board_cards(), 5);
        assert_eq!(Phase::Betting(Street::Turn).street(), Some(Street::Turn));
        assert_eq!(Phase::HandComplete.street(), None);
        assert!(Phase::HandComplete.is_complete());
        assert!(!Phase::Betting(Street::Preflop).is_complete());
    }

    #[test]
    fn legal_actions_list_behaviour() {
        let mut list = LegalActions::empty();
        assert!(list.is_empty());
        assert_eq!(list.len(), 0);
        list.push(Action::Fold);
        list.push(Action::Call);
        assert_eq!(list.as_slice(), &[Action::Fold, Action::Call]);
        assert!(list.contains(Action::Fold));
        assert!(!list.contains(Action::Raise));
        let collected: Vec<Action> = (&list).into_iter().copied().collect();
        assert_eq!(collected, vec![Action::Fold, Action::Call]);
        assert_eq!(list.iter().count(), 2);
        assert_eq!(
            LegalActions::single(Action::NextHand).as_slice(),
            &[Action::NextHand]
        );
    }

    #[test]
    fn action_and_reject_display() {
        assert_eq!(Action::NextHand.to_string(), "next_hand");
        assert!(Reject::WrongPlayer {
            expected: Seat::Zero,
            actual: Seat::One
        }
        .to_string()
        .contains("wrong_player"));
        assert!(Reject::IllegalAction {
            action: Action::Check
        }
        .to_string()
        .contains("check"));
        assert_eq!(Reject::HandInProgress.to_string(), "hand_in_progress");
        assert_eq!(Reject::HandComplete.to_string(), "hand_complete");
        assert_eq!(Reject::MatchOver.to_string(), "match_over");
    }
}
