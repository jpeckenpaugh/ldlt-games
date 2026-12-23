//! Seats, phases, actions, errors, and Cribbage card-value rules.

use core::fmt;

use ldlt_cards::{Card, Rank};

/// Number of cards dealt to each player at the start of a hand.
pub const HAND_SIZE: usize = 6;

/// Number of cards each player keeps after discarding two to the crib.
pub const KEPT_HAND_SIZE: usize = 4;

/// Number of cards in the crib.
pub const CRIB_SIZE: usize = 4;

/// Maximum number of cards a player can hold (the six-card deal).
pub const MAX_HAND_SIZE: usize = HAND_SIZE;

/// Number of cards played during pegging: four from each player.
pub const MAX_PEG_PLAYS: usize = 12;

/// Maximum number of legal actions in any position.
///
/// The largest list is the 15 unordered discard pairs from a six-card hand.
pub const MAX_LEGAL_MOVES: usize = 15;

/// Default winning score for a new match.
pub const DEFAULT_WINNING_SCORE: u16 = 121;

/// Number of cards in a standard deck.
pub const DECK_LEN: usize = 52;

/// Index of the starter (cut) card in a deal permutation.
///
/// Indices `0..12` are dealt round-robin starting with the non-dealer; index
/// `12` is the starter; indices `13..52` are unused by this engine.
pub const STARTER_INDEX: usize = 12;

/// One of the two seats at the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Seat {
    /// Seat 0.
    Zero,
    /// Seat 1.
    One,
}

impl Seat {
    /// Both seats in canonical order.
    pub const ALL: [Seat; 2] = [Seat::Zero, Seat::One];

    /// Returns the canonical zero-based seat index (`0` or `1`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            Seat::Zero => 0,
            Seat::One => 1,
        }
    }

    /// Converts a canonical index back to a seat, or `None` if it is above 1.
    #[must_use]
    pub const fn from_index(index: u8) -> Option<Self> {
        match index {
            0 => Some(Seat::Zero),
            1 => Some(Seat::One),
            _ => None,
        }
    }

    /// Returns the other seat.
    #[must_use]
    pub const fn other(self) -> Self {
        match self {
            Seat::Zero => Seat::One,
            Seat::One => Seat::Zero,
        }
    }

    /// Returns the other seat.
    ///
    /// This is an alias for [`other`](Self::other), named for consistency with
    /// sibling crates.
    #[must_use]
    pub const fn next(self) -> Self {
        self.other()
    }
}

/// Alias for [`Seat`], the player identifier used by the game API.
pub type Player = Seat;

/// The current phase of a hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    /// Both players must discard two cards to the dealer's crib.
    Discard,
    /// Players alternate playing cards and calling "go".
    Pegging,
    /// The non-dealer hand, dealer hand, and crib are counted in order.
    Show,
    /// The hand has been scored (or the match has ended).
    HandComplete,
}

impl Phase {
    /// Returns a stable lowercase name for the phase.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Phase::Discard => "discard",
            Phase::Pegging => "pegging",
            Phase::Show => "show",
            Phase::HandComplete => "hand_complete",
        }
    }
}

impl fmt::Display for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The part of the show currently being counted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ShowStage {
    /// The non-dealer's four-card hand is counted first.
    NonDealerHand,
    /// The dealer's four-card hand is counted second.
    DealerHand,
    /// The dealer's crib is counted last.
    Crib,
}

impl ShowStage {
    /// Returns a stable lowercase name for the show stage.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            ShowStage::NonDealerHand => "non_dealer_hand",
            ShowStage::DealerHand => "dealer_hand",
            ShowStage::Crib => "crib",
        }
    }
}

/// A player or table action accepted by [`Game::apply`](crate::Game::apply).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Discard two distinct cards from the active player's six-card hand into
    /// the dealer's crib. The order of the two cards is not significant.
    Discard(Card, Card),
    /// Play one card from the active player's hand during pegging. The running
    /// count after the play must not exceed 31.
    PlayCard(Card),
    /// Say "go" during pegging when no card in hand can be played without
    /// exceeding 31.
    Go,
    /// Count the next show stage (non-dealer hand, dealer hand, then crib).
    ///
    /// Scoring is automatic; there are no muggins or optional claims.
    CountNext,
}

impl fmt::Display for Action {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Action::Discard(first, second) => write!(f, "discard({first}, {second})"),
            Action::PlayCard(card) => write!(f, "play_card({card})"),
            Action::Go => f.write_str("go"),
            Action::CountNext => f.write_str("count_next"),
        }
    }
}

/// Why an action was rejected.
///
/// Rejected actions never mutate game state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IllegalMove {
    /// The match is already over.
    MatchOver,
    /// The current hand is complete; start the next hand first.
    HandComplete,
    /// The current hand must be completed before the next hand can start.
    HandInProgress {
        /// The phase in which the action was attempted.
        phase: Phase,
    },
    /// The phase expects an action but no active seat is set.
    NoCurrentPlayer {
        /// The phase in which the action was attempted.
        phase: Phase,
    },
    /// The action was submitted for a seat that is not the active player.
    NotYourTurn {
        /// The seat whose turn it actually is.
        expected: Seat,
        /// The seat that submitted the action.
        actual: Seat,
    },
    /// The action kind is not valid in the current phase.
    ActionNotAllowed {
        /// The phase in which the action was attempted.
        phase: Phase,
        /// The rejected action.
        action: Action,
    },
    /// The seat does not hold the card it tried to discard or play.
    CardNotInHand {
        /// The seat that attempted the action.
        seat: Seat,
        /// The card that is not in that seat's hand.
        card: Card,
    },
    /// A discard named the same card twice.
    CannotDiscardSameCard {
        /// The seat that attempted the discard.
        seat: Seat,
        /// The card named twice.
        card: Card,
    },
    /// Playing the card would make the running count exceed 31.
    ExceedsThirtyOne {
        /// The card that would exceed 31.
        card: Card,
        /// The running count before the play.
        count: u8,
    },
    /// The active player has a legal card available and may not say "go".
    MustPlay {
        /// The seat that tried to say "go" while holding a playable card.
        seat: Seat,
    },
}

/// Alias for [`IllegalMove`], matching the rejection naming used by sibling
/// crates.
pub type Reject = IllegalMove;

impl fmt::Display for IllegalMove {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IllegalMove::MatchOver => f.write_str("the match is already over"),
            IllegalMove::HandComplete => f.write_str("the hand is already complete"),
            IllegalMove::HandInProgress { phase } => {
                write!(f, "the hand is still in progress ({})", phase.as_str())
            }
            IllegalMove::NoCurrentPlayer { phase } => {
                write!(f, "no active player in phase {}", phase.as_str())
            }
            IllegalMove::NotYourTurn { expected, actual } => write!(
                f,
                "it is seat {}'s turn, not seat {}'s",
                expected.index(),
                actual.index()
            ),
            IllegalMove::ActionNotAllowed { phase, action } => write!(
                f,
                "action {action} is not allowed in phase {}",
                phase.as_str()
            ),
            IllegalMove::CardNotInHand { seat, card } => {
                write!(f, "seat {} does not hold {card}", seat.index())
            }
            IllegalMove::CannotDiscardSameCard { seat, card } => {
                write!(f, "seat {} cannot discard {card} twice", seat.index())
            }
            IllegalMove::ExceedsThirtyOne { card, count } => {
                write!(f, "playing {card} on count {count} would exceed 31")
            }
            IllegalMove::MustPlay { seat } => write!(
                f,
                "seat {} has a playable card and cannot say go",
                seat.index()
            ),
        }
    }
}

/// Why an explicit deck or permutation deal was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DealError {
    /// A [`Deck`](ldlt_cards::Deck) supplied to
    /// [`Game::from_deck`](crate::Game::from_deck) did not contain 52 cards.
    WrongDeckSize {
        /// The number of cards in the supplied deck.
        count: usize,
    },
    /// The same card appeared more than once in the permutation.
    DuplicateCard(Card),
    /// The match is already over and cannot be dealt another hand.
    MatchOver,
    /// The current hand must be completed before the next hand can start.
    HandInProgress {
        /// The phase in which the deal was attempted.
        phase: Phase,
    },
}

impl fmt::Display for DealError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DealError::WrongDeckSize { count } => {
                write!(f, "a Cribbage deal needs {DECK_LEN} cards, got {count}")
            }
            DealError::DuplicateCard(card) => write!(f, "duplicate card {card}"),
            DealError::MatchOver => f.write_str("the match is already over"),
            DealError::HandInProgress { phase } => {
                write!(f, "the hand is still in progress ({})", phase.as_str())
            }
        }
    }
}

/// Returns the Cribbage counting value of `card`.
///
/// Ace is 1, numbered cards are face value, and jack, queen, and king are 10.
#[must_use]
pub const fn card_value(card: Card) -> u8 {
    match card.rank() {
        Rank::Ace => 1,
        Rank::Two => 2,
        Rank::Three => 3,
        Rank::Four => 4,
        Rank::Five => 5,
        Rank::Six => 6,
        Rank::Seven => 7,
        Rank::Eight => 8,
        Rank::Nine => 9,
        Rank::Ten | Rank::Jack | Rank::Queen | Rank::King => 10,
    }
}

/// Returns `true` when `card` is a jack, which scores two for "his heels"
/// when it is turned as the starter.
#[must_use]
pub const fn is_heels(card: Card) -> bool {
    matches!(card.rank(), Rank::Jack)
}

/// Returns the Cribbage run-order index of `card`: ace is 0, two is 1, ...,
/// king is 12.
///
/// This differs from [`ldlt_cards::Rank::index`], which orders two through ace
/// for canonical encoding. Cribbage runs treat ace as low only.
#[must_use]
pub(crate) const fn run_rank_index(card: Card) -> u8 {
    match card.rank() {
        Rank::Ace => 0,
        Rank::Two => 1,
        Rank::Three => 2,
        Rank::Four => 3,
        Rank::Five => 4,
        Rank::Six => 5,
        Rank::Seven => 6,
        Rank::Eight => 7,
        Rank::Nine => 8,
        Rank::Ten => 9,
        Rank::Jack => 10,
        Rank::Queen => 11,
        Rank::King => 12,
    }
}
