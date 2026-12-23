//! Seats, pass directions, phases, actions, errors, and Hearts card helpers.

use core::fmt;

use ldlt_cards::{Card, Rank, Suit};

/// The number of cards in a standard deck.
pub const DECK_LEN: usize = 52;

/// The number of cards dealt to each seat at the start of a hand.
pub const HAND_SIZE: usize = 13;

/// The maximum number of cards a seat can hold.
pub const MAX_HAND_SIZE: usize = 13;

/// The number of tricks played in a complete hand.
pub const TRICKS_PER_HAND: u8 = 13;

/// The number of tricks played in a complete hand, as a capacity.
pub const MAX_TRICKS: usize = 13;

/// The number of cards each seat passes during the passing phase.
pub const PASS_CARD_COUNT: usize = 3;

/// The default score at which a match ends.
pub const DEFAULT_WINNING_SCORE: u16 = 100;

/// The maximum number of actions returned by [`MoveList`](crate::MoveList).
///
/// This is `C(13, 3) = 286`, the number of possible pass selections from a
/// 13-card hand.
pub const MAX_LEGAL_MOVES: usize = 286;

/// The queen of spades, worth 13 penalty points.
pub const QUEEN_OF_SPADES: Card = Card::new(Rank::Queen, Suit::Spades);

/// Points for each heart in a trick.
pub const POINTS_PER_HEART: u8 = 1;

/// Points for the queen of spades.
pub const POINTS_QUEEN_OF_SPADES: u8 = 13;

/// Total penalty points in a hand (13 hearts plus the queen of spades).
pub const TOTAL_HAND_POINTS: u8 = 26;

/// One of the four seats at the table, in clockwise order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Seat {
    /// Seat 0.
    Zero,
    /// Seat 1.
    One,
    /// Seat 2.
    Two,
    /// Seat 3.
    Three,
}

impl Seat {
    /// All four seats in clockwise order.
    pub const ALL: [Seat; 4] = [Seat::Zero, Seat::One, Seat::Two, Seat::Three];

    /// Returns the canonical zero-based seat index (`0..=3`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            Seat::Zero => 0,
            Seat::One => 1,
            Seat::Two => 2,
            Seat::Three => 3,
        }
    }

    /// Converts a canonical index back to a seat, or `None` if it is above 3.
    #[must_use]
    pub const fn from_index(index: u8) -> Option<Self> {
        match index {
            0 => Some(Seat::Zero),
            1 => Some(Seat::One),
            2 => Some(Seat::Two),
            3 => Some(Seat::Three),
            _ => None,
        }
    }

    /// Returns the next seat clockwise (`seat + 1 mod 4`).
    #[must_use]
    pub const fn next(self) -> Self {
        match self {
            Seat::Zero => Seat::One,
            Seat::One => Seat::Two,
            Seat::Two => Seat::Three,
            Seat::Three => Seat::Zero,
        }
    }

    /// Returns the previous seat counter-clockwise (`seat + 3 mod 4`).
    #[must_use]
    pub const fn previous(self) -> Self {
        match self {
            Seat::Zero => Seat::Three,
            Seat::One => Seat::Zero,
            Seat::Two => Seat::One,
            Seat::Three => Seat::Two,
        }
    }

    /// Returns the seat directly across the table (`seat + 2 mod 4`).
    #[must_use]
    pub const fn across(self) -> Self {
        self.next().next()
    }
}

/// The direction cards are passed for a hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PassDirection {
    /// Each seat passes to the next seat clockwise.
    Left,
    /// Each seat passes to the previous seat counter-clockwise.
    Right,
    /// Each seat passes to the seat directly across the table.
    Across,
    /// No cards are passed this hand.
    Hold,
}

impl PassDirection {
    /// All four pass directions in rotation order.
    pub const ALL: [PassDirection; 4] = [
        PassDirection::Left,
        PassDirection::Right,
        PassDirection::Across,
        PassDirection::Hold,
    ];

    /// Returns the next direction in the standard rotation
    /// (`Left -> Right -> Across -> Hold -> Left`).
    #[must_use]
    pub const fn next(self) -> Self {
        match self {
            PassDirection::Left => PassDirection::Right,
            PassDirection::Right => PassDirection::Across,
            PassDirection::Across => PassDirection::Hold,
            PassDirection::Hold => PassDirection::Left,
        }
    }

    /// Returns a stable lowercase name for the direction.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            PassDirection::Left => "left",
            PassDirection::Right => "right",
            PassDirection::Across => "across",
            PassDirection::Hold => "hold",
        }
    }

    /// Returns the recipient seat for a pass from `seat`, or `None` for
    /// [`PassDirection::Hold`].
    #[must_use]
    pub const fn recipient(self, seat: Seat) -> Option<Seat> {
        match self {
            PassDirection::Left => Some(seat.next()),
            PassDirection::Right => Some(seat.previous()),
            PassDirection::Across => Some(seat.across()),
            PassDirection::Hold => None,
        }
    }

    /// Returns `true` for [`PassDirection::Hold`].
    #[must_use]
    pub const fn is_hold(self) -> bool {
        matches!(self, PassDirection::Hold)
    }
}

/// The current phase of a hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    /// Seats are choosing three cards to pass, starting left of the dealer.
    Passing,
    /// Cards are being played, 13 tricks in total.
    Playing,
    /// The hand has been scored.
    HandComplete,
}

impl Phase {
    /// Returns a stable lowercase name for the phase.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Phase::Passing => "passing",
            Phase::Playing => "playing",
            Phase::HandComplete => "hand_complete",
        }
    }

    /// Returns `true` for [`Phase::Passing`].
    #[must_use]
    pub const fn is_passing(self) -> bool {
        matches!(self, Phase::Passing)
    }

    /// Returns `true` for [`Phase::Playing`].
    #[must_use]
    pub const fn is_playing(self) -> bool {
        matches!(self, Phase::Playing)
    }

    /// Returns `true` for [`Phase::HandComplete`].
    #[must_use]
    pub const fn is_hand_complete(self) -> bool {
        matches!(self, Phase::HandComplete)
    }
}

/// A player action accepted by [`Game::apply`](crate::Game::apply).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Choose three distinct cards from the active seat's hand to pass.
    ///
    /// The array is normalized to ascending canonical card order.
    Pass([Card; 3]),
    /// Play one card from the active seat's hand.
    PlayCard(Card),
}

/// Why an action or hand transition was rejected.
///
/// Rejected actions never mutate game state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IllegalMove {
    /// The match is already over.
    MatchOver,
    /// The current hand is complete; start the next hand first.
    HandComplete,
    /// The current hand is still in progress; finish it before starting the
    /// next hand.
    HandInProgress,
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
    /// The seat does not hold the card it tried to pass or play.
    CardNotInHand {
        /// The seat that attempted the action.
        seat: Seat,
        /// The card that is not in that seat's hand.
        card: Card,
    },
    /// A pass selection repeated a card.
    DuplicatePassCard {
        /// The seat that attempted the pass.
        seat: Seat,
        /// The repeated card.
        card: Card,
    },
    /// A heart was led before hearts were broken while holding a non-heart.
    HeartsNotBroken {
        /// The seat that attempted the lead.
        seat: Seat,
        /// The rejected heart.
        card: Card,
    },
    /// A heart or queen of spades was played on the first trick while the
    /// seat held an alternative non-point card.
    FirstTrickPointCard {
        /// The seat that attempted the play.
        seat: Seat,
        /// The rejected point card.
        card: Card,
    },
    /// The seat did not follow the led suit despite holding it.
    MustFollowSuit {
        /// The seat that attempted the play.
        seat: Seat,
        /// The rejected card.
        card: Card,
        /// The suit led in the current trick.
        led_suit: Suit,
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
            IllegalMove::HandInProgress => f.write_str("the hand is still in progress"),
            IllegalMove::NoCurrentPlayer { phase } => {
                write!(f, "no active player in phase {}", phase.as_str())
            }
            IllegalMove::NotYourTurn { expected, actual } => write!(
                f,
                "it is seat {}'s turn, not seat {}'s",
                expected.index(),
                actual.index()
            ),
            IllegalMove::ActionNotAllowed { phase, action } => {
                write!(
                    f,
                    "action {action:?} is not allowed in phase {}",
                    phase.as_str()
                )
            }
            IllegalMove::CardNotInHand { seat, card } => {
                write!(f, "seat {} does not hold {card}", seat.index())
            }
            IllegalMove::DuplicatePassCard { seat, card } => {
                write!(f, "seat {} selected {card} more than once to pass", seat.index())
            }
            IllegalMove::HeartsNotBroken { seat, card } => write!(
                f,
                "seat {} cannot lead {card} before hearts are broken",
                seat.index()
            ),
            IllegalMove::FirstTrickPointCard { seat, card } => write!(
                f,
                "seat {} cannot play point card {card} on the first trick while holding a non-point card",
                seat.index()
            ),
            IllegalMove::MustFollowSuit {
                seat,
                card,
                led_suit,
            } => write!(
                f,
                "seat {} must follow the led suit {led_suit:?}; cannot play {card}",
                seat.index()
            ),
        }
    }
}

/// Why an explicit deal was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DealError {
    /// The supplied deck or permutation did not contain exactly 52 cards.
    WrongCardCount {
        /// The number of cards supplied.
        count: usize,
    },
    /// The same card appeared more than once in the permutation.
    DuplicateCard(Card),
    /// The match is already over and cannot be dealt another hand.
    MatchOver,
    /// The current hand is still in progress; finish it before starting the
    /// next hand.
    HandInProgress,
}

impl fmt::Display for DealError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DealError::WrongCardCount { count } => {
                write!(f, "a Hearts deal needs 52 cards, got {count}")
            }
            DealError::DuplicateCard(card) => write!(f, "duplicate card {card}"),
            DealError::MatchOver => f.write_str("the match is already over"),
            DealError::HandInProgress => f.write_str("the hand is still in progress"),
        }
    }
}

/// Returns `true` if `card` is a heart.
#[must_use]
pub const fn is_heart(card: Card) -> bool {
    matches!(card.suit(), Suit::Hearts)
}

/// Returns `true` if `card` is the queen of spades.
#[must_use]
pub const fn is_queen_of_spades(card: Card) -> bool {
    matches!(card.suit(), Suit::Spades) && matches!(card.rank(), Rank::Queen)
}

/// Returns `true` if `card` is a point card: any heart or the queen of spades.
#[must_use]
pub const fn is_point_card(card: Card) -> bool {
    is_heart(card) || is_queen_of_spades(card)
}

/// Returns the penalty points carried by `card`: 13 for the queen of spades,
/// 1 for any other heart, and 0 otherwise.
#[must_use]
pub const fn points_for_card(card: Card) -> u8 {
    if is_queen_of_spades(card) {
        POINTS_QUEEN_OF_SPADES
    } else if is_heart(card) {
        POINTS_PER_HEART
    } else {
        0
    }
}
