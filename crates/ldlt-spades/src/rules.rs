//! Seats, teams, phases, actions, errors, and trick-winner rules.

use core::fmt;

use ldlt_cards::{Card, Suit};

use crate::state::TrickPlay;

/// Number of cards in a standard deck.
pub const DECK_LEN: usize = 52;

/// Number of cards dealt to each seat at the start of a hand.
pub const HAND_SIZE: usize = 13;

/// Number of tricks played in a complete hand.
pub const TRICKS_PER_HAND: u8 = 13;

/// Number of tricks in a complete hand, as a capacity.
pub const MAX_TRICKS: usize = 13;

/// Number of bids made in a complete bidding round.
pub const MAX_BIDS: usize = 4;

/// Default winning score for a new match.
pub const DEFAULT_WINNING_SCORE: i32 = 500;

/// Number of bags that triggers a bag penalty.
pub const BAGS_PER_PENALTY: u16 = 10;

/// Points deducted for each full set of ten bags.
pub const BAG_PENALTY: i32 = 100;

/// Points awarded or deducted for a nil bid.
pub const NIL_BONUS: i32 = 100;

/// Maximum number of actions returned by [`MoveList`](crate::MoveList).
///
/// Bidding has 14 legal values (`0..=13`); play has at most 13 cards.
pub const MAX_LEGAL_MOVES: usize = 14;

/// One of the four seats at the table, in clockwise order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Seat {
    /// Seat 0 (team 0, partner of seat 2).
    Zero,
    /// Seat 1 (team 1, partner of seat 3).
    One,
    /// Seat 2 (team 0, partner of seat 0).
    Two,
    /// Seat 3 (team 1, partner of seat 1).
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

    /// Returns this seat's partner (`0 <-> 2`, `1 <-> 3`).
    #[must_use]
    pub const fn partner(self) -> Self {
        match self {
            Seat::Zero => Seat::Two,
            Seat::One => Seat::Three,
            Seat::Two => Seat::Zero,
            Seat::Three => Seat::One,
        }
    }

    /// Returns the team this seat plays for (`{0, 2}` or `{1, 3}`).
    #[must_use]
    pub const fn team(self) -> Team {
        match self {
            Seat::Zero | Seat::Two => Team::Zero,
            Seat::One | Seat::Three => Team::One,
        }
    }
}

/// A partnership team.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Team {
    /// Seats 0 and 2.
    Zero,
    /// Seats 1 and 3.
    One,
}

impl Team {
    /// Both teams in canonical order.
    pub const ALL: [Team; 2] = [Team::Zero, Team::One];

    /// Returns the canonical zero-based team index (`0` or `1`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            Team::Zero => 0,
            Team::One => 1,
        }
    }

    /// Converts a canonical index back to a team, or `None` if it is above 1.
    #[must_use]
    pub const fn from_index(index: u8) -> Option<Self> {
        match index {
            0 => Some(Team::Zero),
            1 => Some(Team::One),
            _ => None,
        }
    }

    /// Returns the opposing team.
    #[must_use]
    pub const fn opponent(self) -> Self {
        match self {
            Team::Zero => Team::One,
            Team::One => Team::Zero,
        }
    }

    /// Returns the two seats that make up this team.
    #[must_use]
    pub const fn seats(self) -> [Seat; 2] {
        match self {
            Team::Zero => [Seat::Zero, Seat::Two],
            Team::One => [Seat::One, Seat::Three],
        }
    }
}

/// The current phase of a hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    /// All four seats bid once, starting left of the dealer.
    Bidding,
    /// The contract is set and thirteen tricks are being played.
    Playing,
    /// All thirteen tricks have been played and the hand has been scored.
    HandComplete,
}

impl Phase {
    /// Returns a stable lowercase name for the phase.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Phase::Bidding => "bidding",
            Phase::Playing => "playing",
            Phase::HandComplete => "hand_complete",
        }
    }
}

/// A player action accepted by [`Game::apply`](crate::Game::apply).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Bid `0..=13` tricks; `0` is a nil bid.
    Bid(u8),
    /// Play a card from the active seat's hand during the playing phase.
    PlayCard(Card),
}

/// The final outcome of a match.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MatchResult {
    /// The match is still in progress.
    Ongoing,
    /// One team has won the match.
    Win(Team),
    /// Both teams reached the winning score with equal scores.
    Tie,
}

impl MatchResult {
    /// Returns `true` when the match has ended (win or tie).
    #[must_use]
    pub const fn is_over(self) -> bool {
        !matches!(self, MatchResult::Ongoing)
    }

    /// Returns the winning team, or `None` while ongoing or after a tie.
    #[must_use]
    pub const fn winner(self) -> Option<Team> {
        match self {
            MatchResult::Win(team) => Some(team),
            MatchResult::Ongoing | MatchResult::Tie => None,
        }
    }
}

/// Why an action was rejected.
///
/// Rejected actions never mutate game state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IllegalMove {
    /// The match is already over.
    MatchOver,
    /// The current hand is complete; start the next hand first.
    HandComplete,
    /// The current hand is still in progress and cannot be replaced by
    /// `start_next_hand`.
    HandNotComplete {
        /// The phase in which the call was attempted.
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
    /// A bid was above 13.
    InvalidBid {
        /// The rejected bid.
        bid: u8,
    },
    /// Nil bids (`Bid(0)`) are disabled by configuration.
    NilBidsDisabled,
    /// The seat does not hold the card it tried to play.
    CardNotInHand {
        /// The seat that attempted the action.
        seat: Seat,
        /// The card that is not in that seat's hand.
        card: Card,
    },
    /// The seat must follow the trick's led suit.
    MustFollowSuit {
        /// The rejected card.
        card: Card,
        /// The led suit of the current trick.
        led_suit: Suit,
    },
    /// Spades are not broken and the seat has a non-spade card to lead.
    MustNotLeadSpades {
        /// The rejected spade lead.
        card: Card,
    },
}

/// Alias for [`IllegalMove`], matching the rejection naming used by sibling crates.
pub type Reject = IllegalMove;

impl fmt::Display for IllegalMove {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IllegalMove::MatchOver => f.write_str("the match is already over"),
            IllegalMove::HandComplete => f.write_str("the hand is already complete"),
            IllegalMove::HandNotComplete { phase } => {
                write!(f, "the hand is not complete (phase {})", phase.as_str())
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
            IllegalMove::ActionNotAllowed { phase, action } => {
                write!(
                    f,
                    "action {action:?} is not allowed in phase {}",
                    phase.as_str()
                )
            }
            IllegalMove::InvalidBid { bid } => write!(f, "bid {bid} is outside 0..=13"),
            IllegalMove::NilBidsDisabled => f.write_str("nil bids are disabled"),
            IllegalMove::CardNotInHand { seat, card } => {
                write!(f, "seat {} does not hold {card}", seat.index())
            }
            IllegalMove::MustFollowSuit { card, led_suit } => {
                write!(f, "{card} does not follow the led suit {led_suit:?}")
            }
            IllegalMove::MustNotLeadSpades { card } => {
                write!(f, "cannot lead {card} while spades are unbroken")
            }
        }
    }
}

/// Why an explicit deck permutation was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DealError {
    /// A deck did not contain exactly 52 cards.
    WrongCardCount {
        /// Required card count.
        expected: usize,
        /// Supplied card count.
        actual: usize,
    },
    /// The same card appeared more than once in the permutation.
    DuplicateCard(Card),
    /// The match is already over and cannot be dealt another hand.
    MatchOver,
    /// The hand must be complete before starting the next hand.
    HandNotComplete {
        /// The phase in which the call was attempted.
        phase: Phase,
    },
}

impl fmt::Display for DealError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DealError::WrongCardCount { expected, actual } => {
                write!(f, "expected {expected} cards, got {actual}")
            }
            DealError::DuplicateCard(card) => write!(f, "duplicate card {card}"),
            DealError::MatchOver => f.write_str("the match is already over"),
            DealError::HandNotComplete { phase } => {
                write!(f, "the hand is not complete (phase {})", phase.as_str())
            }
        }
    }
}

fn card_beats(card: Card, incumbent: Card, led_suit: Suit) -> bool {
    let card_is_spade = card.suit() == Suit::Spades;
    let incumbent_is_spade = incumbent.suit() == Suit::Spades;
    if card_is_spade && !incumbent_is_spade {
        return true;
    }
    if !card_is_spade && incumbent_is_spade {
        return false;
    }
    if card_is_spade {
        return card.rank() > incumbent.rank();
    }
    if card.suit() == led_suit && incumbent.suit() == led_suit {
        return card.rank() > incumbent.rank();
    }
    if card.suit() == led_suit {
        return true;
    }
    if incumbent.suit() == led_suit {
        return false;
    }
    false
}

/// Returns the winning play of a trick, or `None` for an empty slice.
///
/// The first play establishes the led suit. Any spade beats any non-spade,
/// and spades compare by rank; otherwise only cards of the led suit can win,
/// comparing by rank. Off-suit non-spade cards never win.
#[must_use]
pub fn trick_winner(plays: &[TrickPlay]) -> Option<Seat> {
    let first = *plays.first()?;
    let led_suit = first.card.suit();
    let mut best = first;
    for &play in &plays[1..] {
        if card_beats(play.card, best.card, led_suit) {
            best = play;
        }
    }
    Some(best.player)
}
