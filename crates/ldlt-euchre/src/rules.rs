//! Seats, teams, phases, actions, errors, and Euchre card-ordering rules.

use core::fmt;

use ldlt_cards::{Card, Rank, Suit};

/// Number of cards in a Euchre deck.
pub const EUCHRE_DECK_LEN: usize = 24;

/// Number of cards dealt to each seat at the start of a hand.
pub const HAND_SIZE: usize = 5;

/// Maximum number of cards a seat can hold (the dealer after picking up).
pub const MAX_HAND_SIZE: usize = 6;

/// Number of tricks played in a complete hand.
pub const TRICKS_PER_HAND: u8 = 5;

/// Number of tricks played in a complete hand, as a capacity.
pub const MAX_TRICKS: usize = 5;

/// Default winning score for a new match.
pub const DEFAULT_WINNING_SCORE: u16 = 10;

/// Maximum number of actions returned by [`MoveList`](crate::MoveList).
pub const MAX_LEGAL_MOVES: usize = 8;

/// Maximum number of records in a hand's bidding history.
pub const MAX_BIDDING_HISTORY: usize = 8;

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
}

/// The current phase of a hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    /// First bidding round: seats may pass or order up the upcard.
    OrderUp,
    /// Second bidding round: seats may pass or name a different trump.
    CallTrump,
    /// The dealer holds six cards and must discard one.
    DealerDiscard,
    /// Cards are being played, five tricks in total.
    Playing,
    /// The hand has been scored or passed out.
    HandComplete,
}

impl Phase {
    /// Returns a stable lowercase name for the phase.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Phase::OrderUp => "order_up",
            Phase::CallTrump => "call_trump",
            Phase::DealerDiscard => "dealer_discard",
            Phase::Playing => "playing",
            Phase::HandComplete => "hand_complete",
        }
    }
}

/// A player action accepted by [`Game::apply`](crate::Game::apply).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Pass during either bidding round.
    Pass,
    /// Order up the upcard during the first bidding round.
    OrderUp,
    /// Call a trump suit during the second bidding round.
    CallTrump(Suit),
    /// Dealer discards one card after picking up the upcard.
    Discard(Card),
    /// Play one card from the active seat's hand.
    PlayCard(Card),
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
    /// The dealer may not pass in round two when stick-the-dealer is enabled.
    DealerMustCall {
        /// The dealer who is forced to call trump.
        seat: Seat,
    },
    /// Round two cannot name the upcard's suit as trump.
    CannotCallUpcardSuit {
        /// The rejected trump suit.
        suit: Suit,
    },
    /// The seat does not hold the card it tried to discard or play.
    CardNotInHand {
        /// The seat that attempted the action.
        seat: Seat,
        /// The card that is not in that seat's hand.
        card: Card,
    },
    /// The seat must follow the trick's effective led suit.
    MustFollowSuit {
        /// The rejected card.
        card: Card,
        /// The effective suit led in the current trick.
        led_suit: Suit,
    },
    /// Internal invariant: an order-up attempt had no upcard.
    NoUpcard,
    /// Internal invariant: trump was not set before play.
    NoTrump,
    /// Internal invariant: no maker was set before play.
    NoMaker,
}

/// Alias for [`IllegalMove`], matching the rejection naming used by sibling crates.
pub type Reject = IllegalMove;

impl fmt::Display for IllegalMove {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IllegalMove::MatchOver => f.write_str("the match is already over"),
            IllegalMove::HandComplete => f.write_str("the hand is already complete"),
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
            IllegalMove::DealerMustCall { seat } => {
                write!(f, "seat {} is the dealer and must call trump", seat.index())
            }
            IllegalMove::CannotCallUpcardSuit { suit } => {
                write!(f, "cannot call the upcard suit {suit:?} in round two")
            }
            IllegalMove::CardNotInHand { seat, card } => {
                write!(f, "seat {} does not hold {card}", seat.index())
            }
            IllegalMove::MustFollowSuit { card, led_suit } => {
                write!(f, "{card} does not follow the led suit {led_suit:?}")
            }
            IllegalMove::NoUpcard => f.write_str("there is no upcard"),
            IllegalMove::NoTrump => f.write_str("trump has not been set"),
            IllegalMove::NoMaker => f.write_str("the maker has not been set"),
        }
    }
}

/// Why an explicit deck permutation was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DealError {
    /// The card is not part of the 24-card Euchre deck (rank below nine).
    InvalidCard(Card),
    /// The same card appeared more than once in the permutation.
    DuplicateCard(Card),
    /// The match is already over and cannot be dealt another hand.
    MatchOver,
}

impl fmt::Display for DealError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DealError::InvalidCard(card) => write!(f, "{card} is not a Euchre card"),
            DealError::DuplicateCard(card) => write!(f, "duplicate card {card}"),
            DealError::MatchOver => f.write_str("the match is already over"),
        }
    }
}

const fn same_color(a: Suit, b: Suit) -> bool {
    matches!(
        (a, b),
        (Suit::Clubs, Suit::Spades)
            | (Suit::Spades, Suit::Clubs)
            | (Suit::Diamonds, Suit::Hearts)
            | (Suit::Hearts, Suit::Diamonds)
    )
}

/// Returns `true` if `card` is the right bower for `trump`.
#[must_use]
pub const fn is_right_bower(card: Card, trump: Suit) -> bool {
    match card.rank() {
        Rank::Jack => card.suit().index() == trump.index(),
        _ => false,
    }
}

/// Returns `true` if `card` is the left bower for `trump`: the jack of the
/// same-color suit that is not `trump`.
#[must_use]
pub const fn is_left_bower(card: Card, trump: Suit) -> bool {
    match card.rank() {
        Rank::Jack => card.suit().index() != trump.index() && same_color(card.suit(), trump),
        _ => false,
    }
}

/// Returns the suit a card counts as for following suit and trick strength.
///
/// The left bower is treated as a trump card. With no trump (or no bower),
/// this is simply the card's printed suit.
#[must_use]
pub const fn effective_suit(card: Card, trump: Option<Suit>) -> Suit {
    match trump {
        Some(suit) => {
            if is_left_bower(card, suit) {
                suit
            } else {
                card.suit()
            }
        }
        None => card.suit(),
    }
}

/// Strength of a trump card, from `9` (lowest) through `T`, `Q`, `K`, `A`,
/// left bower (`6`), and right bower (`7`).
///
/// Returns `None` if `card` is not a trump card for `trump`.
#[must_use]
pub const fn trump_strength(card: Card, trump: Suit) -> Option<u8> {
    let is_trump_suit = card.suit().index() == trump.index();
    match card.rank() {
        Rank::Jack => {
            if is_trump_suit {
                Some(7)
            } else if same_color(card.suit(), trump) {
                Some(6)
            } else {
                None
            }
        }
        _ if !is_trump_suit => None,
        Rank::Nine => Some(1),
        Rank::Ten => Some(2),
        Rank::Queen => Some(3),
        Rank::King => Some(4),
        Rank::Ace => Some(5),
        _ => None,
    }
}

/// Strength of a non-trump card within its own suit, from `9` (lowest)
/// through `A` (highest).
///
/// Returns `None` for ranks below nine.
#[must_use]
pub const fn non_trump_strength(card: Card) -> Option<u8> {
    match card.rank() {
        Rank::Nine => Some(1),
        Rank::Ten => Some(2),
        Rank::Jack => Some(3),
        Rank::Queen => Some(4),
        Rank::King => Some(5),
        Rank::Ace => Some(6),
        _ => None,
    }
}

/// Returns a lexicographic strength key for a card in a trick.
///
/// The first element is the category:
///
/// - `2` for any trump (including both bowers),
/// - `1` for a non-trump card in the effective led suit,
/// - `0` for an off-suit discard.
///
/// The second element breaks ties within the category using
/// [`trump_strength`] or [`non_trump_strength`]. Any trump beats any
/// non-trump, and a led-suit card beats an off-suit card.
#[must_use]
pub const fn trick_strength(card: Card, led_suit: Suit, trump: Suit) -> (u8, u8) {
    let effective = effective_suit(card, Some(trump));
    if effective.index() == trump.index() {
        let strength = match trump_strength(card, trump) {
            Some(value) => value,
            None => 0,
        };
        (2, strength)
    } else if effective.index() == led_suit.index() {
        let strength = match non_trump_strength(card) {
            Some(value) => value,
            None => 0,
        };
        (1, strength)
    } else {
        (0, 0)
    }
}
