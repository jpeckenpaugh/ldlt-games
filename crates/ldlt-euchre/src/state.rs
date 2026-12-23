//! Fixed-capacity state containers: hands, move lists, bounded histories,
//! results, events, and configuration.

use core::fmt;

use ldlt_cards::{Card, Rank, Suit};

use crate::rules::{
    Action, Phase, Seat, Team, DEFAULT_WINNING_SCORE, MAX_BIDDING_HISTORY, MAX_HAND_SIZE,
    MAX_LEGAL_MOVES, MAX_TRICKS,
};

/// Placeholder used in unused fixed-capacity slots. It is a valid Euchre card
/// and is never exposed as a live value.
pub(crate) const PLACEHOLDER_CARD: Card = Card::new(Rank::Nine, Suit::Clubs);

/// A fixed-capacity hand of up to [`MAX_HAND_SIZE`] cards.
///
/// Live cards are kept sorted in canonical card order, which is suit order
/// (`Clubs`, `Diamonds`, `Hearts`, `Spades`) and then rank order (`9` through
/// `A` for a Euchre deck). Slots beyond `len` are never observed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Hand {
    cards: [Card; MAX_HAND_SIZE],
    len: u8,
}

impl fmt::Debug for Hand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Hand")
            .field("cards", &self.as_slice())
            .finish()
    }
}

impl Hand {
    /// Returns an empty hand.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            cards: [PLACEHOLDER_CARD; MAX_HAND_SIZE],
            len: 0,
        }
    }

    /// Returns the number of cards in the hand.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when the hand has no cards.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the live cards in sorted order.
    #[must_use]
    pub fn as_slice(&self) -> &[Card] {
        &self.cards[..self.len as usize]
    }

    /// Returns the cards in sorted order as an iterator.
    pub fn iter(&self) -> core::slice::Iter<'_, Card> {
        self.as_slice().iter()
    }

    /// Returns `true` if the hand contains `card`.
    #[must_use]
    pub fn contains(&self, card: Card) -> bool {
        self.as_slice().contains(&card)
    }

    pub(crate) fn insert_sorted(&mut self, card: Card) -> bool {
        if self.contains(card) || self.len as usize >= MAX_HAND_SIZE {
            return false;
        }
        let len = self.len as usize;
        let mut position = len;
        for (index, &existing) in self.cards[..len].iter().enumerate() {
            if existing > card {
                position = index;
                break;
            }
        }
        self.cards.copy_within(position..len, position + 1);
        self.cards[position] = card;
        self.len += 1;
        true
    }

    pub(crate) fn remove(&mut self, card: Card) -> bool {
        let len = self.len as usize;
        let Some(position) = self.cards[..len].iter().position(|&c| c == card) else {
            return false;
        };
        self.cards.copy_within(position + 1..len, position);
        self.cards[len - 1] = PLACEHOLDER_CARD;
        self.len -= 1;
        true
    }
}

impl Default for Hand {
    fn default() -> Self {
        Self::empty()
    }
}

/// A fixed-capacity ordered list of legal actions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MoveList {
    actions: [Action; MAX_LEGAL_MOVES],
    len: u8,
}

impl MoveList {
    /// Returns an empty move list.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            actions: [Action::Pass; MAX_LEGAL_MOVES],
            len: 0,
        }
    }

    /// Returns the number of legal actions.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when there are no legal actions.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the legal actions in canonical order.
    #[must_use]
    pub fn as_slice(&self) -> &[Action] {
        &self.actions[..self.len as usize]
    }

    /// Returns the legal actions as an iterator.
    pub fn iter(&self) -> core::slice::Iter<'_, Action> {
        self.as_slice().iter()
    }

    /// Returns `true` if the list contains `action`.
    #[must_use]
    pub fn contains(&self, action: Action) -> bool {
        self.as_slice().contains(&action)
    }

    pub(crate) fn push(&mut self, action: Action) {
        let len = self.len as usize;
        if len < MAX_LEGAL_MOVES {
            self.actions[len] = action;
            self.len += 1;
        }
    }
}

impl Default for MoveList {
    fn default() -> Self {
        Self::new()
    }
}

/// A single bidding record action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BidAction {
    /// A pass in the indicated round.
    Pass,
    /// An order-up in round one.
    OrderUp {
        /// The upcard suit that becomes trump.
        trump: Suit,
        /// The dealer who must pick up the upcard and discard.
        dealer: Seat,
    },
    /// A round-two trump call.
    CallTrump {
        /// The named trump suit.
        trump: Suit,
    },
}

/// One entry in a hand's bidding history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BidRecord {
    /// The seat that acted.
    pub player: Seat,
    /// `1` for order-up bidding, `2` for call-trump bidding.
    pub round: u8,
    /// What the seat did.
    pub action: BidAction,
}

const EMPTY_BID_RECORD: BidRecord = BidRecord {
    player: Seat::Zero,
    round: 0,
    action: BidAction::Pass,
};

/// Bounded bidding history for one hand (at most [`MAX_BIDDING_HISTORY`] entries).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BiddingHistory {
    records: [BidRecord; MAX_BIDDING_HISTORY],
    len: u8,
}

impl fmt::Debug for BiddingHistory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BiddingHistory")
            .field("records", &self.as_slice())
            .finish()
    }
}

impl BiddingHistory {
    /// Returns an empty history.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            records: [EMPTY_BID_RECORD; MAX_BIDDING_HISTORY],
            len: 0,
        }
    }

    /// Returns the number of records.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when the history is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns all records in chronological order.
    #[must_use]
    pub fn as_slice(&self) -> &[BidRecord] {
        &self.records[..self.len as usize]
    }

    /// Returns all records as an iterator.
    pub fn iter(&self) -> core::slice::Iter<'_, BidRecord> {
        self.as_slice().iter()
    }

    /// Returns the record at `index`, if present.
    #[must_use]
    pub fn get(&self, index: usize) -> Option<&BidRecord> {
        self.as_slice().get(index)
    }

    pub(crate) fn push(&mut self, record: BidRecord) {
        let len = self.len as usize;
        if len < MAX_BIDDING_HISTORY {
            self.records[len] = record;
            self.len += 1;
        }
    }
}

impl Default for BiddingHistory {
    fn default() -> Self {
        Self::new()
    }
}

/// One card played into a trick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrickPlay {
    /// The seat that played the card.
    pub player: Seat,
    /// The card played.
    pub card: Card,
}

const EMPTY_TRICK_PLAY: TrickPlay = TrickPlay {
    player: Seat::Zero,
    card: PLACEHOLDER_CARD,
};

/// The trick currently in progress (up to four plays).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Trick {
    plays: [TrickPlay; 4],
    len: u8,
}

impl fmt::Debug for Trick {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Trick")
            .field("plays", &self.as_slice())
            .finish()
    }
}

impl Trick {
    /// Returns an empty trick.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            plays: [EMPTY_TRICK_PLAY; 4],
            len: 0,
        }
    }

    /// Returns the number of cards played so far.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when no card has been played.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the plays in turn order, starting with the leader.
    #[must_use]
    pub fn as_slice(&self) -> &[TrickPlay] {
        &self.plays[..self.len as usize]
    }

    /// Returns the plays in turn order as an iterator.
    pub fn iter(&self) -> core::slice::Iter<'_, TrickPlay> {
        self.as_slice().iter()
    }

    /// Returns the first (led) play, if any.
    #[must_use]
    pub fn first(&self) -> Option<TrickPlay> {
        self.as_slice().first().copied()
    }

    pub(crate) fn push(&mut self, play: TrickPlay) {
        let len = self.len as usize;
        if len < 4 {
            self.plays[len] = play;
            self.len += 1;
        }
    }
}

impl Default for Trick {
    fn default() -> Self {
        Self::empty()
    }
}

/// A completed trick recorded in public history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrickRecord {
    /// The seat that led the trick.
    pub leader: Seat,
    /// The seat that won the trick.
    pub winner: Seat,
    /// The effective suit led (after applying bower rules).
    pub led_suit: Suit,
    /// The four plays in turn order.
    pub plays: [TrickPlay; 4],
}

const EMPTY_TRICK_RECORD: TrickRecord = TrickRecord {
    leader: Seat::Zero,
    winner: Seat::Zero,
    led_suit: Suit::Clubs,
    plays: [EMPTY_TRICK_PLAY; 4],
};

/// Bounded history of completed tricks (at most [`MAX_TRICKS`] records).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TrickHistory {
    records: [TrickRecord; MAX_TRICKS],
    len: u8,
}

impl fmt::Debug for TrickHistory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrickHistory")
            .field("records", &self.as_slice())
            .finish()
    }
}

impl TrickHistory {
    /// Returns an empty trick history.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            records: [EMPTY_TRICK_RECORD; MAX_TRICKS],
            len: 0,
        }
    }

    /// Returns the number of completed tricks.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when no trick has completed.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns all completed tricks in chronological order.
    #[must_use]
    pub fn as_slice(&self) -> &[TrickRecord] {
        &self.records[..self.len as usize]
    }

    /// Returns all completed tricks as an iterator.
    pub fn iter(&self) -> core::slice::Iter<'_, TrickRecord> {
        self.as_slice().iter()
    }

    /// Returns the record at `index`, if present.
    #[must_use]
    pub fn get(&self, index: usize) -> Option<&TrickRecord> {
        self.as_slice().get(index)
    }

    pub(crate) fn push(&mut self, record: TrickRecord) {
        let len = self.len as usize;
        if len < MAX_TRICKS {
            self.records[len] = record;
            self.len += 1;
        }
    }
}

impl Default for TrickHistory {
    fn default() -> Self {
        Self::new()
    }
}

/// The scored outcome of a completed hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScoredHand {
    /// The team that received points.
    pub winner_team: Team,
    /// The team that named trump / ordered up.
    pub maker_team: Team,
    /// Tricks won by the maker team.
    pub maker_tricks: u8,
    /// Tricks won by the defending team.
    pub defender_tricks: u8,
    /// Points awarded to the winner.
    pub points: u8,
    /// `true` when the maker team won fewer than three tricks.
    pub euchred: bool,
    /// `true` when the maker team won all five tricks.
    pub march: bool,
    /// `true` when this hand ended the match.
    pub game_over: bool,
}

/// The result of a completed hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandResult {
    /// Everyone passed and the hand was not played.
    PassedOut,
    /// The hand was played and scored.
    Scored(ScoredHand),
}

impl HandResult {
    /// Returns `true` when the hand was passed out without scoring.
    #[must_use]
    pub const fn is_passed_out(self) -> bool {
        matches!(self, HandResult::PassedOut)
    }

    /// Returns the scoring details for a played hand.
    #[must_use]
    pub const fn scored(self) -> Option<ScoredHand> {
        match self {
            HandResult::PassedOut => None,
            HandResult::Scored(scored) => Some(scored),
        }
    }
}

/// A successfully applied action and the public consequences of the transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    /// The seat whose action was applied.
    pub actor: Seat,
    /// The action that was applied.
    pub action: Action,
    /// The phase before the action.
    pub phase_before: Phase,
    /// The phase after the action.
    pub phase_after: Phase,
    /// Set when the action completed a trick.
    pub trick_winner: Option<Seat>,
    /// Set when the action completed the hand (passed out or scored).
    pub hand_result: Option<HandResult>,
    /// `true` when the match is over after this action.
    pub match_over: bool,
}

/// Match configuration.
///
/// `seed` is used for the first hand dealt by [`Game::new`](crate::Game::new).
/// `dealer` is the initial dealer seat. `winning_score` values of zero are
/// normalized to one when a game is constructed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Score needed to win the match (default 10; normalized to at least 1).
    pub winning_score: u16,
    /// Whether the dealer is forced to call trump in round two (default true).
    pub stick_the_dealer: bool,
    /// Seed used for the first deal.
    pub seed: u64,
    /// Initial dealer seat.
    pub dealer: Seat,
}

/// Alias for [`Config`].
pub type Rules = Config;

impl Config {
    /// Creates a configuration with the given initial seed and defaults:
    /// winning score 10, stick-the-dealer enabled, dealer seat 0.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            winning_score: DEFAULT_WINNING_SCORE,
            stick_the_dealer: true,
            seed,
            dealer: Seat::Zero,
        }
    }
}

impl Default for Config {
    fn default() -> Self {
        Self::new(0)
    }
}
