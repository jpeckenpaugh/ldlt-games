//! Fixed-capacity hands, move lists, bounded histories, results, events, and
//! configuration.

use core::fmt;

use ldlt_cards::{Card, Rank, Suit};

use crate::rules::{
    Action, MatchResult, Phase, Seat, Team, DEFAULT_WINNING_SCORE, MAX_BIDS, MAX_LEGAL_MOVES,
    MAX_TRICKS,
};

/// Placeholder used in unused fixed-capacity slots. It is a valid card and is
/// never exposed as a live value.
pub(crate) const PLACEHOLDER_CARD: Card = Card::new(Rank::Two, Suit::Clubs);

/// A fixed-capacity hand of up to thirteen cards.
///
/// Live cards are kept sorted in canonical card order: suit order (`Clubs`,
/// `Diamonds`, `Hearts`, `Spades`) and then rank order (`Two` through `Ace`).
/// Slots beyond `len` are never observed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Hand {
    cards: [Card; 13],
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
            cards: [PLACEHOLDER_CARD; 13],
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

    /// Returns the live cards in sorted canonical order.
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
        if self.contains(card) || self.len as usize >= self.cards.len() {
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
        let Some(position) = self.cards[..len].iter().position(|&held| held == card) else {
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
            actions: [Action::Bid(0); MAX_LEGAL_MOVES],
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

/// Alias for [`MoveList`], matching the legal-action naming used by sibling crates.
pub type LegalActions = MoveList;

/// One submitted bid, in bidding order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BidRecord {
    /// The seat that bid.
    pub player: Seat,
    /// The bid value (`0` is nil).
    pub bid: u8,
}

const EMPTY_BID_RECORD: BidRecord = BidRecord {
    player: Seat::Zero,
    bid: 0,
};

/// Bounded bidding history for one hand (at most four entries).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BiddingHistory {
    records: [BidRecord; MAX_BIDS],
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
            records: [EMPTY_BID_RECORD; MAX_BIDS],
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

    /// Returns all records in bidding order.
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
        if len < MAX_BIDS {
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
    /// The led suit of the trick.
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

/// Bounded history of completed tricks in the current hand (at most thirteen).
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

/// Outcome of one nil bid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NilResult {
    /// The nil bidder took zero tricks and scores `+100`.
    Success,
    /// The nil bidder took at least one trick and scores `-100`.
    Failed,
}

/// Scoring detail for one team in one completed hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TeamHandScore {
    /// The team this record describes.
    pub team: Team,
    /// Regular contract bid: the sum of this team's non-nil bids.
    pub bid: u8,
    /// Tricks won by non-nil bidders on this team, used for the contract and
    /// overtricks.
    pub tricks: u8,
    /// Total tricks won by both seats on this team, including nil bidders.
    pub total_tricks: u8,
    /// `true` when `tricks >= bid`.
    pub made: bool,
    /// Regular contract points (`+10 * bid` if made, `-10 * bid` if set).
    pub contract_points: i32,
    /// Overtricks added to bags (`0` when set).
    pub overtricks: u8,
    /// Sum of nil bonuses and penalties for this team's nil bidders.
    pub nil_points: i32,
    /// Points deducted for reaching ten-bag thresholds (zero or negative).
    pub bag_penalty: i32,
    /// Net score change for this team this hand.
    pub score_delta: i32,
    /// Bags before this hand was scored.
    pub bags_before: u16,
    /// Bags remaining after overtricks and bag penalties.
    pub bags_after: u16,
}

/// The scored outcome of a completed hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HandResult {
    /// Final bids by seat (`0` for a nil bid).
    pub bids: [u8; 4],
    /// Tricks won by each seat.
    pub tricks: [u8; 4],
    /// The team that held the contract.
    pub contract_team: Team,
    /// The contract bid (sum of the contract team's bids).
    pub contract_bid: u8,
    /// Nil outcome by seat (`None` for a non-nil bid).
    pub nil_results: [Option<NilResult>; 4],
    /// Scoring details indexed by team index (`[team 0, team 1]`).
    pub teams: [TeamHandScore; 2],
    /// Match scores after the hand, indexed by team.
    pub scores: [i32; 2],
    /// Match result after scoring this hand.
    pub match_result: MatchResult,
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
    /// Set when the action completed the hand and scored it.
    pub hand_result: Option<HandResult>,
    /// `true` when the match is over after this action (win or tie).
    pub match_over: bool,
}

/// Match configuration.
///
/// Scores may be negative during a match, so `winning_score` is signed.
/// Values below one are normalized to one when a [`Game`](crate::Game) is
/// constructed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Score needed to win the match (default [`DEFAULT_WINNING_SCORE`]).
    pub winning_score: i32,
    /// Whether bids of zero (nil) are allowed (default `true`).
    pub nil_bids_enabled: bool,
    /// Seed used for the first hand dealt by [`Game::new`](crate::Game::new).
    pub seed: u64,
    /// Initial dealer seat (default [`Seat::Zero`]).
    pub dealer: Seat,
}

impl Config {
    /// Creates a configuration with the given initial seed and defaults:
    /// winning score `500`, nil bids enabled, and dealer seat `0`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            winning_score: DEFAULT_WINNING_SCORE,
            nil_bids_enabled: true,
            seed,
            dealer: Seat::Zero,
        }
    }

    /// Sets the winning score.
    #[must_use]
    pub const fn with_winning_score(mut self, winning_score: i32) -> Self {
        self.winning_score = winning_score;
        self
    }

    /// Sets whether nil bids are allowed.
    #[must_use]
    pub const fn with_nil_bids_enabled(mut self, nil_bids_enabled: bool) -> Self {
        self.nil_bids_enabled = nil_bids_enabled;
        self
    }

    /// Sets the initial dealer.
    #[must_use]
    pub const fn with_dealer(mut self, dealer: Seat) -> Self {
        self.dealer = dealer;
        self
    }
}

impl Default for Config {
    fn default() -> Self {
        Self::new(0)
    }
}
