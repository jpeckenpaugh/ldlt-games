//! Fixed-capacity state containers: hands, move lists, pegging history,
//! scoring results, events, and configuration.

use core::fmt;

use ldlt_cards::{Card, Rank, Suit};

use crate::rules::{
    Action, Phase, Seat, ShowStage, DEFAULT_WINNING_SCORE, MAX_HAND_SIZE, MAX_LEGAL_MOVES,
    MAX_PEG_PLAYS,
};
use crate::scoring::HandScore;

/// Placeholder used in unused fixed-capacity slots. It is a valid card and is
/// never exposed as a live value.
pub(crate) const PLACEHOLDER_CARD: Card = Card::new(Rank::Two, Suit::Clubs);

/// A fixed-capacity hand of up to [`MAX_HAND_SIZE`] cards.
///
/// Live cards are kept sorted in canonical card order (clubs, diamonds,
/// hearts, spades; then two through ace). Slots beyond `len` are never
/// observed.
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

    /// Returns an iterator over the live cards in sorted order.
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
            actions: [Action::Go; MAX_LEGAL_MOVES],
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

    /// Returns an iterator over the legal actions in canonical order.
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

/// Alias for [`MoveList`], matching the legal-action naming used by sibling
/// crates.
pub type LegalActions = MoveList;

/// One card played during pegging, with the score it produced.
///
/// A late "last card" point awarded when a count ends after a `Go` is added
/// retroactively to the last play in that count, so `points` is always the
/// final total credited to this play.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PegPlay {
    /// The seat that played the card.
    pub player: Seat,
    /// The card played.
    pub card: Card,
    /// The running count immediately after the play.
    pub count: u8,
    /// `true` when the play reached exactly 15 and scored 2.
    pub fifteen: bool,
    /// `true` when the play reached exactly 31 and scored 2.
    pub thirty_one: bool,
    /// Points scored for pairs, pair royal, or four of a kind (0, 2, 6, or 12).
    pub pairs: u8,
    /// Points scored for a run of three or more (0, 3, 4, or 5).
    pub runs: u8,
    /// `1` when this play earned the last-card point, otherwise `0`.
    pub last_card: u8,
    /// Total points credited to this play.
    pub points: u8,
}

const EMPTY_PEG_PLAY: PegPlay = PegPlay {
    player: Seat::Zero,
    card: PLACEHOLDER_CARD,
    count: 0,
    fifteen: false,
    thirty_one: false,
    pairs: 0,
    runs: 0,
    last_card: 0,
    points: 0,
};

/// Bounded public history of every card played during pegging (at most
/// [`MAX_PEG_PLAYS`] plays).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeggingHistory {
    plays: [PegPlay; MAX_PEG_PLAYS],
    len: u8,
}

impl fmt::Debug for PeggingHistory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PeggingHistory")
            .field("plays", &self.as_slice())
            .finish()
    }
}

impl PeggingHistory {
    /// Returns an empty pegging history.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            plays: [EMPTY_PEG_PLAY; MAX_PEG_PLAYS],
            len: 0,
        }
    }

    /// Returns the number of plays recorded.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when no card has been played.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns all plays in chronological order.
    #[must_use]
    pub fn as_slice(&self) -> &[PegPlay] {
        &self.plays[..self.len as usize]
    }

    /// Returns an iterator over all plays in chronological order.
    pub fn iter(&self) -> core::slice::Iter<'_, PegPlay> {
        self.as_slice().iter()
    }

    /// Returns the play at `index`, if present.
    #[must_use]
    pub fn get(&self, index: usize) -> Option<&PegPlay> {
        self.as_slice().get(index)
    }

    pub(crate) fn push(&mut self, play: PegPlay) {
        let len = self.len as usize;
        if len < MAX_PEG_PLAYS {
            self.plays[len] = play;
            self.len += 1;
        }
    }

    pub(crate) fn last_mut(&mut self) -> Option<&mut PegPlay> {
        if self.len == 0 {
            None
        } else {
            Some(&mut self.plays[self.len as usize - 1])
        }
    }
}

impl Default for PeggingHistory {
    fn default() -> Self {
        Self::new()
    }
}

/// The complete scored result of a completed hand.
///
/// Scores are recorded per component. Components from show stages that were
/// never counted because the match ended early are zero; `stages_counted`
/// reports how many show stages (0 through 3) were resolved.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HandResult {
    /// The dealer for this hand.
    pub dealer: Seat,
    /// The starter card that was turned after discards.
    pub starter: Card,
    /// Points scored for his heels: 2 when the starter was a jack, else 0.
    pub heels: u8,
    /// Total pegging points per seat, indexed by [`Seat::index`].
    pub pegging_points: [u8; 2],
    /// Pegging points from fifteens per seat.
    pub pegging_fifteens: [u8; 2],
    /// Pegging points from thirty-ones per seat.
    pub pegging_thirty_ones: [u8; 2],
    /// Pegging points from pairs per seat.
    pub pegging_pairs: [u8; 2],
    /// Pegging points from runs per seat.
    pub pegging_runs: [u8; 2],
    /// Pegging points from last card per seat.
    pub pegging_last_card: [u8; 2],
    /// Scored hands indexed by seat, containing only stages that were counted.
    pub hand_scores: [HandScore; 2],
    /// The scored crib, or a zero score when the crib was not counted.
    pub crib_score: HandScore,
    /// The seat that owned the crib (the dealer).
    pub crib_owner: Seat,
    /// Total points gained by each seat during this hand, indexed by seat.
    pub points_this_hand: [u16; 2],
    /// Match scores at the end of the hand, indexed by seat.
    pub final_scores: [u16; 2],
    /// The match winner, if this hand ended the match.
    pub winner: Option<Seat>,
    /// `true` when this hand ended the match.
    pub game_over: bool,
    /// Number of show stages that were counted: 0, 1 (non-dealer hand),
    /// 2 (non-dealer and dealer hands), or 3 (also the crib).
    pub stages_counted: u8,
}

/// A successfully applied action and the public consequences of the
/// transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Event {
    /// The seat whose action was applied.
    pub actor: Seat,
    /// The action that was applied.
    pub action: Action,
    /// The phase before the action.
    pub phase_before: Phase,
    /// The phase after the action.
    pub phase_after: Phase,
    /// Points awarded to each seat by this action, indexed by seat.
    pub points: [u8; 2],
    /// Set to the starter when this action turned it up (the discard that
    /// completed the discard phase), otherwise `None`.
    pub revealed_starter: Option<Card>,
    /// The show stage counted by this action, when it was
    /// [`Action::CountNext`].
    pub counted_stage: Option<ShowStage>,
    /// Set when this action completed the hand.
    pub hand_result: Option<HandResult>,
    /// `true` when the match is over after this action.
    pub match_over: bool,
}

/// Match configuration.
///
/// `seed` is used for the first hand dealt by [`Game::new`](crate::Game::new).
/// `first_dealer` is the dealer for that first hand; later hands alternate.
/// `winning_score` is normalized to at least 1 when a game is constructed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Config {
    /// Seed used for the first deal.
    pub seed: u64,
    /// Score needed to win the match (default 121; normalized to at least 1).
    pub winning_score: u16,
    /// Dealer for the first hand (default [`Seat::Zero`]).
    pub first_dealer: Seat,
}

impl Config {
    /// Creates a configuration with the given initial seed and defaults:
    /// winning score 121 and first dealer [`Seat::Zero`].
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            seed,
            winning_score: DEFAULT_WINNING_SCORE,
            first_dealer: Seat::Zero,
        }
    }

    /// Returns a copy of this configuration with `winning_score` replaced.
    #[must_use]
    pub const fn with_winning_score(mut self, winning_score: u16) -> Self {
        self.winning_score = winning_score;
        self
    }

    /// Returns a copy of this configuration with `first_dealer` replaced.
    #[must_use]
    pub const fn with_first_dealer(mut self, first_dealer: Seat) -> Self {
        self.first_dealer = first_dealer;
        self
    }
}

impl Default for Config {
    fn default() -> Self {
        Self::new(0)
    }
}

/// Alias for [`Config`].
pub type Rules = Config;
