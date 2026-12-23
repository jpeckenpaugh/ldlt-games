//! Fixed-capacity state containers: hands, move lists, histories, results,
//! events, and configuration.

use core::fmt;

use ldlt_cards::{Card, Suit};

use crate::rules::{
    Action, PassDirection, Phase, Seat, DEFAULT_WINNING_SCORE, MAX_HAND_SIZE, MAX_LEGAL_MOVES,
    MAX_TRICKS,
};

/// Placeholder used in unused fixed-capacity slots. It is a valid card and is
/// never exposed as a live value.
pub(crate) const PLACEHOLDER_CARD: Card = Card::new(ldlt_cards::Rank::Two, Suit::Clubs);

/// A fixed-capacity hand of up to [`MAX_HAND_SIZE`] cards.
///
/// Live cards are kept sorted in ascending canonical card order (clubs,
/// diamonds, hearts, spades; two through ace). Slots beyond `len` are never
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

    /// Returns the live cards in sorted canonical order.
    #[must_use]
    pub fn as_slice(&self) -> &[Card] {
        &self.cards[..self.len as usize]
    }

    /// Returns the live cards in sorted canonical order.
    ///
    /// This is an alias for [`as_slice`](Self::as_slice).
    #[must_use]
    pub fn cards(&self) -> &[Card] {
        self.as_slice()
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

/// The three cards passed by each seat during a hand.
///
/// Each entry is sorted in ascending canonical card order. Pass selections are
/// exposed through [`Game::passed_cards`](crate::Game::passed_cards) only after
/// all four seats have submitted and the cards have been transferred.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PassedCards {
    /// Indexed by source seat: `by_seat[seat.index()]` holds the three cards
    /// that seat passed, sorted canonically.
    pub by_seat: [[Card; 3]; 4],
}

impl PassedCards {
    /// Returns the three cards passed by `seat`.
    #[must_use]
    pub const fn for_seat(&self, seat: Seat) -> [Card; 3] {
        self.by_seat[seat.index() as usize]
    }
}

/// A fixed-capacity ordered list of legal actions.
///
/// The capacity is [`MAX_LEGAL_MOVES`] (286), enough for every 3-card pass
/// combination from a 13-card hand.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MoveList {
    actions: [Action; MAX_LEGAL_MOVES],
    len: u16,
}

impl fmt::Debug for MoveList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MoveList")
            .field("actions", &self.as_slice())
            .finish()
    }
}

/// Alias for [`MoveList`], matching the action-list naming used by sibling
/// crates.
pub type LegalActions = MoveList;

impl MoveList {
    /// Returns an empty move list.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            actions: [Action::PlayCard(PLACEHOLDER_CARD); MAX_LEGAL_MOVES],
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

impl<'a> IntoIterator for &'a MoveList {
    type Item = &'a Action;
    type IntoIter = core::slice::Iter<'a, Action>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// How a player who takes all 26 points in a hand is scored.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum MoonRule {
    /// Standard shoot the moon: the shooter scores 0 and every opponent scores
    /// 26.
    #[default]
    AddToOpponents,
    /// Variant: the shooter scores 26 and every opponent scores 0.
    AddToShooter,
}

impl MoonRule {
    /// Returns a stable lowercase name for the rule.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            MoonRule::AddToOpponents => "add_to_opponents",
            MoonRule::AddToShooter => "add_to_shooter",
        }
    }
}

/// Match configuration.
///
/// `seed` is used for the first hand dealt by [`Game::new`](crate::Game::new).
/// A `winning_score` of zero is normalized to one when a game is constructed.
/// `max_hands` of zero means no hand limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Seed used for the first seeded deal.
    pub seed: u64,
    /// Initial dealer seat.
    pub dealer: Seat,
    /// Score at which the match ends after a hand (default 100; zero
    /// normalizes to one).
    pub winning_score: u16,
    /// Whether cards are passed (default `true`).
    pub passing_enabled: bool,
    /// Pass direction for hand 1 (default [`PassDirection::Left`]).
    pub first_pass_direction: PassDirection,
    /// Maximum number of hands, or `0` for unlimited (default `0`).
    pub max_hands: u32,
    /// Shoot-the-moon scoring rule (default [`MoonRule::AddToOpponents`]).
    pub moon_rule: MoonRule,
}

impl Config {
    /// Creates a configuration with standard defaults for `seed`:
    /// winning score 100, passing enabled, first pass Left, unlimited hands,
    /// standard shoot-the-moon scoring, dealer [`Seat::Zero`].
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            seed,
            dealer: Seat::Zero,
            winning_score: DEFAULT_WINNING_SCORE,
            passing_enabled: true,
            first_pass_direction: PassDirection::Left,
            max_hands: 0,
            moon_rule: MoonRule::AddToOpponents,
        }
    }

    /// Sets the initial dealer seat.
    #[must_use]
    pub const fn with_dealer(mut self, dealer: Seat) -> Self {
        self.dealer = dealer;
        self
    }

    /// Sets the winning score.
    #[must_use]
    pub const fn with_winning_score(mut self, winning_score: u16) -> Self {
        self.winning_score = winning_score;
        self
    }

    /// Enables or disables passing.
    #[must_use]
    pub const fn with_passing_enabled(mut self, passing_enabled: bool) -> Self {
        self.passing_enabled = passing_enabled;
        self
    }

    /// Sets the pass direction for hand 1.
    #[must_use]
    pub const fn with_first_pass_direction(mut self, direction: PassDirection) -> Self {
        self.first_pass_direction = direction;
        self
    }

    /// Sets the maximum number of hands (`0` means unlimited).
    #[must_use]
    pub const fn with_max_hands(mut self, max_hands: u32) -> Self {
        self.max_hands = max_hands;
        self
    }

    /// Sets the shoot-the-moon scoring rule.
    #[must_use]
    pub const fn with_moon_rule(mut self, moon_rule: MoonRule) -> Self {
        self.moon_rule = moon_rule;
        self
    }
}

impl Default for Config {
    fn default() -> Self {
        Self::new(0)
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
    /// The suit led.
    pub led_suit: Suit,
    /// Penalty points collected in the trick (hearts plus the queen of
    /// spades).
    pub points: u8,
    /// The four plays in turn order.
    pub plays: [TrickPlay; 4],
}

const EMPTY_TRICK_RECORD: TrickRecord = TrickRecord {
    leader: Seat::Zero,
    winner: Seat::Zero,
    led_suit: Suit::Clubs,
    points: 0,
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
pub struct HandResult {
    /// The one-based hand number that was scored.
    pub hand_number: u32,
    /// Raw penalty points taken by each seat during the hand (sum 26).
    pub points_taken: [u8; 4],
    /// Score points added to each seat, after any shoot-the-moon rule.
    pub score_deltas: [u16; 4],
    /// The seat that took all 26 points and shot the moon, if any.
    pub shooter: Option<Seat>,
    /// Cumulative scores after applying this hand.
    pub scores: [u16; 4],
    /// `true` when this hand ended the match.
    pub match_over: bool,
    /// Match winner when `match_over` is `true`, otherwise `None`.
    pub winner: Option<Seat>,
}

impl HandResult {
    /// Returns `true` when one seat took all 26 points and shot the moon.
    #[must_use]
    pub const fn is_shoot_the_moon(&self) -> bool {
        self.shooter.is_some()
    }
}

/// A successfully applied action and the public consequences of the
/// transition.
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
    /// Penalty points collected when the action completed a trick.
    pub trick_points: Option<u8>,
    /// Set when the action completed and scored the hand.
    pub hand_result: Option<HandResult>,
    /// `true` when the match is over after this action.
    pub match_over: bool,
    /// Match winner when `match_over` is `true`, otherwise `None`.
    pub winner: Option<Seat>,
}
