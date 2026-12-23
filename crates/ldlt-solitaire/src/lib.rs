//! Deterministic, allocation-free Klondike solitaire for `no_std` targets.
//!
//! The crate is a single-player state machine built on
//! [`ldlt_cards`] and [`ldlt_rng`]. A [`Game`] is created from a [`Config`]
//! (seed and [`DrawMode`]), deals a standard 52-card Klondike layout from a
//! deterministic [`SplitMix64`]-shuffled deck, and then
//! advances only through [`Game::apply`].
//!
//! # Rules
//!
//! * Seven tableau columns. Column `i` starts with `i + 1` cards; all but the
//!   top card are face-down and the top card is face-up.
//! * Four foundations, one per suit, building from ace upward to king in the
//!   traditional solitaire rank order `A, 2, 3, ..., K`.
//! * Tableau columns build downward in alternating colors (`K, Q, J, ..., A`).
//!   Only a king may move to an empty tableau column. Any face-up top run of
//!   cards that is internally descending and alternating may be moved as a
//!   unit; the run is identified by the source column and the number of top
//!   cards to move.
//! * Only the top card of the waste pile or of a tableau column may move to a
//!   foundation. Cards are never moved into the stock or waste by
//!   [`Action::Move`]: the stock changes only through [`Action::Draw`] and
//!   [`Action::Recycle`], and the waste receives cards only from
//!   [`Action::Draw`] while losing its top card to moves or recycling.
//! * Foundations accept only the next card of their suit: an ace on an empty
//!   foundation, then ascending ranks. Cards on foundations may be moved back
//!   to tableau columns.
//! * `Draw 1` moves one card from the stock to the waste; `Draw 3` moves up to
//!   three cards, stopping early if the stock holds fewer than three. The
//!   top (last drawn) waste card is the only playable waste card.
//! * Recycling is unlimited and explicit with [`Action::Recycle`]. It is
//!   legal only when the stock is empty and the waste is non-empty. The waste
//!   is reversed into the stock, so the next pass draws cards in the same
//!   order as the previous pass.
//! * Exposing a face-down tableau card flips it face-up automatically.
//! * The game is won when all four foundations hold thirteen cards (all 52
//!   cards are on the foundations). No action is accepted after the win.
//!
//! # Deal and determinism
//!
//! [`Game::new`] starts from [`Deck::standard`]
//! (ascending canonical card index order), shuffles it with
//! [`ldlt_cards::Deck::shuffle`] using `SplitMix64::new(seed)`, and deals from
//! the top (end) of the deck:
//!
//! 1. For each column `0..7` in order, draw `column + 1` cards. The first
//!    card of a column becomes its bottom card and the last becomes its top
//!    card; only the last card is face-up.
//! 2. The remaining 24 cards become the stock, preserving the deck's
//!    bottom-to-top order. The stock's top card is the last remaining card of
//!    the deck.
//!
//! [`Game::from_permutation`] and [`Game::from_deck`] supply an explicit
//! bottom-to-top deck order for replay and tests. No ambient randomness,
//! clocks, or allocation are used.
//!
//! # State hash
//!
//! [`Game::state_hash`] is FNV-1a 64 (offset basis `0xcbf29ce484222325`,
//! prime `0x100000001b3`) over the following bytes, in order:
//!
//! 1. The seed as eight little-endian bytes.
//! 2. The draw mode count as one byte (`1` or `3`).
//! 3. For each tableau column `0..7`: the column length byte, followed for
//!    each card bottom-to-top by its canonical card index byte and a face-up
//!    byte (`1` face-up, `0` face-down).
//! 4. The stock length byte, followed by each stock card index bottom-to-top.
//! 5. The waste length byte, followed by each waste card index bottom-to-top.
//! 6. For each foundation in suit order `Clubs, Diamonds, Hearts, Spades`:
//!    the foundation length byte, followed by each card index bottom-to-top.
//!
//! The hash covers every card, including hidden face-down tableau cards.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

use core::fmt;

use ldlt_cards::Deck;
pub use ldlt_cards::{Card, CardSet, Color, Rank, Suit};
use ldlt_rng::SplitMix64;

/// The number of tableau columns in Klondike.
pub const TABLEAU_COLUMNS: usize = 7;

/// The number of foundation piles (one per suit).
pub const FOUNDATIONS: usize = 4;

/// The maximum number of cards any fixed pile can hold.
pub const PILE_CAPACITY: usize = 52;

/// The maximum number of cards a foundation can hold.
pub const FOUNDATION_CAPACITY: usize = 13;

/// The number of cards that must reach the foundations to win.
pub const WIN_CARD_COUNT: usize = 52;

/// The upper bound on legal actions for any reachable position.
///
/// The bound is 591: at most one draw, one recycle, 546 tableau-to-tableau
/// run moves (`7 * 6 * 13`), seven tableau-to-foundation moves, eight
/// waste-to-tableau/foundation moves, and 28 foundation-to-tableau moves.
/// The list capacity rounds this up to 640.
pub const MAX_LEGAL_ACTIONS: usize = 640;

const PLACEHOLDER_CARD: Card = Card::new(Rank::Two, Suit::Clubs);

const EMPTY_SLOT: TableauCard = TableauCard {
    card: PLACEHOLDER_CARD,
    face_up: false,
};

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Traditional solitaire rank value: ace is `0`, two is `1`, ..., king is `12`.
#[inline]
const fn build_rank(rank: Rank) -> u8 {
    match rank {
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

#[inline]
const fn fnv_byte(mut hash: u64, byte: u8) -> u64 {
    hash ^= byte as u64;
    hash.wrapping_mul(FNV_PRIME)
}

/// How many cards are drawn from the stock to the waste in one draw action.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DrawMode {
    /// Draw one card at a time.
    One,
    /// Draw up to three cards at a time.
    Three,
}

impl DrawMode {
    /// Returns the number of cards drawn per draw action (`1` or `3`).
    #[must_use]
    pub const fn count(self) -> u8 {
        match self {
            DrawMode::One => 1,
            DrawMode::Three => 3,
        }
    }

    /// Converts a draw count into a [`DrawMode`].
    ///
    /// Returns `None` unless `count` is `1` or `3`.
    #[must_use]
    pub const fn from_count(count: u8) -> Option<Self> {
        match count {
            1 => Some(DrawMode::One),
            3 => Some(DrawMode::Three),
            _ => None,
        }
    }
}

/// A validated game configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Config {
    /// The deterministic deal seed.
    pub seed: u64,
    /// The stock-to-waste draw mode.
    pub draw_mode: DrawMode,
}

impl Config {
    /// Creates a configuration for `seed` and `draw_mode`.
    #[must_use]
    pub const fn new(seed: u64, draw_mode: DrawMode) -> Self {
        Self { seed, draw_mode }
    }

    /// Creates a configuration from a raw draw count.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigError::InvalidDrawCount`] unless `draw_count` is `1`
    /// or `3`.
    pub const fn from_draw_count(seed: u64, draw_count: u8) -> Result<Self, ConfigError> {
        match DrawMode::from_count(draw_count) {
            Some(draw_mode) => Ok(Self { seed, draw_mode }),
            None => Err(ConfigError::InvalidDrawCount(draw_count)),
        }
    }
}

/// Errors from building a [`Config`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    /// The draw count was not `1` or `3`.
    InvalidDrawCount(u8),
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConfigError::InvalidDrawCount(count) => {
                write!(f, "draw count must be 1 or 3, got {count}")
            }
        }
    }
}

/// Errors from building a [`Game`] from an explicit deck.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DealError {
    /// The same card appeared more than once in the supplied deck.
    DuplicateCard(Card),
    /// The supplied deck did not contain all 52 cards.
    IncompleteDeck {
        /// The number of cards in the supplied deck.
        len: usize,
    },
}

impl fmt::Display for DealError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DealError::DuplicateCard(card) => write!(f, "duplicate card {card}"),
            DealError::IncompleteDeck { len } => {
                write!(f, "deck must contain 52 cards, got {len}")
            }
        }
    }
}

/// A reference to one of the piles in a [`Game`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PileRef {
    /// The face-down stock pile.
    Stock,
    /// The face-up waste pile.
    Waste,
    /// The foundation pile for a suit.
    Foundation(Suit),
    /// A tableau column indexed `0..7` (left to right).
    Tableau(u8),
}

/// A single action accepted by [`Game::apply`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Draw up to [`DrawMode::count`] cards from the stock to the waste.
    Draw,
    /// Reverse the waste pile back into the stock when the stock is empty.
    Recycle,
    /// Move the top `count` cards from `from` to `to`.
    ///
    /// `count` must be `1` except for tableau-to-tableau run moves. For a
    /// tableau source the moved cards are the top `count` cards of the
    /// column.
    Move {
        /// The source pile.
        from: PileRef,
        /// The destination pile.
        to: PileRef,
        /// The number of top cards to move.
        count: u8,
    },
}

impl Action {
    /// Creates [`Action::Move`] from `from` to `to` with the given `count`.
    #[must_use]
    pub const fn move_cards(from: PileRef, to: PileRef, count: u8) -> Self {
        Action::Move { from, to, count }
    }
}

/// A fixed-capacity list of legal actions.
#[derive(Clone, Copy, Debug)]
pub struct ActionList {
    actions: [Action; MAX_LEGAL_ACTIONS],
    len: usize,
}

impl ActionList {
    /// Creates an empty action list.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            actions: [Action::Draw; MAX_LEGAL_ACTIONS],
            len: 0,
        }
    }

    /// Returns the number of legal actions in the list.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no legal actions are stored.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the stored legal actions as a slice.
    #[must_use]
    pub fn as_slice(&self) -> &[Action] {
        &self.actions[..self.len]
    }

    /// Returns `true` if `action` is present in the list.
    #[must_use]
    pub fn contains(&self, action: Action) -> bool {
        self.as_slice().contains(&action)
    }

    /// Iterates over the legal actions in enumeration order.
    pub fn iter(&self) -> core::slice::Iter<'_, Action> {
        self.as_slice().iter()
    }

    fn push(&mut self, action: Action) {
        debug_assert!(self.len < MAX_LEGAL_ACTIONS);
        if self.len < MAX_LEGAL_ACTIONS {
            self.actions[self.len] = action;
            self.len += 1;
        }
    }
}

impl Default for ActionList {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> IntoIterator for &'a ActionList {
    type Item = &'a Action;
    type IntoIter = core::slice::Iter<'a, Action>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl fmt::Display for ActionList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} legal action(s)", self.len)
    }
}

/// A tableau card with its visibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableauCard {
    card: Card,
    face_up: bool,
}

impl TableauCard {
    /// Returns the card identity.
    #[must_use]
    pub const fn card(self) -> Card {
        self.card
    }

    /// Returns `true` if the card is face-up.
    #[must_use]
    pub const fn is_face_up(self) -> bool {
        self.face_up
    }

    /// Returns `true` if the card is face-down.
    #[must_use]
    pub const fn is_face_down(self) -> bool {
        !self.face_up
    }
}

/// Why an action was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    /// The game is already won; no further actions are accepted.
    GameOver,
    /// [`Action::Draw`] was attempted with an empty stock.
    StockEmpty,
    /// [`Action::Recycle`] was attempted while the stock was not empty.
    StockNotEmpty,
    /// [`Action::Recycle`] was attempted with an empty waste.
    WasteEmpty,
    /// A tableau column index outside `0..7` was supplied.
    InvalidTableauColumn(u8),
    /// The source pile cannot supply a legal move (for example the stock).
    InvalidSource(PileRef),
    /// The destination pile cannot accept a move (for example the stock or
    /// waste), or is the same as the source.
    InvalidDestination(PileRef),
    /// The move count was zero, or was not `1` for a move type that only
    /// moves one card.
    InvalidCount {
        /// The rejected count.
        count: u8,
    },
    /// The source pile was empty.
    SourceEmpty(PileRef),
    /// The source pile had fewer than `count` cards.
    NotEnoughCards {
        /// The source pile.
        from: PileRef,
        /// The requested count.
        count: u8,
        /// The number of cards available at the source.
        available: u8,
    },
    /// A selected card was face-down.
    FaceDownCard {
        /// The tableau column.
        column: u8,
        /// The index within the column, counting from the bottom (`0`).
        index: u8,
    },
    /// A moved tableau run was not strictly descending with alternating
    /// colors.
    RunNotDescendingAlternating {
        /// The source tableau column.
        column: u8,
    },
    /// A card cannot be placed on an empty tableau column unless it is a
    /// king.
    EmptyTableauNeedsKing {
        /// The card that was to be placed.
        card: Card,
    },
    /// A card does not build downward in alternating colors on the
    /// destination tableau card.
    TableauBuildMismatch {
        /// The card that was to be placed.
        card: Card,
        /// The current top card of the destination column.
        onto: Card,
    },
    /// A card cannot be placed on a foundation of a different suit.
    FoundationSuitMismatch {
        /// The card that was to be placed.
        card: Card,
        /// The foundation's suit.
        suit: Suit,
    },
    /// A card is not the next card required by the foundation.
    FoundationNotNext {
        /// The card that was to be placed.
        card: Card,
        /// The current top card of the foundation, or `None` if it is empty.
        foundation_top: Option<Card>,
    },
}

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Reject::GameOver => write!(f, "game is already won"),
            Reject::StockEmpty => write!(f, "stock is empty"),
            Reject::StockNotEmpty => write!(f, "stock must be empty before recycling"),
            Reject::WasteEmpty => write!(f, "waste is empty"),
            Reject::InvalidTableauColumn(column) => {
                write!(f, "tableau column must be in 0..7, got {column}")
            }
            Reject::InvalidSource(from) => write!(f, "invalid source pile {from:?}"),
            Reject::InvalidDestination(to) => write!(f, "invalid destination pile {to:?}"),
            Reject::InvalidCount { count } => write!(f, "invalid move count {count}"),
            Reject::SourceEmpty(from) => write!(f, "source pile {from:?} is empty"),
            Reject::NotEnoughCards {
                from,
                count,
                available,
            } => write!(
                f,
                "source pile {from:?} has {available} card(s), need {count}"
            ),
            Reject::FaceDownCard { column, index } => {
                write!(
                    f,
                    "tableau card at column {column}, index {index} is face-down"
                )
            }
            Reject::RunNotDescendingAlternating { column } => write!(
                f,
                "selected run in tableau column {column} is not descending with alternating colors"
            ),
            Reject::EmptyTableauNeedsKing { card } => {
                write!(
                    f,
                    "only a king can move to an empty tableau column, got {card}"
                )
            }
            Reject::TableauBuildMismatch { card, onto } => {
                write!(f, "{card} cannot be placed on {onto}")
            }
            Reject::FoundationSuitMismatch { card, suit } => {
                write!(f, "{card} does not match foundation suit {suit:?}")
            }
            Reject::FoundationNotNext {
                card,
                foundation_top,
            } => match foundation_top {
                Some(top) => write!(f, "{card} cannot be placed on foundation top {top}"),
                None => write!(f, "{card} cannot start an empty foundation"),
            },
        }
    }
}

/// What a successful [`Game::apply`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// Stock cards were drawn to the waste.
    Drew {
        /// The number of cards drawn (at most [`DrawMode::count`]).
        count: u8,
    },
    /// The waste was reversed back into the stock.
    Recycled {
        /// The number of cards recycled.
        count: u8,
    },
    /// Cards were moved between piles.
    Moved {
        /// The source pile.
        from: PileRef,
        /// The destination pile.
        to: PileRef,
        /// The number of cards moved.
        count: u8,
        /// A face-down tableau card that was flipped face-up by the move.
        exposed: Option<Card>,
    },
}

/// The status of a [`Game`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GameStatus {
    /// The game is still in progress.
    InProgress,
    /// All four foundations hold all thirteen cards.
    Won,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TableauColumn {
    cards: [TableauCard; PILE_CAPACITY],
    len: u8,
}

impl TableauColumn {
    const fn new() -> Self {
        Self {
            cards: [EMPTY_SLOT; PILE_CAPACITY],
            len: 0,
        }
    }

    fn push(&mut self, card: TableauCard) {
        let len = self.len as usize;
        debug_assert!(len < PILE_CAPACITY);
        self.cards[len] = card;
        self.len += 1;
    }

    fn as_slice(&self) -> &[TableauCard] {
        &self.cards[..self.len as usize]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Foundation {
    cards: [Card; FOUNDATION_CAPACITY],
    len: u8,
}

impl Foundation {
    const fn new() -> Self {
        Self {
            cards: [PLACEHOLDER_CARD; FOUNDATION_CAPACITY],
            len: 0,
        }
    }

    fn top(&self) -> Option<Card> {
        if self.len == 0 {
            None
        } else {
            Some(self.cards[self.len as usize - 1])
        }
    }

    fn len(&self) -> usize {
        self.len as usize
    }
}

/// A deterministic Klondike solitaire game.
///
/// See the crate-level documentation for rules, deal order, and hashing.
#[derive(Clone, PartialEq, Eq)]
pub struct Game {
    config: Config,
    tableau: [TableauColumn; TABLEAU_COLUMNS],
    stock: [Card; PILE_CAPACITY],
    stock_len: u8,
    waste: [Card; PILE_CAPACITY],
    waste_len: u8,
    foundations: [Foundation; FOUNDATIONS],
}

impl fmt::Debug for Game {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Game")
            .field("config", &self.config)
            .field("stock_len", &self.stock_len)
            .field("waste_len", &self.waste_len)
            .field("status", &self.status())
            .field("state_hash", &self.state_hash())
            .finish()
    }
}

impl Game {
    /// Creates, shuffles, and deals a new game from `config`.
    ///
    /// The standard deck is shuffled with
    /// [`ldlt_cards::Deck::shuffle`] and `SplitMix64::new(config.seed)`.
    #[must_use]
    pub fn new(config: Config) -> Self {
        let mut deck = Deck::standard();
        let mut rng = SplitMix64::new(config.seed);
        deck.shuffle(&mut rng);
        let mut cards = [PLACEHOLDER_CARD; PILE_CAPACITY];
        cards.copy_from_slice(deck.cards());
        Self::deal(config, &cards)
    }

    /// Creates a game from an explicit deck.
    ///
    /// The deck must contain all 52 cards, ordered bottom-to-top in the same
    /// sense as [`ldlt_cards::Deck::cards`]. The top/end card is dealt first.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::IncompleteDeck`] if the deck does not hold 52
    /// cards.
    pub fn from_deck(config: Config, deck: Deck) -> Result<Self, DealError> {
        if deck.len() != PILE_CAPACITY {
            return Err(DealError::IncompleteDeck { len: deck.len() });
        }
        let mut cards = [PLACEHOLDER_CARD; PILE_CAPACITY];
        cards.copy_from_slice(deck.cards());
        Ok(Self::deal(config, &cards))
    }

    /// Creates a game from an explicit bottom-to-top permutation.
    ///
    /// `cards[0]` is the bottom of the deck and `cards[51]` is the top, which
    /// is dealt first.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::DuplicateCard`] if any card repeats. Because the
    /// array always has 52 entries, any duplicate-free input is a complete
    /// deck.
    pub fn from_permutation(
        config: Config,
        cards: &[Card; PILE_CAPACITY],
    ) -> Result<Self, DealError> {
        let mut seen = CardSet::empty();
        for &card in cards {
            if !seen.insert(card) {
                return Err(DealError::DuplicateCard(card));
            }
        }
        Ok(Self::deal(config, cards))
    }

    fn deal(config: Config, bottom_to_top: &[Card; PILE_CAPACITY]) -> Self {
        let mut game = Self {
            config,
            tableau: [TableauColumn::new(); TABLEAU_COLUMNS],
            stock: [PLACEHOLDER_CARD; PILE_CAPACITY],
            stock_len: 0,
            waste: [PLACEHOLDER_CARD; PILE_CAPACITY],
            waste_len: 0,
            foundations: [Foundation::new(); FOUNDATIONS],
        };

        // Deal from the top (end) of the deck: column i receives i + 1 cards.
        let mut next = PILE_CAPACITY - 1;
        for (column, tableau_column) in game.tableau.iter_mut().enumerate() {
            for row in 0..=column {
                let card = bottom_to_top[next];
                next -= 1;
                tableau_column.push(TableauCard {
                    card,
                    face_up: row == column,
                });
            }
        }

        // The remaining 24 cards stay in bottom-to-top order as the stock.
        let stock_len = next + 1;
        for (slot, &card) in bottom_to_top[..stock_len].iter().enumerate() {
            game.stock[slot] = card;
        }
        game.stock_len = stock_len as u8;
        game
    }

    /// Returns the game's configuration.
    #[must_use]
    pub const fn config(&self) -> Config {
        self.config
    }

    /// Returns the deal seed.
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.config.seed
    }

    /// Returns the draw mode.
    #[must_use]
    pub const fn draw_mode(&self) -> DrawMode {
        self.config.draw_mode
    }

    /// Returns the number of cards remaining in the stock.
    #[must_use]
    pub const fn stock_len(&self) -> usize {
        self.stock_len as usize
    }

    /// Returns the stock cards from bottom to top (top is the last element).
    #[must_use]
    pub fn stock(&self) -> &[Card] {
        &self.stock[..self.stock_len as usize]
    }

    /// Returns the number of cards in the waste.
    #[must_use]
    pub const fn waste_len(&self) -> usize {
        self.waste_len as usize
    }

    /// Returns the waste cards from bottom to top (top is the last element).
    #[must_use]
    pub fn waste(&self) -> &[Card] {
        &self.waste[..self.waste_len as usize]
    }

    /// Returns the playable top waste card, or `None` if the waste is empty.
    #[must_use]
    pub fn waste_top(&self) -> Option<Card> {
        if self.waste_len == 0 {
            None
        } else {
            Some(self.waste[self.waste_len as usize - 1])
        }
    }

    /// Returns the cards of tableau column `column` from bottom to top, or
    /// `None` if `column >= 7`.
    #[must_use]
    pub fn tableau(&self, column: u8) -> Option<&[TableauCard]> {
        self.tableau
            .get(column as usize)
            .map(TableauColumn::as_slice)
    }

    /// Returns the top card of tableau column `column`, or `None` if the
    /// column is empty or out of range.
    #[must_use]
    pub fn tableau_top(&self, column: u8) -> Option<TableauCard> {
        let column = self.tableau(column)?;
        column.last().copied()
    }

    /// Returns the foundation cards for `suit` from bottom to top (ace
    /// first).
    #[must_use]
    pub fn foundation(&self, suit: Suit) -> &[Card] {
        // Every foundation has exactly 13 live cards at most; the slice is
        // bounded by the foundation length.
        let foundation = &self.foundations[suit.index() as usize];
        &foundation.cards[..foundation.len()]
    }

    /// Returns the top card of the foundation for `suit`, if non-empty.
    #[must_use]
    pub fn foundation_top(&self, suit: Suit) -> Option<Card> {
        self.foundations[suit.index() as usize].top()
    }

    /// Returns all four foundations in canonical suit order
    /// `Clubs, Diamonds, Hearts, Spades`.
    #[must_use]
    pub fn foundations(&self) -> [&[Card]; FOUNDATIONS] {
        [
            self.foundation(Suit::Clubs),
            self.foundation(Suit::Diamonds),
            self.foundation(Suit::Hearts),
            self.foundation(Suit::Spades),
        ]
    }

    /// Returns the number of cards that have not yet reached the
    /// foundations.
    #[must_use]
    pub fn remaining(&self) -> usize {
        WIN_CARD_COUNT - self.foundation_count()
    }

    fn foundation_count(&self) -> usize {
        self.foundations.iter().map(Foundation::len).sum()
    }

    /// Returns `true` if all 52 cards are on the foundations.
    #[must_use]
    pub fn is_won(&self) -> bool {
        self.foundations
            .iter()
            .all(|foundation| foundation.len() == FOUNDATION_CAPACITY)
    }

    /// Returns the game status.
    #[must_use]
    pub fn status(&self) -> GameStatus {
        if self.is_won() {
            GameStatus::Won
        } else {
            GameStatus::InProgress
        }
    }

    /// Returns a deterministic hash of the complete game state.
    ///
    /// See the crate-level documentation for the exact byte layout.
    #[must_use]
    pub fn state_hash(&self) -> u64 {
        let mut hash = FNV_OFFSET_BASIS;
        for byte in self.config.seed.to_le_bytes() {
            hash = fnv_byte(hash, byte);
        }
        hash = fnv_byte(hash, self.config.draw_mode.count());

        for column in &self.tableau {
            hash = fnv_byte(hash, column.len);
            for slot in column.as_slice() {
                hash = fnv_byte(hash, slot.card.index());
                hash = fnv_byte(hash, u8::from(slot.face_up));
            }
        }

        hash = fnv_byte(hash, self.stock_len);
        for &card in self.stock() {
            hash = fnv_byte(hash, card.index());
        }

        hash = fnv_byte(hash, self.waste_len);
        for &card in self.waste() {
            hash = fnv_byte(hash, card.index());
        }

        for foundation in &self.foundations {
            hash = fnv_byte(hash, foundation.len);
            for &card in &foundation.cards[..foundation.len()] {
                hash = fnv_byte(hash, card.index());
            }
        }

        hash
    }

    /// Returns the legal actions for the current state in deterministic
    /// enumeration order.
    ///
    /// For a won game the list is empty. Otherwise the order is: [`Action::Draw`]
    /// or [`Action::Recycle`], tableau-to-foundation moves, tableau-to-tableau
    /// run moves (column, count, destination), waste moves, then
    /// foundation-to-tableau moves.
    #[must_use]
    pub fn legal_actions(&self) -> ActionList {
        let mut list = ActionList::new();
        if self.is_won() {
            return list;
        }

        let mut consider = |action: Action| {
            if self.check_action(action).is_ok() {
                list.push(action);
            }
        };

        if self.stock_len > 0 {
            consider(Action::Draw);
        } else if self.waste_len > 0 {
            consider(Action::Recycle);
        }

        for column in 0..TABLEAU_COLUMNS as u8 {
            let Some(cards) = self.tableau(column) else {
                continue;
            };
            if cards.is_empty() {
                continue;
            }

            for suit in Suit::ALL {
                consider(Action::Move {
                    from: PileRef::Tableau(column),
                    to: PileRef::Foundation(suit),
                    count: 1,
                });
            }

            for count in 1..=cards.len() as u8 {
                for destination in 0..TABLEAU_COLUMNS as u8 {
                    if destination != column {
                        consider(Action::Move {
                            from: PileRef::Tableau(column),
                            to: PileRef::Tableau(destination),
                            count,
                        });
                    }
                }
            }
        }

        if self.waste_len > 0 {
            for destination in 0..TABLEAU_COLUMNS as u8 {
                consider(Action::Move {
                    from: PileRef::Waste,
                    to: PileRef::Tableau(destination),
                    count: 1,
                });
            }
            for suit in Suit::ALL {
                consider(Action::Move {
                    from: PileRef::Waste,
                    to: PileRef::Foundation(suit),
                    count: 1,
                });
            }
        }

        for suit in Suit::ALL {
            if self.foundation_top(suit).is_none() {
                continue;
            }
            for destination in 0..TABLEAU_COLUMNS as u8 {
                consider(Action::Move {
                    from: PileRef::Foundation(suit),
                    to: PileRef::Tableau(destination),
                    count: 1,
                });
            }
        }

        list
    }

    fn check_action(&self, action: Action) -> Result<(), Reject> {
        if self.is_won() {
            return Err(Reject::GameOver);
        }
        match action {
            Action::Draw => {
                if self.stock_len == 0 {
                    Err(Reject::StockEmpty)
                } else {
                    Ok(())
                }
            }
            Action::Recycle => {
                if self.stock_len != 0 {
                    Err(Reject::StockNotEmpty)
                } else if self.waste_len == 0 {
                    Err(Reject::WasteEmpty)
                } else {
                    Ok(())
                }
            }
            Action::Move { from, to, count } => self.check_move(from, to, count),
        }
    }

    fn check_move(&self, from: PileRef, to: PileRef, count: u8) -> Result<(), Reject> {
        if count == 0 {
            return Err(Reject::InvalidCount { count });
        }

        match from {
            PileRef::Stock => return Err(Reject::InvalidSource(from)),
            PileRef::Waste | PileRef::Foundation(_) | PileRef::Tableau(_) => {}
        }
        match to {
            PileRef::Stock | PileRef::Waste => return Err(Reject::InvalidDestination(to)),
            PileRef::Foundation(_) | PileRef::Tableau(_) => {}
        }
        if from == to {
            return Err(Reject::InvalidDestination(to));
        }
        if let PileRef::Tableau(column) = from {
            if column as usize >= TABLEAU_COLUMNS {
                return Err(Reject::InvalidTableauColumn(column));
            }
        }
        if let PileRef::Tableau(column) = to {
            if column as usize >= TABLEAU_COLUMNS {
                return Err(Reject::InvalidTableauColumn(column));
            }
        }

        let multi_card_allowed =
            matches!(from, PileRef::Tableau(_)) && matches!(to, PileRef::Tableau(_));
        if count != 1 && !multi_card_allowed {
            return Err(Reject::InvalidCount { count });
        }

        match from {
            PileRef::Stock => Err(Reject::InvalidSource(from)),
            PileRef::Waste => {
                let len = self.waste_len as usize;
                if len == 0 {
                    return Err(Reject::SourceEmpty(from));
                }
                let card = self.waste[len - 1];
                match to {
                    PileRef::Tableau(destination) => self.check_tableau_place(destination, card),
                    PileRef::Foundation(suit) => self.check_foundation_place(card, suit),
                    PileRef::Stock | PileRef::Waste => Err(Reject::InvalidDestination(to)),
                }
            }
            PileRef::Foundation(suit) => {
                let foundation = &self.foundations[suit.index() as usize];
                if foundation.len == 0 {
                    return Err(Reject::SourceEmpty(from));
                }
                let card = foundation.cards[foundation.len as usize - 1];
                match to {
                    PileRef::Tableau(destination) => self.check_tableau_place(destination, card),
                    PileRef::Stock | PileRef::Waste | PileRef::Foundation(_) => {
                        Err(Reject::InvalidDestination(to))
                    }
                }
            }
            PileRef::Tableau(column) => {
                let source = &self.tableau[column as usize];
                let len = source.len as usize;
                if len == 0 {
                    return Err(Reject::SourceEmpty(from));
                }
                let count_usize = count as usize;
                if count_usize > len {
                    return Err(Reject::NotEnoughCards {
                        from,
                        count,
                        available: len as u8,
                    });
                }
                let start = len - count_usize;
                for (offset, slot) in source.cards[start..len].iter().enumerate() {
                    if !slot.face_up {
                        return Err(Reject::FaceDownCard {
                            column,
                            index: (start + offset) as u8,
                        });
                    }
                }
                for pair in source.cards[start..len].windows(2) {
                    let below = pair[0].card;
                    let above = pair[1].card;
                    if below.color() == above.color()
                        || build_rank(below.rank()) != build_rank(above.rank()) + 1
                    {
                        return Err(Reject::RunNotDescendingAlternating { column });
                    }
                }
                let lead = source.cards[start].card;
                match to {
                    PileRef::Tableau(destination) => self.check_tableau_place(destination, lead),
                    PileRef::Foundation(suit) => {
                        if count != 1 {
                            return Err(Reject::InvalidCount { count });
                        }
                        self.check_foundation_place(lead, suit)
                    }
                    PileRef::Stock | PileRef::Waste => Err(Reject::InvalidDestination(to)),
                }
            }
        }
    }

    fn check_tableau_place(&self, destination: u8, card: Card) -> Result<(), Reject> {
        let column = self
            .tableau
            .get(destination as usize)
            .ok_or(Reject::InvalidTableauColumn(destination))?;
        let len = column.len as usize;
        if len == 0 {
            if build_rank(card.rank()) != 12 {
                return Err(Reject::EmptyTableauNeedsKing { card });
            }
            return Ok(());
        }
        let top = column.cards[len - 1];
        if !top.face_up {
            return Err(Reject::FaceDownCard {
                column: destination,
                index: (len - 1) as u8,
            });
        }
        if top.card.color() == card.color()
            || build_rank(top.card.rank()) != build_rank(card.rank()) + 1
        {
            return Err(Reject::TableauBuildMismatch {
                card,
                onto: top.card,
            });
        }
        Ok(())
    }

    fn check_foundation_place(&self, card: Card, suit: Suit) -> Result<(), Reject> {
        if card.suit() != suit {
            return Err(Reject::FoundationSuitMismatch { card, suit });
        }
        let foundation = &self.foundations[suit.index() as usize];
        let Some(top) = foundation.top() else {
            if build_rank(card.rank()) != 0 {
                return Err(Reject::FoundationNotNext {
                    card,
                    foundation_top: None,
                });
            }
            return Ok(());
        };
        if build_rank(card.rank()) != build_rank(top.rank()) + 1 {
            return Err(Reject::FoundationNotNext {
                card,
                foundation_top: Some(top),
            });
        }
        Ok(())
    }

    /// Validates and applies one action.
    ///
    /// The state is unchanged on error.
    ///
    /// # Errors
    ///
    /// Returns a [`Reject`] explaining why the action is not legal. See
    /// [`Reject`] for the possible reasons.
    pub fn apply(&mut self, action: Action) -> Result<Event, Reject> {
        self.check_action(action)?;
        match action {
            Action::Draw => {
                let wanted = self.config.draw_mode.count();
                let mut drawn = 0u8;
                for _ in 0..wanted {
                    if self.stock_len == 0 {
                        break;
                    }
                    let stock_index = self.stock_len as usize - 1;
                    let card = self.stock[stock_index];
                    self.stock_len -= 1;
                    let waste_index = self.waste_len as usize;
                    self.waste[waste_index] = card;
                    self.waste_len += 1;
                    drawn += 1;
                }
                Ok(Event::Drew { count: drawn })
            }
            Action::Recycle => {
                let len = self.waste_len as usize;
                for index in 0..len {
                    self.stock[index] = self.waste[len - 1 - index];
                }
                self.stock_len = len as u8;
                self.waste_len = 0;
                Ok(Event::Recycled { count: len as u8 })
            }
            Action::Move { from, to, count } => {
                let count_usize = count as usize;
                let mut moved = [PLACEHOLDER_CARD; PILE_CAPACITY];
                let mut exposed = None;

                match from {
                    PileRef::Waste => {
                        let index = self.waste_len as usize - 1;
                        moved[0] = self.waste[index];
                        self.waste_len -= 1;
                    }
                    PileRef::Foundation(suit) => {
                        let foundation = &mut self.foundations[suit.index() as usize];
                        let index = foundation.len as usize - 1;
                        moved[0] = foundation.cards[index];
                        foundation.len -= 1;
                    }
                    PileRef::Tableau(column) => {
                        let source = &mut self.tableau[column as usize];
                        let len = source.len as usize;
                        let start = len - count_usize;
                        for index in 0..count_usize {
                            moved[index] = source.cards[start + index].card;
                        }
                        source.len = start as u8;
                        if source.len > 0 {
                            let top_index = source.len as usize - 1;
                            if !source.cards[top_index].face_up {
                                source.cards[top_index].face_up = true;
                                exposed = Some(source.cards[top_index].card);
                            }
                        }
                    }
                    PileRef::Stock => return Err(Reject::InvalidSource(from)),
                }

                match to {
                    PileRef::Tableau(column) => {
                        let destination = &mut self.tableau[column as usize];
                        for &card in &moved[..count_usize] {
                            destination.push(TableauCard {
                                card,
                                face_up: true,
                            });
                        }
                    }
                    PileRef::Foundation(suit) => {
                        let foundation = &mut self.foundations[suit.index() as usize];
                        let index = foundation.len as usize;
                        foundation.cards[index] = moved[0];
                        foundation.len += 1;
                    }
                    PileRef::Stock | PileRef::Waste => {
                        return Err(Reject::InvalidDestination(to));
                    }
                }

                Ok(Event::Moved {
                    from,
                    to,
                    count,
                    exposed,
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn forced_game(config: Config) -> Game {
        let mut game = Game::new(config);
        game.tableau = [TableauColumn::new(); TABLEAU_COLUMNS];
        game.stock_len = 0;
        game.waste_len = 0;
        game.foundations = [Foundation::new(); FOUNDATIONS];
        game
    }

    fn slot(card: Card, face_up: bool) -> TableauCard {
        TableauCard { card, face_up }
    }

    fn card(rank: Rank, suit: Suit) -> Card {
        Card::new(rank, suit)
    }

    #[test]
    fn internal_near_win_final_move_wins_and_locks_game() {
        let config = Config::new(0, DrawMode::One);
        let mut game = forced_game(config);

        // Fill three foundations completely and the fourth through queen.
        for suit in Suit::ALL {
            let foundation = &mut game.foundations[suit.index() as usize];
            let ranks = [
                Rank::Ace,
                Rank::Two,
                Rank::Three,
                Rank::Four,
                Rank::Five,
                Rank::Six,
                Rank::Seven,
                Rank::Eight,
                Rank::Nine,
                Rank::Ten,
                Rank::Jack,
                Rank::Queen,
                Rank::King,
            ];
            let take = if suit == Suit::Spades { 12 } else { 13 };
            for (index, rank) in ranks.into_iter().take(take).enumerate() {
                foundation.cards[index] = card(rank, suit);
            }
            foundation.len = take as u8;
        }

        // The king of spades sits on the waste.
        game.waste[0] = card(Rank::King, Suit::Spades);
        game.waste_len = 1;

        assert_eq!(game.remaining(), 1);
        assert_eq!(game.status(), GameStatus::InProgress);
        assert!(!game.is_won());

        let action = Action::Move {
            from: PileRef::Waste,
            to: PileRef::Foundation(Suit::Spades),
            count: 1,
        };
        assert!(game.legal_actions().contains(action));
        assert_eq!(
            game.apply(action),
            Ok(Event::Moved {
                from: PileRef::Waste,
                to: PileRef::Foundation(Suit::Spades),
                count: 1,
                exposed: None,
            })
        );
        assert!(game.is_won());
        assert_eq!(game.status(), GameStatus::Won);
        assert_eq!(game.remaining(), 0);
        assert!(game.legal_actions().is_empty());

        // Every action is rejected as GameOver once won.
        assert_eq!(game.apply(Action::Draw), Err(Reject::GameOver));
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Foundation(Suit::Spades),
                to: PileRef::Tableau(0),
                count: 1,
            }),
            Err(Reject::GameOver)
        );
        assert_eq!(game.apply(Action::Recycle), Err(Reject::GameOver));
    }

    #[test]
    fn internal_tableau_validation_color_rank_and_king_rules() {
        let config = Config::new(7, DrawMode::One);
        let mut game = forced_game(config);

        // Column 0: [red 7] face-up. Column 1: [black 6] face-up.
        // Column 2: [red 6] face-up (right rank, same color as red 7).
        // Column 3: [black 8] face-up (right color, wrong rank for red 7).
        // Column 4: empty.
        // Column 5: [black 5, red 4] face-up run.
        // Column 6: [face-down ace, face-up king].
        game.tableau[0].push(slot(card(Rank::Seven, Suit::Hearts), true));
        game.tableau[1].push(slot(card(Rank::Six, Suit::Clubs), true));
        game.tableau[2].push(slot(card(Rank::Six, Suit::Diamonds), true));
        game.tableau[3].push(slot(card(Rank::Eight, Suit::Spades), true));
        game.tableau[5].push(slot(card(Rank::Five, Suit::Clubs), true));
        game.tableau[5].push(slot(card(Rank::Four, Suit::Hearts), true));
        game.tableau[6].push(slot(card(Rank::Ace, Suit::Spades), false));
        game.tableau[6].push(slot(card(Rank::King, Suit::Spades), true));

        // Red 6 on red 7 is rejected for color.
        let same_color = Action::Move {
            from: PileRef::Tableau(2),
            to: PileRef::Tableau(0),
            count: 1,
        };
        assert_eq!(
            game.apply(same_color),
            Err(Reject::TableauBuildMismatch {
                card: card(Rank::Six, Suit::Diamonds),
                onto: card(Rank::Seven, Suit::Hearts),
            })
        );

        // Black 8 on red 7 has the right color but the wrong rank.
        let wrong_rank = Action::Move {
            from: PileRef::Tableau(3),
            to: PileRef::Tableau(0),
            count: 1,
        };
        assert_eq!(
            game.apply(wrong_rank),
            Err(Reject::TableauBuildMismatch {
                card: card(Rank::Eight, Suit::Spades),
                onto: card(Rank::Seven, Suit::Hearts),
            })
        );

        // Non-king to an empty column is rejected.
        let eight_to_empty = Action::Move {
            from: PileRef::Tableau(3),
            to: PileRef::Tableau(4),
            count: 1,
        };
        assert_eq!(
            game.apply(eight_to_empty),
            Err(Reject::EmptyTableauNeedsKing {
                card: card(Rank::Eight, Suit::Spades),
            })
        );

        // Black 6 on red 7 is legal and listed.
        let legal_6_on_7 = Action::Move {
            from: PileRef::Tableau(1),
            to: PileRef::Tableau(0),
            count: 1,
        };
        assert!(game.legal_actions().contains(legal_6_on_7));
        assert!(game.apply(legal_6_on_7).is_ok());
        assert_eq!(game.tableau(0).unwrap().len(), 2);

        // A king can move to an empty column, exposing the face-down ace.
        let king_to_empty = Action::Move {
            from: PileRef::Tableau(6),
            to: PileRef::Tableau(4),
            count: 1,
        };
        let event = game.apply(king_to_empty).unwrap();
        assert_eq!(
            event,
            Event::Moved {
                from: PileRef::Tableau(6),
                to: PileRef::Tableau(4),
                count: 1,
                exposed: Some(card(Rank::Ace, Suit::Spades)),
            }
        );
        assert!(game.tableau(6).unwrap()[0].is_face_up());
        assert_eq!(game.tableau(4).unwrap().len(), 1);

        // Moving a multi-card run: [black 5, red 4] from column 5 onto red 6
        // in column 2.
        let run_to_red_6 = Action::Move {
            from: PileRef::Tableau(5),
            to: PileRef::Tableau(2),
            count: 2,
        };
        let event = game.apply(run_to_red_6).unwrap();
        assert_eq!(
            event,
            Event::Moved {
                from: PileRef::Tableau(5),
                to: PileRef::Tableau(2),
                count: 2,
                exposed: None,
            }
        );
        assert_eq!(game.tableau(5).unwrap().len(), 0);
        let destination = game.tableau(2).unwrap();
        assert_eq!(destination.len(), 3);
        assert_eq!(destination[0].card(), card(Rank::Six, Suit::Diamonds));
        assert_eq!(destination[1].card(), card(Rank::Five, Suit::Clubs));
        assert_eq!(destination[2].card(), card(Rank::Four, Suit::Hearts));
    }

    #[test]
    fn internal_run_validation_rejects_face_down_and_bad_sequences() {
        let config = Config::new(9, DrawMode::One);
        let mut game = forced_game(config);

        // Column 0: [red 8, black 7, black 6] - second pair is same color.
        game.tableau[0].push(slot(card(Rank::Eight, Suit::Hearts), true));
        game.tableau[0].push(slot(card(Rank::Seven, Suit::Clubs), true));
        game.tableau[0].push(slot(card(Rank::Six, Suit::Spades), true));
        // Column 1: [face-down red 9] exposed only by moving top, and
        // [face-down red 10, face-up black 9, face-up red 8]? Keep simple:
        // face-down card in the middle would never happen, but a column with
        // only a face-down top cannot exist in reachable play. Use column 2
        // with a face-down card and a top face-up card.
        game.tableau[2].push(slot(card(Rank::Ten, Suit::Hearts), false));
        game.tableau[2].push(slot(card(Rank::Nine, Suit::Spades), true));
        game.tableau[1].push(slot(card(Rank::Ten, Suit::Clubs), true));

        // Moving top 2 of column 0: [black 7, black 6] is not alternating.
        let bad_run = Action::Move {
            from: PileRef::Tableau(0),
            to: PileRef::Tableau(1),
            count: 2,
        };
        assert_eq!(
            game.apply(bad_run),
            Err(Reject::RunNotDescendingAlternating { column: 0 })
        );

        // Moving top 1 of column 0 (black 6) onto red 7? Column 1 top is
        // black 10, not valid; use a valid destination: add red 7? Already
        // column 0 has red 8 under black 7. Add column 3 with red 7.
        game.tableau[3].push(slot(card(Rank::Seven, Suit::Diamonds), true));
        let single = Action::Move {
            from: PileRef::Tableau(0),
            to: PileRef::Tableau(3),
            count: 1,
        };
        assert!(game.apply(single).is_ok());
        // Column 0 is now [red 8, black 7].
        assert_eq!(game.tableau(0).unwrap().len(), 2);

        // Ask for 3 cards when only 2 remain -> NotEnoughCards.
        let too_many = Action::Move {
            from: PileRef::Tableau(0),
            to: PileRef::Tableau(1),
            count: 3,
        };
        assert_eq!(
            game.apply(too_many),
            Err(Reject::NotEnoughCards {
                from: PileRef::Tableau(0),
                count: 3,
                available: 2,
            })
        );

        // Column 2 has one face-down card under a face-up black 9. Moving 2
        // includes the face-down card.
        let face_down_run = Action::Move {
            from: PileRef::Tableau(2),
            to: PileRef::Tableau(4),
            count: 2,
        };
        assert_eq!(
            game.apply(face_down_run),
            Err(Reject::FaceDownCard {
                column: 2,
                index: 0,
            })
        );

        // Invalid counts and piles.
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Tableau(1),
                count: 0,
            }),
            Err(Reject::InvalidCount { count: 0 })
        );
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Stock,
                to: PileRef::Waste,
                count: 1,
            }),
            Err(Reject::InvalidSource(PileRef::Stock))
        );
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Waste,
                count: 1,
            }),
            Err(Reject::InvalidDestination(PileRef::Waste))
        );
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Tableau(0),
                count: 1,
            }),
            Err(Reject::InvalidDestination(PileRef::Tableau(0)))
        );
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Tableau(0),
                to: PileRef::Tableau(7),
                count: 1,
            }),
            Err(Reject::InvalidTableauColumn(7))
        );
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Tableau(7),
                to: PileRef::Tableau(0),
                count: 1,
            }),
            Err(Reject::InvalidTableauColumn(7))
        );
    }

    #[test]
    fn internal_foundation_validation_and_foundation_to_tableau() {
        let config = Config::new(11, DrawMode::One);
        let mut game = forced_game(config);

        // Empty foundation requires an ace of that suit.
        game.waste[0] = card(Rank::Two, Suit::Hearts);
        game.waste_len = 1;
        let two_to_hearts = Action::Move {
            from: PileRef::Waste,
            to: PileRef::Foundation(Suit::Hearts),
            count: 1,
        };
        assert_eq!(
            game.apply(two_to_hearts),
            Err(Reject::FoundationNotNext {
                card: card(Rank::Two, Suit::Hearts),
                foundation_top: None,
            })
        );

        // Wrong suit.
        let two_to_clubs = Action::Move {
            from: PileRef::Waste,
            to: PileRef::Foundation(Suit::Clubs),
            count: 1,
        };
        assert_eq!(
            game.apply(two_to_clubs),
            Err(Reject::FoundationSuitMismatch {
                card: card(Rank::Two, Suit::Hearts),
                suit: Suit::Clubs,
            })
        );

        // Ace starts the hearts foundation.
        game.waste[0] = card(Rank::Ace, Suit::Hearts);
        let ace_to_hearts = Action::Move {
            from: PileRef::Waste,
            to: PileRef::Foundation(Suit::Hearts),
            count: 1,
        };
        assert!(game.apply(ace_to_hearts).is_ok());
        assert_eq!(
            game.foundation(Suit::Hearts),
            &[card(Rank::Ace, Suit::Hearts)]
        );
        assert_eq!(game.waste_len(), 0);

        // Three cannot skip two.
        game.waste[0] = card(Rank::Three, Suit::Hearts);
        game.waste_len = 1;
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Waste,
                to: PileRef::Foundation(Suit::Hearts),
                count: 1,
            }),
            Err(Reject::FoundationNotNext {
                card: card(Rank::Three, Suit::Hearts),
                foundation_top: Some(card(Rank::Ace, Suit::Hearts)),
            })
        );

        // Two from the tableau can build on the ace, then the ace can be
        // pulled back from the foundation onto a black two? Build a tableau
        // with black three so the red two (Hearts) fits on it, and an empty
        // column for the ace (king? no, ace cannot go on empty).
        game.tableau[0].push(slot(card(Rank::Two, Suit::Hearts), true));
        let two_to_foundation = Action::Move {
            from: PileRef::Tableau(0),
            to: PileRef::Foundation(Suit::Hearts),
            count: 1,
        };
        assert!(game.apply(two_to_foundation).is_ok());
        assert_eq!(game.foundation(Suit::Hearts).len(), 2);

        // Move the two of hearts back off the foundation onto a black three.
        game.tableau[1].push(slot(card(Rank::Three, Suit::Clubs), true));
        let foundation_to_tableau = Action::Move {
            from: PileRef::Foundation(Suit::Hearts),
            to: PileRef::Tableau(1),
            count: 1,
        };
        let event = game.apply(foundation_to_tableau).unwrap();
        assert_eq!(
            event,
            Event::Moved {
                from: PileRef::Foundation(Suit::Hearts),
                to: PileRef::Tableau(1),
                count: 1,
                exposed: None,
            }
        );
        assert_eq!(
            game.tableau(1).unwrap().last().unwrap().card(),
            card(Rank::Two, Suit::Hearts)
        );
        assert_eq!(
            game.foundation(Suit::Hearts),
            &[card(Rank::Ace, Suit::Hearts)]
        );

        // Foundation to foundation, foundation count > 1, and empty source
        // are rejected.
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Foundation(Suit::Hearts),
                to: PileRef::Foundation(Suit::Spades),
                count: 1,
            }),
            Err(Reject::InvalidDestination(PileRef::Foundation(
                Suit::Spades
            )))
        );
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Foundation(Suit::Hearts),
                to: PileRef::Tableau(2),
                count: 2,
            }),
            Err(Reject::InvalidCount { count: 2 })
        );
        assert_eq!(
            game.apply(Action::Move {
                from: PileRef::Foundation(Suit::Diamonds),
                to: PileRef::Tableau(2),
                count: 1,
            }),
            Err(Reject::SourceEmpty(PileRef::Foundation(Suit::Diamonds)))
        );
    }

    #[test]
    fn internal_draw_three_handles_fewer_than_three_cards() {
        let mut game = forced_game(Config::new(0, DrawMode::Three));
        game.stock[0] = card(Rank::Two, Suit::Clubs);
        game.stock[1] = card(Rank::Three, Suit::Clubs);
        game.stock[2] = card(Rank::Four, Suit::Clubs);
        game.stock[3] = card(Rank::Five, Suit::Clubs);
        game.stock_len = 4;

        // Draw three: top is Five, then Four, then Three; Two remains.
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 3 }));
        assert_eq!(game.stock_len(), 1);
        assert_eq!(
            game.waste(),
            &[
                card(Rank::Five, Suit::Clubs),
                card(Rank::Four, Suit::Clubs),
                card(Rank::Three, Suit::Clubs),
            ]
        );
        assert_eq!(game.waste_top(), Some(card(Rank::Three, Suit::Clubs)));

        // Only one card remains: the next draw takes one card, not three.
        assert_eq!(game.apply(Action::Draw), Ok(Event::Drew { count: 1 }));
        assert_eq!(game.stock_len(), 0);
        assert_eq!(game.waste_top(), Some(card(Rank::Two, Suit::Clubs)));
        assert_eq!(game.apply(Action::Draw), Err(Reject::StockEmpty));

        // Recycled waste becomes the stock in reverse order, restoring the
        // original bottom-to-top stock.
        assert_eq!(
            game.apply(Action::Recycle),
            Ok(Event::Recycled { count: 4 })
        );
        assert_eq!(
            game.stock(),
            &[
                card(Rank::Two, Suit::Clubs),
                card(Rank::Three, Suit::Clubs),
                card(Rank::Four, Suit::Clubs),
                card(Rank::Five, Suit::Clubs),
            ]
        );
        assert_eq!(game.waste_len(), 0);

        // A stock of two draws both, then stops.
        let mut two = forced_game(Config::new(0, DrawMode::Three));
        two.stock[0] = card(Rank::Two, Suit::Clubs);
        two.stock[1] = card(Rank::Three, Suit::Clubs);
        two.stock_len = 2;
        assert_eq!(two.apply(Action::Draw), Ok(Event::Drew { count: 2 }));
        assert_eq!(two.stock_len(), 0);
        assert_eq!(
            two.waste(),
            &[card(Rank::Three, Suit::Clubs), card(Rank::Two, Suit::Clubs),]
        );
    }

    #[test]
    fn internal_empty_game_rejects_draw_and_recycle() {
        let config = Config::new(0, DrawMode::One);
        let mut game = forced_game(config);
        assert!(!game.is_won());
        assert_eq!(game.status(), GameStatus::InProgress);
        assert_eq!(game.remaining(), 52);
        assert!(game.legal_actions().is_empty());
        assert_eq!(game.apply(Action::Draw), Err(Reject::StockEmpty));
        assert_eq!(game.apply(Action::Recycle), Err(Reject::WasteEmpty));
    }

    #[test]
    fn internal_state_hash_covers_hidden_cards_and_face_up_flags() {
        let config = Config::new(13, DrawMode::One);
        let mut game = forced_game(config);
        game.tableau[0].push(slot(card(Rank::Two, Suit::Clubs), false));
        game.tableau[0].push(slot(card(Rank::King, Suit::Spades), true));
        let base = game.state_hash();

        // Same visible layout and column lengths, different hidden card.
        game.tableau[0].cards[0].card = card(Rank::Three, Suit::Clubs);
        let changed_hidden = game.state_hash();
        assert_ne!(base, changed_hidden);

        // Same cards, changed visibility flag.
        game.tableau[0].cards[1].face_up = false;
        let changed_visibility = game.state_hash();
        assert_ne!(changed_hidden, changed_visibility);

        // Same cards and visibility, changed config draw mode.
        let mut other_mode = game;
        other_mode.config.draw_mode = DrawMode::Three;
        assert_ne!(other_mode.state_hash(), changed_visibility);
    }
}
