//! The Blackjack state machine: actions, events, settlement, views, and hash.

use core::fmt;

use ldlt_cards::Card;
use ldlt_rng::SplitMix64;

use crate::config::{ConfigError, GameConfig};
use crate::hand::{hand_value, Hand, HandValue};
use crate::hash::Fnv1a64;
use crate::shoe::Shoe;

/// The maximum number of legal actions a position can expose.
const MAX_LEGAL_ACTIONS: usize = 4;

/// A player action accepted by [`Game::apply`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Draw one card. Busts and totals of 21 settle automatically.
    Hit,
    /// End the player turn and let the dealer play.
    Stand,
    /// Double the hand: allowed only on the first two cards when the
    /// configuration permits it. Draws exactly one card, then settles.
    DoubleDown,
    /// Deal the next hand after the current hand has settled.
    NextHand,
}

impl fmt::Display for Action {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Hit => "hit",
            Self::Stand => "stand",
            Self::DoubleDown => "double_down",
            Self::NextHand => "next_hand",
        })
    }
}

/// The visible status of the current hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Status {
    /// The player must choose an action.
    PlayerTurn,
    /// The hand has settled; only [`Action::NextHand`] is legal.
    Settled,
}

impl Status {
    /// Returns `true` when the hand is still awaiting a player action.
    #[must_use]
    pub const fn is_player_turn(self) -> bool {
        matches!(self, Self::PlayerTurn)
    }

    /// Returns `true` when the hand has settled.
    #[must_use]
    pub const fn is_settled(self) -> bool {
        matches!(self, Self::Settled)
    }

    const fn code(self) -> u8 {
        match self {
            Self::PlayerTurn => 0,
            Self::Settled => 1,
        }
    }
}

/// The result of a settled hand.
///
/// No bankroll is tracked. The variants express the rule outcome; a caller
/// that keeps chips can assign its own payouts (for example 1:1 for
/// [`Outcome::PlayerWin`], 3:2 for [`Outcome::PlayerBlackjack`], and stake
/// return for [`Outcome::Push`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Outcome {
    /// Player natural blackjack beat a non-natural dealer hand.
    PlayerBlackjack,
    /// Player total beat the dealer total, or the dealer busted.
    PlayerWin,
    /// Player and dealer totals are equal.
    Push,
    /// Dealer total beat the player total, or the player busted.
    DealerWin,
    /// Dealer natural blackjack beat a non-natural player hand.
    DealerBlackjack,
}

impl Outcome {
    /// Returns `true` for any player win, including a natural blackjack.
    #[must_use]
    pub const fn is_player_win(self) -> bool {
        matches!(self, Self::PlayerBlackjack | Self::PlayerWin)
    }

    /// Returns `true` for any dealer win, including a dealer blackjack.
    #[must_use]
    pub const fn is_dealer_win(self) -> bool {
        matches!(self, Self::DealerWin | Self::DealerBlackjack)
    }

    /// Returns `true` for a push.
    #[must_use]
    pub const fn is_push(self) -> bool {
        matches!(self, Self::Push)
    }

    const fn code(self) -> u8 {
        match self {
            Self::PlayerBlackjack => 0,
            Self::PlayerWin => 1,
            Self::Push => 2,
            Self::DealerWin => 3,
            Self::DealerBlackjack => 4,
        }
    }
}

/// Reasons [`Game::apply`] rejects an action without changing state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reject {
    /// The hand is still in progress; only [`Action::NextHand`] applies after
    /// settlement.
    HandInProgress,
    /// The hand has settled; player actions are no longer legal.
    HandOver,
    /// Double down is disabled by the configuration.
    DoubleDownNotAllowed,
    /// Double down is only legal on the first two cards of the hand.
    CannotDouble,
}

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::HandInProgress => "hand_in_progress",
            Self::HandOver => "hand_over",
            Self::DoubleDownNotAllowed => "double_down_not_allowed",
            Self::CannotDouble => "cannot_double",
        })
    }
}

/// The event produced by a successful [`Game::apply`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Event {
    /// The player hit and drew `card`.
    Hit {
        /// The drawn card.
        card: Card,
        /// The player's hand value after the draw.
        hand_value: HandValue,
        /// `Some` when the draw busted or reached 21 and settled the hand.
        outcome: Option<Outcome>,
    },
    /// The player stood and the dealer resolved the hand.
    Stand {
        /// The settled outcome.
        outcome: Outcome,
    },
    /// The player doubled down and drew `card`; the hand settled.
    Double {
        /// The drawn card.
        card: Card,
        /// The player's hand value after the draw.
        hand_value: HandValue,
        /// The settled outcome.
        outcome: Outcome,
    },
    /// A new hand was dealt.
    NextHand {
        /// The one-based hand number.
        hand_number: u32,
        /// Whether the shoe was rebuilt and reshuffled before the deal.
        reshuffled: bool,
        /// Cards remaining in the shoe after the initial deal.
        shoe_remaining: u16,
        /// `Some` when the deal itself settled the hand by naturals.
        outcome: Option<Outcome>,
    },
}

impl Event {
    /// Returns the settled outcome carried by this event, if any.
    #[must_use]
    pub const fn outcome(self) -> Option<Outcome> {
        match self {
            Self::Hit { outcome, .. } => outcome,
            Self::Stand { outcome } => Some(outcome),
            Self::Double { outcome, .. } => Some(outcome),
            Self::NextHand { outcome, .. } => outcome,
        }
    }
}

/// A fixed-capacity list of legal actions for the current position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegalActions {
    actions: [Action; MAX_LEGAL_ACTIONS],
    len: u8,
}

impl LegalActions {
    const fn empty() -> Self {
        Self {
            actions: [Action::Hit; MAX_LEGAL_ACTIONS],
            len: 0,
        }
    }

    fn push(&mut self, action: Action) {
        let len = self.len as usize;
        if len < MAX_LEGAL_ACTIONS {
            self.actions[len] = action;
            self.len += 1;
        }
    }

    /// Returns the legal actions as a slice in canonical order:
    /// `Hit`, `Stand`, `DoubleDown`, `NextHand`.
    #[must_use]
    pub fn as_slice(&self) -> &[Action] {
        &self.actions[..self.len as usize]
    }

    /// Returns the number of legal actions.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    /// Returns `true` when no action is legal.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` when `action` is legal.
    #[must_use]
    pub fn contains(&self, action: Action) -> bool {
        self.as_slice().contains(&action)
    }

    /// Iterates over the legal actions in canonical order.
    pub fn iter(&self) -> core::slice::Iter<'_, Action> {
        self.as_slice().iter()
    }
}

impl<'a> IntoIterator for &'a LegalActions {
    type Item = &'a Action;
    type IntoIter = core::slice::Iter<'a, Action>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// A masked player view that never exposes the dealer hole card, the seed, or
/// the remaining shoe order.
///
/// The view contains the player's hand, the dealer upcard and card count, the
/// shoe remaining count, the status, the outcome, and the legal actions. It
/// keeps the hole card hidden even after settlement; callers that want the
/// full showdown use [`Game::dealer_hand`] on the full state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlayerView {
    status: Status,
    player_hand: Hand,
    dealer_upcard: Card,
    dealer_card_count: u8,
    shoe_remaining: u16,
    outcome: Option<Outcome>,
    legal_actions: LegalActions,
}

impl PlayerView {
    /// Returns the hand status.
    #[must_use]
    pub const fn status(&self) -> Status {
        self.status
    }

    /// Returns the player's hand, including all player cards and double flag.
    #[must_use]
    pub const fn player_hand(&self) -> &Hand {
        &self.player_hand
    }

    /// Returns the player's evaluated hand value.
    #[must_use]
    pub fn player_value(&self) -> HandValue {
        self.player_hand.value()
    }

    /// Returns the dealer's visible upcard.
    #[must_use]
    pub const fn dealer_upcard(&self) -> Card {
        self.dealer_upcard
    }

    /// Returns the dealer upcard's standalone value (ace counted as 11).
    #[must_use]
    pub fn dealer_upcard_value(&self) -> HandValue {
        hand_value(&[self.dealer_upcard])
    }

    /// Returns the number of cards the dealer holds, including the hole card.
    #[must_use]
    pub const fn dealer_card_count(&self) -> u8 {
        self.dealer_card_count
    }

    /// Returns the number of dealer cards currently hidden from the player.
    #[must_use]
    pub const fn dealer_hidden_count(&self) -> u8 {
        self.dealer_card_count.saturating_sub(1)
    }

    /// Returns the number of cards remaining in the shoe.
    #[must_use]
    pub const fn shoe_remaining(&self) -> u16 {
        self.shoe_remaining
    }

    /// Returns the settled outcome, or `None` while the hand is in progress.
    #[must_use]
    pub const fn outcome(&self) -> Option<Outcome> {
        self.outcome
    }

    /// Returns the legal actions for this view.
    #[must_use]
    pub const fn legal_actions(&self) -> LegalActions {
        self.legal_actions
    }
}

/// A deterministic single-player Blackjack game.
///
/// Construct with [`Game::new`], which validates the configuration, builds
/// and shuffles the shoe, and deals the first hand. Apply actions with
/// [`Game::apply`] and inspect the masked [`PlayerView`] or the full state.
///
/// The full state derives [`Clone`], [`PartialEq`], and [`Eq`], so cloning a
/// game is a canonical snapshot round-trip. No ambient randomness is used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    config: GameConfig,
    rng: SplitMix64,
    shoe: Shoe,
    player: Hand,
    dealer: Hand,
    status: Status,
    outcome: Option<Outcome>,
    hand_number: u32,
    shoe_reshuffles: u32,
}

impl Game {
    /// Creates a game, validates `config`, shuffles the shoe, and deals the
    /// first hand.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigError`] when the deck count or cut-card threshold is
    /// invalid. No state is created on error.
    pub fn new(config: GameConfig) -> Result<Self, ConfigError> {
        config.validate()?;
        let mut rng = SplitMix64::new(config.seed());
        let Some(shoe) = Shoe::new(config.decks(), &mut rng) else {
            return Err(ConfigError::DecksOutOfRange(config.decks()));
        };
        let mut game = Self {
            config,
            rng,
            shoe,
            player: Hand::empty(),
            dealer: Hand::empty(),
            status: Status::PlayerTurn,
            outcome: None,
            hand_number: 0,
            shoe_reshuffles: 0,
        };
        game.deal_hand();
        Ok(game)
    }

    /// Returns the configuration copied from the game.
    #[must_use]
    pub const fn config(&self) -> GameConfig {
        self.config
    }

    /// Returns the current hand status.
    #[must_use]
    pub const fn status(&self) -> Status {
        self.status
    }

    /// Returns the settled outcome, or `None` while the hand is in progress.
    #[must_use]
    pub const fn outcome(&self) -> Option<Outcome> {
        self.outcome
    }

    /// Returns the full player hand.
    #[must_use]
    pub const fn player_hand(&self) -> &Hand {
        &self.player
    }

    /// Returns the full dealer hand, including the hole card.
    ///
    /// The dealer hand stores the upcard first and the hole card second,
    /// followed by any dealer hit cards.
    #[must_use]
    pub const fn dealer_hand(&self) -> &Hand {
        &self.dealer
    }

    /// Returns the dealer's visible first card.
    ///
    /// A constructed game always has two dealer cards, so this indexing is
    /// total for every reachable state.
    #[must_use]
    pub fn dealer_upcard(&self) -> Card {
        self.dealer.cards()[0]
    }

    /// Returns the dealer's hidden second card from the full state.
    ///
    /// A constructed game always has two dealer cards. Use [`masked_view`](Self::masked_view)
    /// when the hole card must stay hidden.
    #[must_use]
    pub fn dealer_hole_card(&self) -> Card {
        self.dealer.cards()[1]
    }

    /// Returns the one-based number of the current hand.
    #[must_use]
    pub const fn hand_number(&self) -> u32 {
        self.hand_number
    }

    /// Returns the number of times the shoe has been rebuilt and reshuffled
    /// since construction. The initial shuffle is not counted.
    #[must_use]
    pub const fn shoe_reshuffles(&self) -> u32 {
        self.shoe_reshuffles
    }

    /// Returns the number of cards remaining in the shoe.
    #[must_use]
    pub fn shoe_remaining(&self) -> usize {
        self.shoe.len()
    }

    /// Returns the full remaining shoe from bottom to top.
    #[must_use]
    pub const fn shoe(&self) -> &Shoe {
        &self.shoe
    }

    /// Returns the current raw SplitMix64 state.
    #[must_use]
    pub const fn rng_state(&self) -> u64 {
        self.rng.state()
    }

    /// Returns the legal actions for the current position.
    #[must_use]
    pub fn legal_actions(&self) -> LegalActions {
        let mut actions = LegalActions::empty();
        match self.status {
            Status::PlayerTurn => {
                actions.push(Action::Hit);
                actions.push(Action::Stand);
                if self.config.allow_double_down() && self.player.len() == 2 {
                    actions.push(Action::DoubleDown);
                }
            }
            Status::Settled => actions.push(Action::NextHand),
        }
        actions
    }

    /// Returns the masked player view.
    ///
    /// The view exposes the player's hand, the dealer upcard, the dealer card
    /// count, and the shoe remaining count. It never exposes the hole card,
    /// the seed, the remaining shoe order, or the RNG state.
    #[must_use]
    pub fn masked_view(&self) -> PlayerView {
        PlayerView {
            status: self.status,
            player_hand: self.player,
            dealer_upcard: self.dealer_upcard(),
            dealer_card_count: self.dealer.len() as u8,
            shoe_remaining: self.shoe.len() as u16,
            outcome: self.outcome,
            legal_actions: self.legal_actions(),
        }
    }

    /// Alias for [`masked_view`](Self::masked_view).
    #[must_use]
    pub fn player_view(&self) -> PlayerView {
        self.masked_view()
    }

    /// Applies one action, returning an [`Event`] on success.
    ///
    /// The game state is unchanged when an action is rejected.
    ///
    /// # Errors
    ///
    /// Returns [`Reject::HandOver`] for player actions after settlement,
    /// [`Reject::HandInProgress`] for `NextHand` before settlement,
    /// [`Reject::DoubleDownNotAllowed`] when double down is disabled, and
    /// [`Reject::CannotDouble`] when the hand no longer has two cards.
    pub fn apply(&mut self, action: Action) -> Result<Event, Reject> {
        match action {
            Action::Hit => self.hit(),
            Action::Stand => self.stand(),
            Action::DoubleDown => self.double_down(),
            Action::NextHand => self.start_next_hand(),
        }
    }

    /// Starts the next hand after settlement.
    ///
    /// This is equivalent to `apply(Action::NextHand)` and returns the same
    /// [`Event::NextHand`] event.
    ///
    /// # Errors
    ///
    /// Returns [`Reject::HandInProgress`] while the current hand is unsettled.
    pub fn start_next_hand(&mut self) -> Result<Event, Reject> {
        if self.status != Status::Settled {
            return Err(Reject::HandInProgress);
        }
        let (reshuffled, outcome) = self.deal_hand();
        Ok(Event::NextHand {
            hand_number: self.hand_number,
            reshuffled,
            shoe_remaining: self.shoe.len() as u16,
            outcome,
        })
    }

    /// Alias for [`start_next_hand`](Self::start_next_hand).
    ///
    /// # Errors
    ///
    /// Returns [`Reject::HandInProgress`] while the current hand is unsettled.
    pub fn new_hand(&mut self) -> Result<Event, Reject> {
        self.start_next_hand()
    }

    /// Returns FNV-1a 64 over the canonical full-state encoding.
    ///
    /// The encoding includes a format tag, the configuration (seed, decks,
    /// dealer rule, double-down flag, cut card), status, outcome, hand number,
    /// reshuffle count, every player and dealer card in order, both doubled
    /// flags, the RNG state, the remaining shoe length, and every remaining
    /// shoe card from bottom to top. All multi-byte fields are little-endian.
    /// The encoding is stable for format tag `ldlt-blackjack|state|1`.
    #[must_use]
    pub fn state_hash(&self) -> u64 {
        let mut hasher = Fnv1a64::new();
        hasher.write(b"ldlt-blackjack|state|1");
        hasher.write(&self.config.seed().to_le_bytes());
        hasher.write(&[
            self.config.decks(),
            self.config.dealer_rule_code(),
            u8::from(self.config.allow_double_down()),
        ]);
        hasher.write(&self.config.cut_card().to_le_bytes());
        hasher.write(&[
            self.status.code(),
            match self.outcome {
                None => 0,
                Some(outcome) => outcome.code() + 1,
            },
        ]);
        hasher.write(&self.hand_number.to_le_bytes());
        hasher.write(&self.shoe_reshuffles.to_le_bytes());
        hash_hand(&mut hasher, &self.player);
        hash_hand(&mut hasher, &self.dealer);
        hasher.write(&self.rng.state().to_le_bytes());
        hasher.write(&(self.shoe.len() as u16).to_le_bytes());
        for &card in self.shoe.cards() {
            hasher.write(&[card.index()]);
        }
        hasher.finish()
    }

    fn hit(&mut self) -> Result<Event, Reject> {
        if self.status != Status::PlayerTurn {
            return Err(Reject::HandOver);
        }
        let card = self.draw_card();
        self.player.push(card);
        let value = self.player.value();
        if value.is_bust() {
            let outcome = self.finish(Outcome::DealerWin);
            Ok(Event::Hit {
                card,
                hand_value: value,
                outcome: Some(outcome),
            })
        } else if value.is_21() {
            let outcome = self.play_dealer_and_settle();
            Ok(Event::Hit {
                card,
                hand_value: value,
                outcome: Some(outcome),
            })
        } else {
            Ok(Event::Hit {
                card,
                hand_value: value,
                outcome: None,
            })
        }
    }

    fn stand(&mut self) -> Result<Event, Reject> {
        if self.status != Status::PlayerTurn {
            return Err(Reject::HandOver);
        }
        let outcome = self.play_dealer_and_settle();
        Ok(Event::Stand { outcome })
    }

    fn double_down(&mut self) -> Result<Event, Reject> {
        if self.status != Status::PlayerTurn {
            return Err(Reject::HandOver);
        }
        if !self.config.allow_double_down() {
            return Err(Reject::DoubleDownNotAllowed);
        }
        if self.player.len() != 2 {
            return Err(Reject::CannotDouble);
        }
        self.player.mark_doubled();
        let card = self.draw_card();
        self.player.push(card);
        let value = self.player.value();
        let outcome = if value.is_bust() {
            self.finish(Outcome::DealerWin)
        } else {
            self.play_dealer_and_settle()
        };
        Ok(Event::Double {
            card,
            hand_value: value,
            outcome,
        })
    }

    /// Deals a fresh hand: player, dealer upcard, player, dealer hole card.
    fn deal_hand(&mut self) -> (bool, Option<Outcome>) {
        self.hand_number = self.hand_number.wrapping_add(1);
        let minimum_remaining = usize::from(self.config.cut_card()).max(4);
        let mut reshuffled = false;
        if self.shoe.len() < minimum_remaining {
            self.reshuffle_shoe();
            reshuffled = true;
        }
        self.player = Hand::empty();
        self.dealer = Hand::empty();
        self.outcome = None;
        self.status = Status::PlayerTurn;

        let player_first = self.draw_card();
        let dealer_upcard = self.draw_card();
        let player_second = self.draw_card();
        let dealer_hole = self.draw_card();

        self.player.push(player_first);
        self.dealer.push(dealer_upcard);
        self.player.push(player_second);
        self.dealer.push(dealer_hole);
        let outcome = self.resolve_naturals();
        (reshuffled, outcome)
    }

    fn resolve_naturals(&mut self) -> Option<Outcome> {
        match (self.player.is_blackjack(), self.dealer.is_blackjack()) {
            (true, true) => Some(self.finish(Outcome::Push)),
            (true, false) => Some(self.finish(Outcome::PlayerBlackjack)),
            (false, true) => Some(self.finish(Outcome::DealerBlackjack)),
            (false, false) => {
                self.status = Status::PlayerTurn;
                self.outcome = None;
                None
            }
        }
    }

    fn play_dealer(&mut self) {
        loop {
            let value = self.dealer.value();
            let hits_soft_17 =
                value.total == 17 && value.soft && self.config.dealer_rule().hits_soft_17();
            if value.total >= 17 && !hits_soft_17 {
                break;
            }
            let card = self.draw_card();
            self.dealer.push(card);
        }
    }

    fn play_dealer_and_settle(&mut self) -> Outcome {
        self.play_dealer();
        let player_total = self.player.value().total;
        let dealer_total = self.dealer.value().total;
        let outcome = if dealer_total > 21 || player_total > dealer_total {
            Outcome::PlayerWin
        } else if player_total < dealer_total {
            Outcome::DealerWin
        } else {
            Outcome::Push
        };
        self.finish(outcome)
    }

    fn finish(&mut self, outcome: Outcome) -> Outcome {
        self.status = Status::Settled;
        self.outcome = Some(outcome);
        outcome
    }

    fn draw_card(&mut self) -> Card {
        if self.shoe.is_empty() {
            self.reshuffle_shoe();
        }
        match self.shoe.draw() {
            Some(card) => card,
            None => {
                self.reshuffle_shoe();
                self.shoe.draw().expect("a rebuilt shoe always has cards")
            }
        }
    }

    fn reshuffle_shoe(&mut self) {
        self.shoe.reshuffle(&mut self.rng);
        self.shoe_reshuffles = self.shoe_reshuffles.wrapping_add(1);
    }
}

fn hash_hand(hasher: &mut Fnv1a64, hand: &Hand) {
    hasher.write(&[hand.len() as u8, u8::from(hand.is_doubled())]);
    for &card in hand.cards() {
        hasher.write(&[card.index()]);
    }
}

impl Default for Game {
    fn default() -> Self {
        Self::new(GameConfig::default()).expect("default configuration is valid")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{DealerRule, DEFAULT_CUT_CARD};
    use crate::hand::MAX_HAND_CARDS;
    use ldlt_cards::{Rank, Suit};

    fn c(rank: Rank, suit: Suit) -> Card {
        Card::new(rank, suit)
    }

    /// Builds a game and then overwrites the hands and remaining shoe so a
    /// test can pin an exact position. `remaining` is bottom-to-top, so the
    /// last element is drawn first.
    fn rigged(
        rule: DealerRule,
        double_down: bool,
        player: &[Card],
        dealer: &[Card],
        remaining: &[Card],
    ) -> Game {
        let config = GameConfig::new(0)
            .with_dealer_rule(rule)
            .with_double_down(double_down)
            .with_cut_card(0);
        let mut game = Game::new(config).unwrap();
        game.player = Hand::from_cards(player).unwrap();
        game.dealer = Hand::from_cards(dealer).unwrap();
        game.shoe = Shoe::from_remaining(remaining, 1).unwrap();
        game.status = Status::PlayerTurn;
        game.outcome = None;
        assert_eq!(game.dealer.value(), hand_value(dealer));
        game
    }

    #[test]
    fn dealer_stands_on_soft_17_by_default() {
        // Dealer A,6 = soft 17. Player T,8 = hard 18.
        let mut game = rigged(
            DealerRule::StandsOnSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Eight, Suit::Diamonds)],
            &[c(Rank::Ace, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Two, Suit::Clubs)],
        );
        assert_eq!(game.dealer.value(), HandValue::new(17, true));
        assert_eq!(
            game.apply(Action::Stand).unwrap(),
            Event::Stand {
                outcome: Outcome::PlayerWin
            }
        );
        assert_eq!(game.dealer.len(), 2);
        assert_eq!(game.dealer.value(), HandValue::new(17, true));
        assert_eq!(game.status(), Status::Settled);
        assert_eq!(game.outcome(), Some(Outcome::PlayerWin));
    }

    #[test]
    fn dealer_hits_soft_17() {
        // Dealer A,6 = soft 17; H17 draws a 2 -> soft 19, then stands.
        let mut game = rigged(
            DealerRule::HitsSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Eight, Suit::Diamonds)],
            &[c(Rank::Ace, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Two, Suit::Clubs)],
        );
        assert_eq!(
            game.apply(Action::Stand).unwrap(),
            Event::Stand {
                outcome: Outcome::DealerWin
            }
        );
        assert_eq!(game.dealer.len(), 3);
        assert_eq!(game.dealer.value(), HandValue::new(19, true));
        assert_eq!(game.outcome(), Some(Outcome::DealerWin));
    }

    #[test]
    fn dealer_h17_stops_after_soft_17_becomes_hard() {
        // Dealer A,6 soft 17 draws a 10 -> hard 17, then stands.
        let mut game = rigged(
            DealerRule::HitsSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Eight, Suit::Diamonds)],
            &[c(Rank::Ace, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Clubs)],
        );
        assert_eq!(
            game.apply(Action::Stand).unwrap(),
            Event::Stand {
                outcome: Outcome::PlayerWin
            }
        );
        assert_eq!(game.dealer.len(), 3);
        assert_eq!(game.dealer.value(), HandValue::new(17, false));
        assert!(!game.dealer.value().is_soft());
    }

    #[test]
    fn dealer_draws_to_seventeen_and_busts() {
        // Dealer T,6 = 16 draws 9 -> 25 bust. Player T,8 = 18.
        let drawn = c(Rank::Nine, Suit::Spades);
        let mut game = rigged(
            DealerRule::StandsOnSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Eight, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Six, Suit::Clubs)],
            &[drawn],
        );
        assert_eq!(
            game.apply(Action::Stand).unwrap(),
            Event::Stand {
                outcome: Outcome::PlayerWin
            }
        );
        assert_eq!(game.dealer.len(), 3);
        assert_eq!(game.dealer.cards()[2], drawn);
        assert!(game.dealer.value().is_bust());
    }

    #[test]
    fn player_hit_to_21_is_not_a_blackjack() {
        // Player T,2 = 12 draws 9 -> 21, auto-stands; dealer T,7 = 17.
        let hit = c(Rank::Nine, Suit::Spades);
        let mut game = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Two, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Seven, Suit::Clubs)],
            &[hit],
        );
        let event = game.apply(Action::Hit).unwrap();
        assert_eq!(
            event,
            Event::Hit {
                card: hit,
                hand_value: HandValue::new(21, false),
                outcome: Some(Outcome::PlayerWin),
            }
        );
        assert!(game.player_hand().value().is_21());
        assert!(!game.player_hand().is_blackjack());
        assert_eq!(game.status(), Status::Settled);
        assert_eq!(game.outcome(), Some(Outcome::PlayerWin));
    }

    #[test]
    fn player_bust_loses_without_dealer_draw() {
        let hit = c(Rank::Nine, Suit::Spades);
        let mut game = rigged(
            DealerRule::StandsOnSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Seven, Suit::Clubs)],
            &[hit],
        );
        let event = game.apply(Action::Hit).unwrap();
        assert_eq!(
            event,
            Event::Hit {
                card: hit,
                hand_value: HandValue::new(25, false),
                outcome: Some(Outcome::DealerWin),
            }
        );
        assert_eq!(
            game.dealer.len(),
            2,
            "dealer must not draw after player bust"
        );
        assert_eq!(game.status(), Status::Settled);
        assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
    }

    #[test]
    fn stand_settles_win_loss_and_push() {
        let squeeze = [c(Rank::Ten, Suit::Hearts), c(Rank::Eight, Suit::Clubs)];

        // Push: both 18.
        let mut push = rigged(
            DealerRule::StandsOnSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Eight, Suit::Diamonds)],
            &squeeze,
            &[],
        );
        assert_eq!(
            push.apply(Action::Stand).unwrap(),
            Event::Stand {
                outcome: Outcome::Push
            }
        );

        // Player win: 19 beats 18.
        let mut win = rigged(
            DealerRule::StandsOnSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Nine, Suit::Diamonds)],
            &squeeze,
            &[],
        );
        assert_eq!(
            win.apply(Action::Stand).unwrap(),
            Event::Stand {
                outcome: Outcome::PlayerWin
            }
        );

        // Dealer win: 17 loses to 18.
        let mut loss = rigged(
            DealerRule::StandsOnSoft17,
            false,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Seven, Suit::Diamonds)],
            &squeeze,
            &[],
        );
        assert_eq!(
            loss.apply(Action::Stand).unwrap(),
            Event::Stand {
                outcome: Outcome::DealerWin
            }
        );
    }

    #[test]
    fn naturals_settle_immediately_with_correct_outcomes() {
        let ace = c(Rank::Ace, Suit::Spades);
        let king = c(Rank::King, Suit::Hearts);
        let nine = c(Rank::Nine, Suit::Clubs);
        let seven = c(Rank::Seven, Suit::Diamonds);

        let mut player_only = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[ace, king],
            &[nine, seven],
            &[],
        );
        assert_eq!(
            player_only.resolve_naturals(),
            Some(Outcome::PlayerBlackjack)
        );
        assert_eq!(player_only.status(), Status::Settled);
        assert_eq!(player_only.legal_actions().as_slice(), &[Action::NextHand]);
        assert!(player_only.outcome().unwrap().is_player_win());

        let mut both = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[ace, king],
            &[c(Rank::Ace, Suit::Clubs), c(Rank::King, Suit::Diamonds)],
            &[],
        );
        assert_eq!(both.resolve_naturals(), Some(Outcome::Push));
        assert!(both.outcome().unwrap().is_push());

        let mut dealer_only = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[nine, seven],
            &[ace, king],
            &[],
        );
        assert_eq!(
            dealer_only.resolve_naturals(),
            Some(Outcome::DealerBlackjack)
        );
        assert!(dealer_only.outcome().unwrap().is_dealer_win());

        let mut none = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[nine, seven],
            &[nine, seven],
            &[],
        );
        assert_eq!(none.resolve_naturals(), None);
        assert_eq!(none.status(), Status::PlayerTurn);
        assert!(none.outcome().is_none());
    }

    #[test]
    fn double_down_draws_once_and_marks_hand() {
        let drawn = c(Rank::Ten, Suit::Spades);
        let mut game = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[c(Rank::Five, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Seven, Suit::Clubs)],
            &[drawn],
        );
        assert!(game.legal_actions().contains(Action::DoubleDown));

        let event = game.apply(Action::DoubleDown).unwrap();
        assert_eq!(
            event,
            Event::Double {
                card: drawn,
                hand_value: HandValue::new(21, false),
                outcome: Outcome::PlayerWin,
            }
        );
        assert!(game.player_hand().is_doubled());
        assert_eq!(game.player_hand().len(), 3);
        assert_eq!(game.status(), Status::Settled);
        assert_eq!(game.apply(Action::DoubleDown), Err(Reject::HandOver));
    }

    #[test]
    fn double_down_bust_and_disallowed_paths() {
        let drawn = c(Rank::Ten, Suit::Spades);
        let mut bust = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Seven, Suit::Clubs)],
            &[drawn],
        );
        let event = bust.apply(Action::DoubleDown).unwrap();
        assert_eq!(
            event,
            Event::Double {
                card: drawn,
                hand_value: HandValue::new(26, false),
                outcome: Outcome::DealerWin,
            }
        );
        assert_eq!(
            bust.dealer.len(),
            2,
            "dealer must not draw after double bust"
        );
        assert!(bust.player_hand().is_doubled());

        let mut forbidden = rigged(
            DealerRule::StandsOnSoft17,
            false,
            &[c(Rank::Five, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Seven, Suit::Clubs)],
            &[drawn],
        );
        let before = forbidden.state_hash();
        assert!(!forbidden.legal_actions().contains(Action::DoubleDown));
        assert_eq!(
            forbidden.apply(Action::DoubleDown),
            Err(Reject::DoubleDownNotAllowed)
        );
        assert_eq!(forbidden.state_hash(), before);

        let mut after_hit = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[c(Rank::Five, Suit::Clubs), c(Rank::Six, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Seven, Suit::Clubs)],
            &[c(Rank::King, Suit::Spades), c(Rank::Two, Suit::Spades)],
        );
        let hit_event = after_hit.apply(Action::Hit).unwrap();
        assert!(hit_event.outcome().is_none());
        assert_eq!(after_hit.player_hand().len(), 3);
        let before_double = after_hit.state_hash();
        assert_eq!(
            after_hit.apply(Action::DoubleDown),
            Err(Reject::CannotDouble)
        );
        assert_eq!(after_hit.state_hash(), before_double);
    }

    #[test]
    fn legal_actions_follow_status_and_config() {
        let mut game = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[c(Rank::Seven, Suit::Clubs), c(Rank::Eight, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Seven, Suit::Clubs)],
            &[],
        );
        assert_eq!(
            game.legal_actions().as_slice(),
            &[Action::Hit, Action::Stand, Action::DoubleDown]
        );
        assert_eq!(game.legal_actions().len(), 3);
        assert!(!game.legal_actions().is_empty());
        assert_eq!(
            game.legal_actions().iter().copied().collect::<Vec<_>>(),
            vec![Action::Hit, Action::Stand, Action::DoubleDown]
        );
        let collected: Vec<Action> = (&game.legal_actions()).into_iter().copied().collect();
        assert_eq!(collected, game.legal_actions().as_slice());

        let view = game.masked_view();
        assert_eq!(view.legal_actions(), game.legal_actions());
        assert_eq!(view.player_value(), game.player_hand().value());
        assert_eq!(view.dealer_upcard(), game.dealer_upcard());
        assert_eq!(
            view.dealer_upcard_value(),
            hand_value(&[game.dealer_upcard()])
        );
        assert_eq!(view.dealer_card_count(), 2);
        assert_eq!(view.dealer_hidden_count(), 1);
        assert_eq!(view.shoe_remaining() as usize, game.shoe_remaining());
        assert_eq!(view.status(), Status::PlayerTurn);

        game.apply(Action::Stand).unwrap();
        assert_eq!(game.legal_actions().as_slice(), &[Action::NextHand]);
        assert_eq!(game.masked_view().status(), Status::Settled);
        assert!(game.masked_view().outcome().is_some());
    }

    #[test]
    fn apply_rejections_leave_state_unchanged() {
        let mut game = rigged(
            DealerRule::StandsOnSoft17,
            true,
            &[c(Rank::Ten, Suit::Clubs), c(Rank::Eight, Suit::Diamonds)],
            &[c(Rank::Ten, Suit::Hearts), c(Rank::Eight, Suit::Clubs)],
            &[],
        );
        let before = game.clone();
        assert_eq!(game.start_next_hand(), Err(Reject::HandInProgress));
        assert_eq!(game.new_hand(), Err(Reject::HandInProgress));
        assert_eq!(game.apply(Action::NextHand), Err(Reject::HandInProgress));
        assert_eq!(game, before);

        game.apply(Action::Stand).unwrap();
        let settled = game.clone();
        assert_eq!(game.apply(Action::Hit), Err(Reject::HandOver));
        assert_eq!(game.apply(Action::Stand), Err(Reject::HandOver));
        assert_eq!(game.apply(Action::DoubleDown), Err(Reject::HandOver));
        assert_eq!(game, settled);
        assert_eq!(game.outcome(), Some(Outcome::Push));
    }

    #[test]
    fn view_hides_hole_card_and_private_state() {
        for seed in 0..32u64 {
            let game = Game::new(GameConfig::new(seed)).unwrap();
            let hole = game.dealer_hole_card();
            let view = game.masked_view();
            let debug = format!("{:?}", view);
            assert!(
                !debug.contains(&format!("{:?}", hole)),
                "seed {seed}: masked view debug leaked hole card {hole:?}"
            );
            assert!(!debug.contains("seed"));
            assert!(!debug.contains("rng"));
            assert!(!debug.contains("hole"));
            assert_eq!(view.dealer_upcard(), game.dealer_upcard());
            assert_eq!(view.player_hand(), game.player_hand());
            assert_eq!(view, game.player_view());
        }
    }

    #[test]
    fn state_hash_is_deterministic_and_state_sensitive() {
        let config = GameConfig::new(1234);
        let mut a = Game::new(config).unwrap();
        let b = a.clone();
        assert_eq!(a, b);
        assert_eq!(a.state_hash(), b.state_hash());

        let initial = a.state_hash();
        a.apply(Action::Hit).unwrap();
        assert_ne!(a.state_hash(), initial);

        // Replaying the same action from a snapshot gives the same state/hash.
        let mut replay = b.clone();
        replay.apply(Action::Hit).unwrap();
        assert_eq!(a, replay);
        assert_eq!(a.state_hash(), replay.state_hash());

        let mut other_seed = Game::new(GameConfig::new(1235)).unwrap();
        assert_ne!(other_seed.state_hash(), initial);
        other_seed.apply(Action::Stand).unwrap();
        assert_ne!(other_seed.state_hash(), initial);

        let other_rule =
            Game::new(GameConfig::new(1234).with_dealer_rule(DealerRule::HitsSoft17)).unwrap();
        assert_ne!(other_rule.state_hash(), initial);
        let other_double = Game::new(GameConfig::new(1234).with_double_down(false)).unwrap();
        assert_ne!(other_double.state_hash(), initial);
        let other_cut = Game::new(GameConfig::new(1234).with_cut_card(20)).unwrap();
        assert_ne!(other_cut.state_hash(), initial);
        let other_decks = Game::new(
            GameConfig::new(1234)
                .with_decks(2)
                .with_cut_card(DEFAULT_CUT_CARD),
        )
        .unwrap();
        assert_ne!(other_decks.state_hash(), initial);
    }

    #[test]
    fn new_game_matches_golden_single_deck_seed_zero() {
        let game = Game::new(GameConfig::new(0)).unwrap();
        assert_eq!(game.config().seed(), 0);
        assert_eq!(game.hand_number(), 1);
        assert_eq!(game.shoe_reshuffles(), 0);
        assert_eq!(
            game.player_hand()
                .cards()
                .iter()
                .map(|card| card.index())
                .collect::<Vec<_>>(),
            vec![35, 29]
        );
        assert_eq!(
            game.dealer_hand()
                .cards()
                .iter()
                .map(|card| card.index())
                .collect::<Vec<_>>(),
            vec![12, 18]
        );
        assert_eq!(game.dealer_upcard().index(), 12);
        assert_eq!(game.dealer_hole_card().index(), 18);
        assert_eq!(game.player_hand().value(), HandValue::new(15, false));
        assert_eq!(game.dealer_hand().value(), HandValue::new(18, true));
        assert_eq!(game.status(), Status::PlayerTurn);
        assert_eq!(game.shoe_remaining(), 48);
        assert_eq!(
            game.legal_actions().as_slice(),
            &[Action::Hit, Action::Stand, Action::DoubleDown]
        );
    }

    #[test]
    fn hand_hash_helper_is_canonical() {
        let mut a = Fnv1a64::new();
        let mut b = Fnv1a64::new();
        let hand =
            Hand::from_cards(&[c(Rank::Ace, Suit::Spades), c(Rank::King, Suit::Hearts)]).unwrap();
        hash_hand(&mut a, &hand);
        hash_hand(&mut b, &hand);
        assert_eq!(a.finish(), b.finish());
        let mut doubled = hand;
        doubled.mark_doubled();
        let mut c_hasher = Fnv1a64::new();
        hash_hand(&mut c_hasher, &doubled);
        assert_ne!(a.finish(), c_hasher.finish());
    }

    #[test]
    fn max_hand_cards_is_safely_large() {
        assert_eq!(MAX_HAND_CARDS, 32);
    }
}
