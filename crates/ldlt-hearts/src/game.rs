//! The Hearts hand and match state machine.

use ldlt_cards::{Card, CardSet, Deck, Suit};
use ldlt_rng::SplitMix64;

use crate::hash::game_state_hash;
use crate::rules::{
    is_point_card, points_for_card, Action, DealError, IllegalMove, PassDirection, Phase, Seat,
    DECK_LEN, MAX_TRICKS, TOTAL_HAND_POINTS,
};
use crate::state::{
    Config, Event, Hand, HandResult, MoonRule, MoveList, PassedCards, Trick, TrickHistory,
    TrickPlay, TrickRecord, PLACEHOLDER_CARD,
};
use crate::view::MaskedView;

const PERMUTATION_LEN: usize = DECK_LEN;

/// Builds the deterministic 52-card deal order for `seed`.
///
/// The standard deck starts in ascending canonical card order (as produced by
/// [`Deck::standard`]) and is shuffled in place by [`Deck::shuffle`] using
/// `SplitMix64::new(seed)`. The resulting slice order is the deal
/// permutation: card `i` is dealt to seat `i % 4` for `i in 0..52`, and each
/// hand is sorted canonically after dealing.
#[must_use]
pub fn shuffled_permutation(seed: u64) -> [Card; PERMUTATION_LEN] {
    let mut deck = Deck::standard();
    let mut rng = SplitMix64::new(seed);
    deck.shuffle(&mut rng);
    let mut permutation = [PLACEHOLDER_CARD; PERMUTATION_LEN];
    permutation.copy_from_slice(deck.cards());
    permutation
}

fn validate_permutation(permutation: &[Card; PERMUTATION_LEN]) -> Result<(), DealError> {
    let mut seen = CardSet::empty();
    for &card in permutation {
        if !seen.insert(card) {
            return Err(DealError::DuplicateCard(card));
        }
    }
    Ok(())
}

fn deck_to_permutation(deck: &Deck) -> Result<[Card; PERMUTATION_LEN], DealError> {
    if deck.len() != PERMUTATION_LEN {
        return Err(DealError::WrongCardCount { count: deck.len() });
    }
    let mut permutation = [PLACEHOLDER_CARD; PERMUTATION_LEN];
    permutation.copy_from_slice(deck.cards());
    validate_permutation(&permutation)?;
    Ok(permutation)
}

fn lowest_score_seat(scores: &[u16; 4]) -> Seat {
    let mut best_seat = Seat::Zero;
    let mut best_score = scores[0];
    for (index, &score) in scores.iter().enumerate().skip(1) {
        if score < best_score {
            best_score = score;
            best_seat = Seat::ALL[index];
        }
    }
    best_seat
}

fn hand_has_non_point(hand: &Hand) -> bool {
    hand.iter().any(|&card| !is_point_card(card))
}

struct Outcome {
    trick_winner: Option<Seat>,
    trick_points: Option<u8>,
    hand_result: Option<HandResult>,
}

impl Outcome {
    const fn none() -> Self {
        Self {
            trick_winner: None,
            trick_points: None,
            hand_result: None,
        }
    }
}

/// A deterministic, allocation-free four-player Hearts match.
///
/// A game tracks cumulative scores across hands and owns the complete state of
/// the current hand. See the crate-level documentation and `docs/HEARTS.md`
/// for the exact rules, deal order, legal move order, and state-hash encoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    config: Config,
    seed: u64,
    hand_number: u32,
    phase: Phase,
    dealer: Seat,
    leader: Option<Seat>,
    current_player: Option<Seat>,
    pass_direction: PassDirection,
    hearts_broken: bool,
    scores: [u16; 4],
    tricks_won: [u8; 4],
    points_taken: [u8; 4],
    hands: [Hand; 4],
    pending_passes: [CardSet; 4],
    pass_submitted: [bool; 4],
    passed_cards: Option<PassedCards>,
    current_trick: Trick,
    trick_history: TrickHistory,
    hand_result: Option<HandResult>,
}

impl Game {
    /// Creates a new match from `config` and immediately deals hand 1 using
    /// `config.seed` and `config.dealer`.
    #[must_use]
    pub fn new(config: Config) -> Self {
        let seed = config.seed;
        let mut game = Self::from_config(config);
        game.deal_seeded(seed);
        game
    }

    /// Creates a new match and immediately deals hand 1 from an explicit
    /// 52-card permutation instead of a seed.
    ///
    /// The permutation must contain each of the 52 cards exactly once in deal
    /// order (card `i` to seat `i % 4`, then each hand sorted). The recorded
    /// hand seed is `config.seed`.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::DuplicateCard`] if a card appears more than once.
    pub fn new_with_permutation(
        config: Config,
        permutation: [Card; PERMUTATION_LEN],
    ) -> Result<Self, DealError> {
        validate_permutation(&permutation)?;
        let mut game = Self::from_config(config);
        game.deal_from_permutation(&permutation);
        Ok(game)
    }

    /// Alias for [`new_with_permutation`](Self::new_with_permutation).
    ///
    /// # Errors
    ///
    /// Returns [`DealError::DuplicateCard`] if a card appears more than once.
    pub fn from_permutation(
        config: Config,
        permutation: [Card; PERMUTATION_LEN],
    ) -> Result<Self, DealError> {
        Self::new_with_permutation(config, permutation)
    }

    /// Creates a new match and immediately deals hand 1 from an explicit
    /// 52-card [`Deck`] in `deck.cards()` order.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::WrongCardCount`] if the deck does not hold 52
    /// cards, or [`DealError::DuplicateCard`] if a card appears more than once.
    pub fn from_deck(config: Config, deck: &Deck) -> Result<Self, DealError> {
        let permutation = deck_to_permutation(deck)?;
        let mut game = Self::from_config(config);
        game.deal_from_permutation(&permutation);
        Ok(game)
    }

    fn from_config(mut config: Config) -> Self {
        if config.winning_score == 0 {
            config.winning_score = 1;
        }
        Self {
            config,
            seed: config.seed,
            hand_number: 0,
            phase: Phase::HandComplete,
            dealer: config.dealer,
            leader: None,
            current_player: None,
            pass_direction: PassDirection::Hold,
            hearts_broken: false,
            scores: [0; 4],
            tricks_won: [0; 4],
            points_taken: [0; 4],
            hands: [Hand::empty(); 4],
            pending_passes: [CardSet::empty(); 4],
            pass_submitted: [false; 4],
            passed_cards: None,
            current_trick: Trick::empty(),
            trick_history: TrickHistory::new(),
            hand_result: None,
        }
    }

    fn pass_direction_for_hand(&self, hand_number: u32) -> PassDirection {
        if !self.config.passing_enabled {
            return PassDirection::Hold;
        }
        let steps = hand_number.saturating_sub(1) % 4;
        let mut direction = self.config.first_pass_direction;
        for _ in 0..steps {
            direction = direction.next();
        }
        direction
    }

    fn deal_seeded(&mut self, seed: u64) {
        self.seed = seed;
        let permutation = shuffled_permutation(seed);
        self.deal_from_permutation(&permutation);
    }

    fn deal_from_permutation(&mut self, permutation: &[Card; PERMUTATION_LEN]) {
        self.hand_number = self.hand_number.saturating_add(1);
        self.pass_direction = self.pass_direction_for_hand(self.hand_number);
        self.hearts_broken = false;
        self.tricks_won = [0; 4];
        self.points_taken = [0; 4];
        self.hands = [Hand::empty(); 4];
        for (index, &card) in permutation.iter().enumerate() {
            self.hands[index % 4].insert_sorted(card);
        }
        self.pending_passes = [CardSet::empty(); 4];
        self.pass_submitted = [false; 4];
        self.passed_cards = None;
        self.current_trick = Trick::empty();
        self.trick_history = TrickHistory::new();
        self.hand_result = None;
        let leader = self.dealer.next();
        self.leader = Some(leader);
        self.current_player = Some(leader);
        self.phase = if self.pass_direction == PassDirection::Hold {
            Phase::Playing
        } else {
            Phase::Passing
        };
    }

    /// Rotates the dealer clockwise and deals the next hand from `seed`.
    ///
    /// Scores persist; the new hand resets all per-hand state and replaces
    /// [`hand_result`](Self::hand_result) with `None`.
    ///
    /// # Errors
    ///
    /// Returns [`IllegalMove::MatchOver`] when the match is already over, and
    /// [`IllegalMove::HandInProgress`] while the current hand is incomplete.
    pub fn start_next_hand(&mut self, seed: u64) -> Result<(), IllegalMove> {
        if self.is_match_over() {
            return Err(IllegalMove::MatchOver);
        }
        if self.phase != Phase::HandComplete {
            return Err(IllegalMove::HandInProgress);
        }
        self.dealer = self.dealer.next();
        self.deal_seeded(seed);
        Ok(())
    }

    /// Rotates the dealer clockwise and deals the next hand from an explicit
    /// 52-card permutation.
    ///
    /// The recorded hand seed is left unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is already over,
    /// [`DealError::HandInProgress`] while the current hand is incomplete, or
    /// [`DealError::DuplicateCard`] when the permutation is invalid.
    pub fn start_next_hand_with_permutation(
        &mut self,
        permutation: [Card; PERMUTATION_LEN],
    ) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        if self.phase != Phase::HandComplete {
            return Err(DealError::HandInProgress);
        }
        validate_permutation(&permutation)?;
        self.dealer = self.dealer.next();
        self.deal_from_permutation(&permutation);
        Ok(())
    }

    /// Re-deals the current hand at the current dealer from an explicit
    /// 52-card permutation without rotating the dealer.
    ///
    /// This is an explicit entry point for conformance tests and scripted
    /// setups. It increments the hand number (advancing the pass rotation),
    /// preserves cumulative scores, and leaves the recorded hand seed
    /// unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is already over, or
    /// [`DealError::DuplicateCard`] when the permutation is invalid. State is
    /// unchanged on error.
    pub fn deal_with_permutation(
        &mut self,
        permutation: [Card; PERMUTATION_LEN],
    ) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        validate_permutation(&permutation)?;
        self.deal_from_permutation(&permutation);
        Ok(())
    }

    /// Re-deals the current hand at the current dealer from an explicit
    /// 52-card [`Deck`] in `deck.cards()` order.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is already over,
    /// [`DealError::WrongCardCount`] if the deck does not hold 52 cards, or
    /// [`DealError::DuplicateCard`] if a card appears more than once. State is
    /// unchanged on error.
    pub fn deal_with_deck(&mut self, deck: &Deck) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        let permutation = deck_to_permutation(deck)?;
        self.deal_from_permutation(&permutation);
        Ok(())
    }

    /// Returns the immutable normalized configuration used to create this
    /// match.
    #[must_use]
    pub const fn config(&self) -> Config {
        self.config
    }

    /// Returns the seed recorded for the current hand.
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.seed
    }

    /// Returns the one-based hand number within the match.
    #[must_use]
    pub const fn hand_number(&self) -> u32 {
        self.hand_number
    }

    /// Returns the current hand phase.
    #[must_use]
    pub const fn phase(&self) -> Phase {
        self.phase
    }

    /// Returns the current dealer seat.
    #[must_use]
    pub const fn dealer(&self) -> Seat {
        self.dealer
    }

    /// Returns the current (or most recent) trick leader seat.
    #[must_use]
    pub const fn leader(&self) -> Option<Seat> {
        self.leader
    }

    /// Returns the active seat, or `None` when the hand is complete.
    #[must_use]
    pub const fn current_player(&self) -> Option<Seat> {
        self.current_player
    }

    /// Returns the resolved pass direction for the current hand.
    ///
    /// This is [`PassDirection::Hold`] when passing is disabled or the hand's
    /// rotation position is Hold.
    #[must_use]
    pub const fn pass_direction(&self) -> PassDirection {
        self.pass_direction
    }

    /// Returns `true` once any heart has been played in the current hand.
    #[must_use]
    pub const fn hearts_broken(&self) -> bool {
        self.hearts_broken
    }

    /// Returns cumulative match scores indexed by seat.
    #[must_use]
    pub const fn scores(&self) -> [u16; 4] {
        self.scores
    }

    /// Returns the cumulative score for one seat.
    #[must_use]
    pub const fn score(&self, seat: Seat) -> u16 {
        self.scores[seat.index() as usize]
    }

    /// Returns tricks won in the current hand indexed by seat.
    #[must_use]
    pub const fn tricks_won(&self) -> [u8; 4] {
        self.tricks_won
    }

    /// Returns tricks won in the current hand by one seat.
    #[must_use]
    pub const fn tricks_won_by(&self, seat: Seat) -> u8 {
        self.tricks_won[seat.index() as usize]
    }

    /// Returns penalty points taken in the current hand indexed by seat.
    #[must_use]
    pub const fn points_taken(&self) -> [u8; 4] {
        self.points_taken
    }

    /// Returns penalty points taken in the current hand by one seat.
    #[must_use]
    pub const fn points_taken_by(&self, seat: Seat) -> u8 {
        self.points_taken[seat.index() as usize]
    }

    /// Returns all four hands in seat order.
    #[must_use]
    pub const fn hands(&self) -> &[Hand; 4] {
        &self.hands
    }

    /// Returns one seat's hand.
    #[must_use]
    pub const fn hand(&self, seat: Seat) -> &Hand {
        &self.hands[seat.index() as usize]
    }

    /// Returns which seats have submitted their pass for the current hand.
    ///
    /// During a completed passing phase all four flags are `true`; for a Hold
    /// hand they remain `false`.
    #[must_use]
    pub const fn pass_submitted(&self) -> [bool; 4] {
        self.pass_submitted
    }

    /// Returns the full-state pending pass selection for `seat`, if it has
    /// submitted one during the current passing phase.
    ///
    /// This is an omniscient full-state accessor for tests and tooling; use
    /// [`masked_view`](Self::masked_view) to avoid exposing other seats'
    /// selections. The three cards are sorted canonically.
    #[must_use]
    pub fn pending_pass(&self, seat: Seat) -> Option<[Card; 3]> {
        let index = seat.index() as usize;
        if self.phase != Phase::Passing || !self.pass_submitted[index] {
            return None;
        }
        let mut cards = [PLACEHOLDER_CARD; 3];
        for (slot, card) in cards.iter_mut().zip(self.pending_passes[index].iter()) {
            *slot = card;
        }
        Some(cards)
    }

    /// Returns the completed pass selections for the current hand once all
    /// four seats have submitted and the cards have been transferred.
    #[must_use]
    pub const fn passed_cards(&self) -> Option<PassedCards> {
        self.passed_cards
    }

    /// Returns the trick currently in progress.
    #[must_use]
    pub const fn current_trick(&self) -> &Trick {
        &self.current_trick
    }

    /// Returns the public history of completed tricks in the current hand.
    #[must_use]
    pub const fn trick_history(&self) -> &TrickHistory {
        &self.trick_history
    }

    /// Returns the result of the current (or most recent) hand, once complete.
    #[must_use]
    pub const fn hand_result(&self) -> Option<HandResult> {
        self.hand_result
    }

    /// Returns the winning seat once the match is over.
    ///
    /// The winner is the seat with the lowest cumulative score; ties are
    /// broken by the lowest seat index.
    #[must_use]
    pub fn winner(&self) -> Option<Seat> {
        if self.is_match_over() {
            Some(lowest_score_seat(&self.scores))
        } else {
            None
        }
    }

    /// Returns `true` once the hand is complete and either any score has
    /// reached `winning_score` or the configured `max_hands` limit has been
    /// reached.
    #[must_use]
    pub fn is_match_over(&self) -> bool {
        if self.phase != Phase::HandComplete {
            return false;
        }
        let reached_score = self
            .scores
            .iter()
            .any(|&score| score >= self.config.winning_score);
        let reached_limit = self.config.max_hands != 0 && self.hand_number >= self.config.max_hands;
        reached_score || reached_limit
    }

    /// Returns the legal moves for the active seat in canonical order.
    ///
    /// Ordering:
    ///
    /// - In [`Phase::Passing`], `Action::Pass([a, b, c])` for every 3-card
    ///   combination of the active hand in lexicographic canonical hand order.
    /// - In [`Phase::Playing`], `Action::PlayCard(card)` for each legal card
    ///   in the active seat's sorted hand.
    /// - In [`Phase::HandComplete`] or after the match is over, empty.
    #[must_use]
    pub fn legal_moves(&self) -> MoveList {
        match self.current_player {
            Some(seat) => self.legal_moves_for(seat),
            None => MoveList::new(),
        }
    }

    /// Alias for [`legal_moves`](Self::legal_moves).
    #[must_use]
    pub fn legal_actions(&self) -> MoveList {
        self.legal_moves()
    }

    /// Returns the legal moves for `seat`, or an empty list unless `seat` is
    /// the active player.
    #[must_use]
    pub fn legal_moves_for(&self, seat: Seat) -> MoveList {
        if self.is_match_over() || self.current_player != Some(seat) {
            return MoveList::new();
        }
        let mut moves = MoveList::new();
        match self.phase {
            Phase::Passing => {
                let hand = &self.hands[seat.index() as usize];
                let cards = hand.as_slice();
                for i in 0..cards.len() {
                    for j in (i + 1)..cards.len() {
                        for k in (j + 1)..cards.len() {
                            moves.push(Action::Pass([cards[i], cards[j], cards[k]]));
                        }
                    }
                }
            }
            Phase::Playing => {
                let hand = &self.hands[seat.index() as usize];
                for &card in hand.as_slice() {
                    if self.validate_play(seat, card).is_ok() {
                        moves.push(Action::PlayCard(card));
                    }
                }
            }
            Phase::HandComplete => {}
        }
        moves
    }

    /// Alias for [`legal_moves_for`](Self::legal_moves_for).
    #[must_use]
    pub fn legal_actions_for(&self, seat: Seat) -> MoveList {
        self.legal_moves_for(seat)
    }

    /// Applies `action` on behalf of the active seat.
    ///
    /// # Errors
    ///
    /// Returns a precise [`IllegalMove`] without mutating state if the action
    /// is not legal in the current state.
    pub fn apply(&mut self, action: Action) -> Result<Event, IllegalMove> {
        if self.is_match_over() {
            return Err(IllegalMove::MatchOver);
        }
        if self.phase == Phase::HandComplete {
            return Err(IllegalMove::HandComplete);
        }
        let Some(seat) = self.current_player else {
            return Err(IllegalMove::NoCurrentPlayer { phase: self.phase });
        };
        self.apply_for_current(seat, action)
    }

    /// Applies `action` on behalf of `seat`, rejecting the move if `seat` is
    /// not the active player.
    ///
    /// # Errors
    ///
    /// Returns a precise [`IllegalMove`] without mutating state if `seat` is
    /// not active or the action is not legal.
    pub fn apply_as(&mut self, seat: Seat, action: Action) -> Result<Event, IllegalMove> {
        if self.is_match_over() {
            return Err(IllegalMove::MatchOver);
        }
        if self.phase == Phase::HandComplete {
            return Err(IllegalMove::HandComplete);
        }
        let Some(current) = self.current_player else {
            return Err(IllegalMove::NoCurrentPlayer { phase: self.phase });
        };
        if seat != current {
            return Err(IllegalMove::NotYourTurn {
                expected: current,
                actual: seat,
            });
        }
        self.apply_for_current(seat, action)
    }

    fn apply_for_current(&mut self, actor: Seat, action: Action) -> Result<Event, IllegalMove> {
        let phase_before = self.phase;
        let outcome = match phase_before {
            Phase::Passing => match action {
                Action::Pass(cards) => self.pass_cards(actor, cards)?,
                other => {
                    return Err(IllegalMove::ActionNotAllowed {
                        phase: phase_before,
                        action: other,
                    });
                }
            },
            Phase::Playing => match action {
                Action::PlayCard(card) => self.play_card(actor, card)?,
                other => {
                    return Err(IllegalMove::ActionNotAllowed {
                        phase: phase_before,
                        action: other,
                    });
                }
            },
            Phase::HandComplete => return Err(IllegalMove::HandComplete),
        };

        Ok(Event {
            actor,
            action,
            phase_before,
            phase_after: self.phase,
            trick_winner: outcome.trick_winner,
            trick_points: outcome.trick_points,
            hand_result: outcome.hand_result,
            match_over: self.is_match_over(),
            winner: self.winner(),
        })
    }

    fn pass_cards(&mut self, actor: Seat, cards: [Card; 3]) -> Result<Outcome, IllegalMove> {
        let actor_index = actor.index() as usize;
        let mut seen = CardSet::empty();
        for &card in &cards {
            if !seen.insert(card) {
                return Err(IllegalMove::DuplicatePassCard { seat: actor, card });
            }
        }
        for &card in &cards {
            if !self.hands[actor_index].contains(card) {
                return Err(IllegalMove::CardNotInHand { seat: actor, card });
            }
        }

        let mut sorted = cards;
        sorted.sort_unstable();
        let mut set = CardSet::empty();
        for card in sorted {
            set.insert(card);
        }
        self.pending_passes[actor_index] = set;
        self.pass_submitted[actor_index] = true;

        if self.pass_submitted.iter().all(|&submitted| submitted) {
            let mut by_seat = [[PLACEHOLDER_CARD; 3]; 4];
            for seat in Seat::ALL {
                let index = seat.index() as usize;
                for (slot, card) in by_seat[index]
                    .iter_mut()
                    .zip(self.pending_passes[index].iter())
                {
                    *slot = card;
                }
            }
            let passed = PassedCards { by_seat };

            for seat in Seat::ALL {
                let index = seat.index() as usize;
                for &card in &passed.by_seat[index] {
                    self.hands[index].remove(card);
                }
            }
            for seat in Seat::ALL {
                let index = seat.index() as usize;
                if let Some(recipient) = self.pass_direction.recipient(seat) {
                    let recipient_index = recipient.index() as usize;
                    for &card in &passed.by_seat[index] {
                        self.hands[recipient_index].insert_sorted(card);
                    }
                }
            }

            self.passed_cards = Some(passed);
            self.pending_passes = [CardSet::empty(); 4];
            let leader = self.leader.unwrap_or_else(|| self.dealer.next());
            self.leader = Some(leader);
            self.current_player = Some(leader);
            self.phase = Phase::Playing;
        } else {
            self.current_player = Some(actor.next());
        }

        Ok(Outcome::none())
    }

    fn validate_play(&self, actor: Seat, card: Card) -> Result<(), IllegalMove> {
        let hand = &self.hands[actor.index() as usize];
        let first_trick = self.trick_history.is_empty();

        if let Some(leading) = self.current_trick.first() {
            let led_suit = leading.card.suit();
            let has_led_suit = hand.iter().any(|&held| held.suit() == led_suit);
            if has_led_suit {
                if card.suit() != led_suit {
                    return Err(IllegalMove::MustFollowSuit {
                        seat: actor,
                        card,
                        led_suit,
                    });
                }
                return Ok(());
            }
            if first_trick && is_point_card(card) && hand_has_non_point(hand) {
                return Err(IllegalMove::FirstTrickPointCard { seat: actor, card });
            }
            return Ok(());
        }

        if card.suit() == Suit::Hearts && !self.hearts_broken {
            let has_non_heart = hand.iter().any(|&held| held.suit() != Suit::Hearts);
            if has_non_heart {
                return Err(IllegalMove::HeartsNotBroken { seat: actor, card });
            }
        }
        if first_trick && is_point_card(card) && hand_has_non_point(hand) {
            return Err(IllegalMove::FirstTrickPointCard { seat: actor, card });
        }
        Ok(())
    }

    fn play_card(&mut self, actor: Seat, card: Card) -> Result<Outcome, IllegalMove> {
        let actor_index = actor.index() as usize;
        if !self.hands[actor_index].contains(card) {
            return Err(IllegalMove::CardNotInHand { seat: actor, card });
        }
        self.validate_play(actor, card)?;

        self.hands[actor_index].remove(card);
        self.current_trick.push(TrickPlay {
            player: actor,
            card,
        });
        if card.suit() == Suit::Hearts {
            self.hearts_broken = true;
        }

        if self.current_trick.len() < 4 {
            self.current_player = Some(actor.next());
            return Ok(Outcome::none());
        }

        let trick = self.current_trick;
        let plays = trick.as_slice();
        let led_suit = plays[0].card.suit();
        let mut winning_play = plays[0];
        for &play in &plays[1..] {
            if play.card.suit() == led_suit && play.card.rank() > winning_play.card.rank() {
                winning_play = play;
            }
        }
        let winner = winning_play.player;

        let mut points: u8 = 0;
        for &play in plays {
            points = points.saturating_add(points_for_card(play.card));
        }
        let winner_index = winner.index() as usize;
        self.tricks_won[winner_index] = self.tricks_won[winner_index].saturating_add(1);
        self.points_taken[winner_index] = self.points_taken[winner_index].saturating_add(points);

        let leader = self.leader.unwrap_or(plays[0].player);
        self.trick_history.push(TrickRecord {
            leader,
            winner,
            led_suit,
            points,
            plays: [plays[0], plays[1], plays[2], plays[3]],
        });
        self.current_trick = Trick::empty();
        self.leader = Some(winner);

        let mut outcome = Outcome {
            trick_winner: Some(winner),
            trick_points: Some(points),
            hand_result: None,
        };

        if self.trick_history.len() == MAX_TRICKS {
            self.phase = Phase::HandComplete;
            self.current_player = None;
            let result = self.score_hand();
            self.hand_result = Some(result);
            outcome.hand_result = Some(result);
        } else {
            self.current_player = Some(winner);
        }

        Ok(outcome)
    }

    fn score_hand(&mut self) -> HandResult {
        let shooter = Seat::ALL
            .into_iter()
            .find(|&seat| self.points_taken[seat.index() as usize] == TOTAL_HAND_POINTS);
        let mut deltas = [0u16; 4];
        match shooter {
            Some(shooter_seat) => match self.config.moon_rule {
                MoonRule::AddToOpponents => {
                    for seat in Seat::ALL {
                        if seat != shooter_seat {
                            deltas[seat.index() as usize] = u16::from(TOTAL_HAND_POINTS);
                        }
                    }
                }
                MoonRule::AddToShooter => {
                    deltas[shooter_seat.index() as usize] = u16::from(TOTAL_HAND_POINTS);
                }
            },
            None => {
                for seat in Seat::ALL {
                    let index = seat.index() as usize;
                    deltas[index] = u16::from(self.points_taken[index]);
                }
            }
        }

        for (score, delta) in self.scores.iter_mut().zip(deltas) {
            *score = score.saturating_add(delta);
        }
        let match_over = self.is_match_over();
        let winner = if match_over { self.winner() } else { None };
        HandResult {
            hand_number: self.hand_number,
            points_taken: self.points_taken,
            score_deltas: deltas,
            shooter,
            scores: self.scores,
            match_over,
            winner,
        }
    }

    /// Builds a redacted view of the game from `viewer`'s perspective.
    ///
    /// The view exposes the viewer's own hand, public state and histories,
    /// pass-submitted flags, the viewer's own pending pass while passing, and
    /// the viewer's legal moves. Other hands are present only as counts, other
    /// seats' pending pass selections are never included, and no seed or RNG
    /// state is present.
    #[must_use]
    pub fn masked_view(&self, viewer: Seat) -> MaskedView {
        MaskedView::build(self, viewer)
    }

    /// Returns a deterministic 64-bit FNV-1a hash of the complete canonical
    /// game state.
    ///
    /// The encoding includes the domain tag `ldlt-hearts:state:v1`, all
    /// configuration fields, the current hand seed, hand number, phase,
    /// dealer, leader, active player, pass direction, hearts-broken flag,
    /// scores, tricks won, points taken, every hand, pending pass submissions
    /// and selections, completed pass selections, current trick, trick
    /// history, hand result, match winner, and match-over flag. Integers are
    /// encoded little-endian; only live values are hashed.
    #[must_use]
    pub fn state_hash(&self) -> u64 {
        game_state_hash(self)
    }
}
