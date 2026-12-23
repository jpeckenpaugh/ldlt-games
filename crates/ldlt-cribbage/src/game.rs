//! The Cribbage hand and match state machine.

use ldlt_cards::{Card, CardSet, Deck};
use ldlt_rng::SplitMix64;

use crate::hash::game_state_hash;
use crate::rules::{
    card_value, is_heels, run_rank_index, Action, DealError, IllegalMove, Phase, Seat, ShowStage,
    DECK_LEN, STARTER_INDEX,
};
use crate::scoring::{score_crib, score_hand, HandScore};
use crate::state::{
    Config, Event, Hand, HandResult, MoveList, PegPlay, PeggingHistory, PLACEHOLDER_CARD,
};
use crate::view::MaskedView;

/// Builds the deterministic 52-card deck order for `seed`.
///
/// The standard deck starts in ascending canonical card order as produced by
/// [`Deck::standard`] and is shuffled in place by [`Deck::shuffle`] using
/// `SplitMix64::new(seed)`. The resulting slice order is the deal permutation:
///
/// - indices `0..12` are dealt one at a time starting with the non-dealer
///   (even indices to the non-dealer, odd indices to the dealer), and each
///   six-card hand is sorted canonically,
/// - index `12` is the starter (cut) card, turned up after both discards,
/// - indices `13..52` are unused by this engine.
#[must_use]
pub fn shuffled_permutation(seed: u64) -> [Card; DECK_LEN] {
    let mut deck = Deck::standard();
    let mut rng = SplitMix64::new(seed);
    deck.shuffle(&mut rng);
    let mut permutation = [PLACEHOLDER_CARD; DECK_LEN];
    permutation.copy_from_slice(deck.cards());
    permutation
}

fn validate_permutation(permutation: &[Card; DECK_LEN]) -> Result<(), DealError> {
    let mut seen = CardSet::empty();
    for &card in permutation {
        if !seen.insert(card) {
            return Err(DealError::DuplicateCard(card));
        }
    }
    Ok(())
}

fn score_held(hand: &Hand, starter: Card, crib: bool) -> HandScore {
    let mut cards = [starter; 5];
    for (slot, &card) in cards[..4].iter_mut().zip(hand.as_slice().iter()) {
        *slot = card;
    }
    cards[4] = starter;
    if crib {
        score_crib(&cards)
    } else {
        score_hand(&cards)
    }
}

fn pair_points(round: &[PegPlay]) -> u8 {
    let Some(last) = round.last() else {
        return 0;
    };
    let rank = last.card.rank();
    let mut count = 0u8;
    for play in round.iter().rev() {
        if play.card.rank() == rank {
            count += 1;
        } else {
            break;
        }
    }
    if count >= 2 {
        count * (count - 1)
    } else {
        0
    }
}

fn is_run_suffix(tail: &[PegPlay]) -> bool {
    let mut seen = [false; 13];
    let mut min = 13u8;
    let mut max = 0u8;
    for play in tail {
        let rank = run_rank_index(play.card);
        if seen[rank as usize] {
            return false;
        }
        seen[rank as usize] = true;
        if rank < min {
            min = rank;
        }
        if rank > max {
            max = rank;
        }
    }
    max - min + 1 == tail.len() as u8
}

fn run_points(round: &[PegPlay]) -> u8 {
    let len = round.len();
    if len < 3 {
        return 0;
    }
    for length in (3..=len).rev() {
        let tail = &round[len - length..];
        if is_run_suffix(tail) {
            return length as u8;
        }
    }
    0
}

struct Outcome {
    points: [u8; 2],
    revealed_starter: Option<Card>,
    counted_stage: Option<ShowStage>,
    hand_result: Option<HandResult>,
}

impl Outcome {
    const fn none() -> Self {
        Self {
            points: [0, 0],
            revealed_starter: None,
            counted_stage: None,
            hand_result: None,
        }
    }
}

/// A deterministic, allocation-free two-player standard Cribbage match.
///
/// A game tracks scores across hands and owns the state of the current hand.
/// See the crate-level documentation for the rules summary and
/// [`docs/CRIBBAGE.md`](https://docs.rs/ldlt-cribbage) for the exact state
/// machine and hash encoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    config: Config,
    seed: u64,
    hand_number: u32,
    phase: Phase,
    show_stage: Option<ShowStage>,
    dealer: Seat,
    current_player: Option<Seat>,
    scores: [u16; 2],
    hands: [Hand; 2],
    kept_hands: [Hand; 2],
    discarded: [bool; 2],
    crib: Hand,
    starter: Card,
    running_count: u8,
    round_start: u8,
    round_last_player: Option<Seat>,
    go_said: [bool; 2],
    pegging: PeggingHistory,
    hand_result: Option<HandResult>,
}

impl Game {
    /// Creates a new match from `config` and immediately deals hand 1 using
    /// `config.seed` and `config.first_dealer`.
    ///
    /// `winning_score` values of zero are normalized to one.
    #[must_use]
    pub fn new(config: Config) -> Self {
        let mut config = config;
        if config.winning_score == 0 {
            config.winning_score = 1;
        }
        let seed = config.seed;
        let mut game = Self::from_config(config);
        game.deal_seeded(seed);
        game
    }

    /// Creates a new match and immediately deals hand 1 from an explicit
    /// 52-card permutation instead of a seed.
    ///
    /// `permutation` must contain every standard card exactly once in deal
    /// order (see [`shuffled_permutation`]). The recorded hand seed is
    /// `config.seed`.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::DuplicateCard`] if any card appears twice.
    pub fn new_with_permutation(
        config: Config,
        permutation: [Card; DECK_LEN],
    ) -> Result<Self, DealError> {
        validate_permutation(&permutation)?;
        let mut config = config;
        if config.winning_score == 0 {
            config.winning_score = 1;
        }
        let mut game = Self::from_config(config);
        game.deal_from_permutation(&permutation);
        Ok(game)
    }

    /// Alias for [`new_with_permutation`](Self::new_with_permutation).
    ///
    /// # Errors
    ///
    /// Returns [`DealError::DuplicateCard`] if any card appears twice.
    pub fn from_permutation(
        config: Config,
        permutation: [Card; DECK_LEN],
    ) -> Result<Self, DealError> {
        Self::new_with_permutation(config, permutation)
    }

    /// Creates a new match and deals hand 1 from the order of `deck`.
    ///
    /// The first card of the deck is index 0 of the deal permutation.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::WrongDeckSize`] when `deck` does not hold exactly
    /// 52 cards, or [`DealError::DuplicateCard`] if any card appears twice.
    pub fn from_deck(config: Config, deck: &Deck) -> Result<Self, DealError> {
        if deck.len() != DECK_LEN {
            return Err(DealError::WrongDeckSize { count: deck.len() });
        }
        let mut permutation = [PLACEHOLDER_CARD; DECK_LEN];
        permutation.copy_from_slice(deck.cards());
        Self::new_with_permutation(config, permutation)
    }

    fn from_config(config: Config) -> Self {
        Self {
            config,
            seed: config.seed,
            hand_number: 0,
            phase: Phase::HandComplete,
            show_stage: None,
            dealer: config.first_dealer,
            current_player: None,
            scores: [0, 0],
            hands: [Hand::empty(); 2],
            kept_hands: [Hand::empty(); 2],
            discarded: [false, false],
            crib: Hand::empty(),
            starter: PLACEHOLDER_CARD,
            running_count: 0,
            round_start: 0,
            round_last_player: None,
            go_said: [false, false],
            pegging: PeggingHistory::new(),
            hand_result: None,
        }
    }

    fn deal_seeded(&mut self, seed: u64) {
        self.seed = seed;
        let permutation = shuffled_permutation(seed);
        self.deal_from_permutation(&permutation);
    }

    fn deal_from_permutation(&mut self, permutation: &[Card; DECK_LEN]) {
        let non_dealer = self.dealer.other();
        self.phase = Phase::Discard;
        self.show_stage = None;
        self.current_player = Some(non_dealer);
        self.hands = [Hand::empty(); 2];
        self.kept_hands = [Hand::empty(); 2];
        self.discarded = [false, false];
        self.crib = Hand::empty();
        self.starter = permutation[STARTER_INDEX];
        self.running_count = 0;
        self.round_start = 0;
        self.round_last_player = None;
        self.go_said = [false, false];
        self.pegging = PeggingHistory::new();
        self.hand_result = None;

        for (index, &card) in permutation[..STARTER_INDEX].iter().enumerate() {
            let seat = if index % 2 == 0 {
                non_dealer
            } else {
                self.dealer
            };
            self.hands[seat.index() as usize].insert_sorted(card);
        }
        self.hand_number = self.hand_number.saturating_add(1);
    }

    /// Rotates the dealer, completes the hand state, and deals the next hand
    /// from `seed`.
    ///
    /// Scores persist. The new hand resets all per-hand state and replaces
    /// [`hand_result`](Self::hand_result) with `None`.
    ///
    /// # Errors
    ///
    /// Returns [`IllegalMove::MatchOver`] when the match is already over, or
    /// [`IllegalMove::HandInProgress`] when the current hand is not complete.
    /// State is unchanged on error.
    pub fn start_next_hand(&mut self, seed: u64) -> Result<(), IllegalMove> {
        if self.is_match_over() {
            return Err(IllegalMove::MatchOver);
        }
        if self.phase != Phase::HandComplete {
            return Err(IllegalMove::HandInProgress { phase: self.phase });
        }
        self.dealer = self.dealer.other();
        self.deal_seeded(seed);
        Ok(())
    }

    /// Rotates the dealer and deals the next hand from an explicit 52-card
    /// permutation.
    ///
    /// The recorded hand seed is left unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is over,
    /// [`DealError::HandInProgress`] when the current hand is not complete, or
    /// [`DealError::DuplicateCard`] for an invalid permutation. State is
    /// unchanged on error.
    pub fn start_next_hand_with_permutation(
        &mut self,
        permutation: [Card; DECK_LEN],
    ) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        if self.phase != Phase::HandComplete {
            return Err(DealError::HandInProgress { phase: self.phase });
        }
        validate_permutation(&permutation)?;
        self.dealer = self.dealer.other();
        self.deal_from_permutation(&permutation);
        Ok(())
    }

    /// Re-deals the current hand at the current dealer from an explicit
    /// 52-card permutation without rotating the dealer or changing scores.
    ///
    /// This is an explicit entry point for conformance tests and scripted
    /// setups. The recorded hand seed is left unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is over, or
    /// [`DealError::DuplicateCard`] for an invalid permutation. State is
    /// unchanged on error.
    pub fn deal_with_permutation(
        &mut self,
        permutation: [Card; DECK_LEN],
    ) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        validate_permutation(&permutation)?;
        self.deal_from_permutation(&permutation);
        Ok(())
    }

    /// Returns the normalized configuration used to create this match.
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

    /// Returns the show stage being counted, or `None` outside
    /// [`Phase::Show`].
    #[must_use]
    pub const fn show_stage(&self) -> Option<ShowStage> {
        self.show_stage
    }

    /// Returns the current dealer seat.
    #[must_use]
    pub const fn dealer(&self) -> Seat {
        self.dealer
    }

    /// Returns the non-dealer seat for the current hand.
    #[must_use]
    pub const fn non_dealer(&self) -> Seat {
        self.dealer.other()
    }

    /// Returns the active seat, or `None` when the hand is complete.
    ///
    /// During [`Phase::Show`], the active seat is the owner of the hand or
    /// crib being counted next: the non-dealer for the non-dealer hand, then
    /// the dealer for the dealer hand and the crib.
    #[must_use]
    pub const fn current_player(&self) -> Option<Seat> {
        self.current_player
    }

    /// Returns the two match scores indexed by seat.
    #[must_use]
    pub const fn scores(&self) -> [u16; 2] {
        self.scores
    }

    /// Returns one seat's match score.
    #[must_use]
    pub const fn score(&self, seat: Seat) -> u16 {
        self.scores[seat.index() as usize]
    }

    /// Returns the winning seat once a score has reached the winning score.
    #[must_use]
    pub fn winner(&self) -> Option<Seat> {
        if self.scores[0] >= self.config.winning_score {
            Some(Seat::Zero)
        } else if self.scores[1] >= self.config.winning_score {
            Some(Seat::One)
        } else {
            None
        }
    }

    /// Returns `true` when the match is over.
    #[must_use]
    pub fn is_match_over(&self) -> bool {
        self.winner().is_some()
    }

    /// Returns both current hands in seat order.
    ///
    /// Hands start at six cards, shrink to four after each discard, and shrink
    /// to zero as cards are played during pegging. Use
    /// [`kept_hand`](Self::kept_hand) for the four-card hands counted in the
    /// show.
    #[must_use]
    pub fn hands(&self) -> &[Hand; 2] {
        &self.hands
    }

    /// Returns one seat's current hand.
    #[must_use]
    pub fn hand(&self, seat: Seat) -> &Hand {
        &self.hands[seat.index() as usize]
    }

    /// Returns both four-card kept hands in seat order.
    ///
    /// A seat's kept hand is populated when that seat discards two cards and
    /// is retained through pegging and the show.
    #[must_use]
    pub fn kept_hands(&self) -> &[Hand; 2] {
        &self.kept_hands
    }

    /// Returns one seat's four-card kept hand (empty before that seat
    /// discards).
    #[must_use]
    pub fn kept_hand(&self, seat: Seat) -> &Hand {
        &self.kept_hands[seat.index() as usize]
    }

    /// Returns the dealer's crib, sorted canonically.
    ///
    /// The crib holds zero to four cards as discards are made and retains all
    /// four cards through pegging and the show.
    #[must_use]
    pub const fn crib(&self) -> &Hand {
        &self.crib
    }

    /// Returns the seat that owns the crib (the current dealer).
    #[must_use]
    pub const fn crib_owner(&self) -> Seat {
        self.dealer
    }

    /// Returns the starter card once it has been turned up, or `None` during
    /// discards.
    #[must_use]
    pub const fn starter(&self) -> Option<Card> {
        if matches!(self.phase, Phase::Discard) {
            None
        } else {
            Some(self.starter)
        }
    }

    /// Returns the current running count during pegging (0 through 31).
    #[must_use]
    pub const fn running_count(&self) -> u8 {
        self.running_count
    }

    /// Returns the public pegging sequence in chronological order.
    #[must_use]
    pub fn pegging_sequence(&self) -> &[PegPlay] {
        self.pegging.as_slice()
    }

    /// Returns the public pegging history.
    #[must_use]
    pub const fn pegging_history(&self) -> &PeggingHistory {
        &self.pegging
    }

    /// Returns `true` if `seat` has said "go" in the current count.
    #[must_use]
    pub const fn has_said_go(&self, seat: Seat) -> bool {
        self.go_said[seat.index() as usize]
    }

    /// Returns the last seat to play a card in the current count, if any.
    #[must_use]
    pub const fn round_last_player(&self) -> Option<Seat> {
        self.round_last_player
    }

    /// Returns the result of the current (or most recent) hand, once complete.
    #[must_use]
    pub const fn hand_result(&self) -> Option<HandResult> {
        self.hand_result
    }

    pub(crate) const fn raw_starter(&self) -> Card {
        self.starter
    }

    pub(crate) const fn round_start(&self) -> u8 {
        self.round_start
    }

    pub(crate) const fn go_flags(&self) -> [bool; 2] {
        self.go_said
    }

    pub(crate) const fn discarded_flags(&self) -> [bool; 2] {
        self.discarded
    }

    /// Returns the legal actions for the active seat in canonical order.
    ///
    /// Ordering:
    ///
    /// - In [`Phase::Discard`], `Discard(a, b)` for every unordered pair of
    ///   cards in the active seat's sorted six-card hand, iterating the first
    ///   card in sorted order and then the second card after it.
    /// - In [`Phase::Pegging`], `PlayCard(card)` for every card in the active
    ///   seat's sorted hand that keeps the count at or below 31; if no card
    ///   can be played, the list is `[Go]`.
    /// - In [`Phase::Show`], `CountNext`.
    /// - In [`Phase::HandComplete`], the list is empty.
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
        let hand = &self.hands[seat.index() as usize];
        match self.phase {
            Phase::Discard => {
                let cards = hand.as_slice();
                for first in 0..cards.len() {
                    for second in first + 1..cards.len() {
                        moves.push(Action::Discard(cards[first], cards[second]));
                    }
                }
            }
            Phase::Pegging => {
                let mut any = false;
                for &card in hand.as_slice() {
                    if self.running_count + card_value(card) <= 31 {
                        moves.push(Action::PlayCard(card));
                        any = true;
                    }
                }
                if !any {
                    moves.push(Action::Go);
                }
            }
            Phase::Show => moves.push(Action::CountNext),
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
            Phase::Discard => match action {
                Action::Discard(first, second) => self.discard(actor, first, second)?,
                other => {
                    return Err(IllegalMove::ActionNotAllowed {
                        phase: phase_before,
                        action: other,
                    });
                }
            },
            Phase::Pegging => match action {
                Action::PlayCard(card) => self.play_card(actor, card)?,
                Action::Go => self.go(actor)?,
                other => {
                    return Err(IllegalMove::ActionNotAllowed {
                        phase: phase_before,
                        action: other,
                    });
                }
            },
            Phase::Show => match action {
                Action::CountNext => self.count_next(actor)?,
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
            points: outcome.points,
            revealed_starter: outcome.revealed_starter,
            counted_stage: outcome.counted_stage,
            hand_result: outcome.hand_result,
            match_over: self.is_match_over(),
        })
    }

    fn discard(&mut self, actor: Seat, first: Card, second: Card) -> Result<Outcome, IllegalMove> {
        let actor_idx = actor.index() as usize;
        if first == second {
            return Err(IllegalMove::CannotDiscardSameCard {
                seat: actor,
                card: first,
            });
        }
        if !self.hands[actor_idx].contains(first) {
            return Err(IllegalMove::CardNotInHand {
                seat: actor,
                card: first,
            });
        }
        if !self.hands[actor_idx].contains(second) {
            return Err(IllegalMove::CardNotInHand {
                seat: actor,
                card: second,
            });
        }

        self.hands[actor_idx].remove(first);
        self.hands[actor_idx].remove(second);
        self.crib.insert_sorted(first);
        self.crib.insert_sorted(second);
        self.discarded[actor_idx] = true;
        self.kept_hands[actor_idx] = self.hands[actor_idx];

        let other = actor.other();
        if !self.discarded[other.index() as usize] {
            self.current_player = Some(other);
            return Ok(Outcome::none());
        }

        let starter = self.starter;
        self.phase = Phase::Pegging;
        self.current_player = Some(self.dealer.other());
        let mut points = [0u8; 2];
        if is_heels(starter) {
            let dealer_idx = self.dealer.index() as usize;
            self.scores[dealer_idx] = self.scores[dealer_idx].saturating_add(2);
            points[dealer_idx] = 2;
            if self.winner().is_some() {
                let mut outcome = self.finish_hand_now(0, points);
                outcome.revealed_starter = Some(starter);
                return Ok(outcome);
            }
        }
        Ok(Outcome {
            points,
            revealed_starter: Some(starter),
            counted_stage: None,
            hand_result: None,
        })
    }

    fn play_card(&mut self, actor: Seat, card: Card) -> Result<Outcome, IllegalMove> {
        let actor_idx = actor.index() as usize;
        if !self.hands[actor_idx].contains(card) {
            return Err(IllegalMove::CardNotInHand { seat: actor, card });
        }
        let value = card_value(card);
        if self.running_count + value > 31 {
            return Err(IllegalMove::ExceedsThirtyOne {
                card,
                count: self.running_count,
            });
        }

        let other = actor.other();
        let other_idx = other.index() as usize;
        self.hands[actor_idx].remove(card);
        self.running_count += value;
        self.round_last_player = Some(actor);
        self.pegging.push(PegPlay {
            player: actor,
            card,
            count: self.running_count,
            fifteen: false,
            thirty_one: false,
            pairs: 0,
            runs: 0,
            last_card: 0,
            points: 0,
        });

        let round_start = self.round_start as usize;
        let round = &self.pegging.as_slice()[round_start..];
        let pairs = pair_points(round);
        let runs = run_points(round);
        let fifteen = self.running_count == 15;
        let thirty_one = self.running_count == 31;
        let actor_has_cards = !self.hands[actor_idx].is_empty();
        let other_has_cards = !self.hands[other_idx].is_empty();
        let both_empty = !actor_has_cards && !other_has_cards;
        let other_said_go = self.go_said[other_idx];
        let count_ends = thirty_one || both_empty || (other_said_go && !actor_has_cards);
        let last_card = u8::from(!thirty_one && count_ends);
        let points = u8::from(fifteen) * 2 + u8::from(thirty_one) * 2 + pairs + runs + last_card;
        if let Some(record) = self.pegging.last_mut() {
            record.fifteen = fifteen;
            record.thirty_one = thirty_one;
            record.pairs = pairs;
            record.runs = runs;
            record.last_card = last_card;
            record.points = points;
        }

        let mut event_points = [0u8; 2];
        self.scores[actor_idx] = self.scores[actor_idx].saturating_add(u16::from(points));
        event_points[actor_idx] = points;

        if self.winner().is_some() {
            return Ok(self.finish_hand_now(0, event_points));
        }

        if count_ends {
            if both_empty {
                self.begin_show();
            } else {
                self.reset_count(actor);
            }
            return Ok(Outcome {
                points: event_points,
                revealed_starter: None,
                counted_stage: None,
                hand_result: None,
            });
        }

        let next = if other_has_cards && !other_said_go {
            other
        } else {
            actor
        };
        self.current_player = Some(next);
        Ok(Outcome {
            points: event_points,
            revealed_starter: None,
            counted_stage: None,
            hand_result: None,
        })
    }

    fn go(&mut self, actor: Seat) -> Result<Outcome, IllegalMove> {
        let actor_idx = actor.index() as usize;
        if self.hands[actor_idx]
            .iter()
            .any(|&card| self.running_count + card_value(card) <= 31)
        {
            return Err(IllegalMove::MustPlay { seat: actor });
        }

        let other = actor.other();
        let other_idx = other.index() as usize;
        self.go_said[actor_idx] = true;
        let other_blocked = self.go_said[other_idx] || self.hands[other_idx].is_empty();
        if !other_blocked {
            self.current_player = Some(other);
            return Ok(Outcome::none());
        }

        let mut points = [0u8; 2];
        let last_player = self.round_last_player;
        if let Some(last) = last_player {
            if let Some(record) = self.pegging.last_mut() {
                if record.last_card == 0 && !record.thirty_one {
                    record.last_card = 1;
                    record.points = record.points.saturating_add(1);
                }
            }
            let last_idx = last.index() as usize;
            self.scores[last_idx] = self.scores[last_idx].saturating_add(1);
            points[last_idx] = 1;
            if self.winner().is_some() {
                return Ok(self.finish_hand_now(0, points));
            }
        }

        self.running_count = 0;
        self.go_said = [false, false];
        self.round_last_player = None;
        self.round_start = self.pegging.len() as u8;
        if self.hands[0].is_empty() && self.hands[1].is_empty() {
            self.begin_show();
        } else {
            let leader = match last_player {
                Some(seat) if !self.hands[seat.index() as usize].is_empty() => seat,
                _ => {
                    if !self.hands[actor_idx].is_empty() {
                        actor
                    } else {
                        other
                    }
                }
            };
            self.current_player = Some(leader);
        }
        Ok(Outcome {
            points,
            revealed_starter: None,
            counted_stage: None,
            hand_result: None,
        })
    }

    fn count_next(&mut self, actor: Seat) -> Result<Outcome, IllegalMove> {
        let Some(stage) = self.show_stage else {
            return Err(IllegalMove::ActionNotAllowed {
                phase: self.phase,
                action: Action::CountNext,
            });
        };
        let dealer = self.dealer;
        let (owner, stage_index, is_crib) = match stage {
            ShowStage::NonDealerHand => (dealer.other(), 1u8, false),
            ShowStage::DealerHand => (dealer, 2u8, false),
            ShowStage::Crib => (dealer, 3u8, true),
        };
        let owner_idx = owner.index() as usize;
        debug_assert_eq!(owner, actor);
        let score = if is_crib {
            score_held(&self.crib, self.starter, true)
        } else {
            score_held(&self.kept_hands[owner_idx], self.starter, false)
        };
        let scored = score.total;
        self.scores[owner_idx] = self.scores[owner_idx].saturating_add(u16::from(scored));
        let mut points = [0u8; 2];
        points[owner_idx] = scored;

        if self.winner().is_some() || stage == ShowStage::Crib {
            let result = self.build_hand_result(stage_index);
            self.phase = Phase::HandComplete;
            self.show_stage = None;
            self.current_player = None;
            self.hand_result = Some(result);
            return Ok(Outcome {
                points,
                revealed_starter: None,
                counted_stage: Some(stage),
                hand_result: Some(result),
            });
        }

        let next_stage = match stage {
            ShowStage::NonDealerHand => ShowStage::DealerHand,
            ShowStage::DealerHand | ShowStage::Crib => ShowStage::Crib,
        };
        self.show_stage = Some(next_stage);
        self.current_player = Some(dealer);
        Ok(Outcome {
            points,
            revealed_starter: None,
            counted_stage: Some(stage),
            hand_result: None,
        })
    }

    fn reset_count(&mut self, leader: Seat) {
        self.running_count = 0;
        self.round_start = self.pegging.len() as u8;
        self.round_last_player = None;
        self.go_said = [false, false];
        let next = if self.hands[leader.index() as usize].is_empty() {
            leader.other()
        } else {
            leader
        };
        self.current_player = Some(next);
    }

    fn begin_show(&mut self) {
        self.phase = Phase::Show;
        self.show_stage = Some(ShowStage::NonDealerHand);
        self.current_player = Some(self.dealer.other());
        self.running_count = 0;
        self.round_start = self.pegging.len() as u8;
        self.round_last_player = None;
        self.go_said = [false, false];
    }

    fn finish_hand_now(&mut self, stages_counted: u8, points: [u8; 2]) -> Outcome {
        let result = self.build_hand_result(stages_counted);
        self.phase = Phase::HandComplete;
        self.show_stage = None;
        self.current_player = None;
        self.hand_result = Some(result);
        Outcome {
            points,
            revealed_starter: None,
            counted_stage: None,
            hand_result: Some(result),
        }
    }

    fn build_hand_result(&self, stages_counted: u8) -> HandResult {
        let dealer = self.dealer;
        let non_dealer = dealer.other();
        let heels = if is_heels(self.starter) { 2 } else { 0 };

        let mut pegging_points = [0u8; 2];
        let mut pegging_fifteens = [0u8; 2];
        let mut pegging_thirty_ones = [0u8; 2];
        let mut pegging_pairs = [0u8; 2];
        let mut pegging_runs = [0u8; 2];
        let mut pegging_last_card = [0u8; 2];
        for play in self.pegging.as_slice() {
            let index = play.player.index() as usize;
            pegging_points[index] += play.points;
            if play.fifteen {
                pegging_fifteens[index] += 2;
            }
            if play.thirty_one {
                pegging_thirty_ones[index] += 2;
            }
            pegging_pairs[index] += play.pairs;
            pegging_runs[index] += play.runs;
            pegging_last_card[index] += play.last_card;
        }

        let mut hand_scores = [HandScore::default(); 2];
        if stages_counted >= 1 {
            let index = non_dealer.index() as usize;
            hand_scores[index] = score_held(&self.kept_hands[index], self.starter, false);
        }
        if stages_counted >= 2 {
            let index = dealer.index() as usize;
            hand_scores[index] = score_held(&self.kept_hands[index], self.starter, false);
        }
        let crib_score = if stages_counted >= 3 {
            score_held(&self.crib, self.starter, true)
        } else {
            HandScore::default()
        };

        let mut points_this_hand = [0u16; 2];
        let dealer_idx = dealer.index() as usize;
        points_this_hand[dealer_idx] += u16::from(heels);
        for (points, pegging) in points_this_hand.iter_mut().zip(pegging_points.iter()) {
            *points += u16::from(*pegging);
        }
        for (points, score) in points_this_hand.iter_mut().zip(hand_scores.iter()) {
            *points += u16::from(score.total);
        }
        points_this_hand[dealer_idx] += u16::from(crib_score.total);

        let winner = self.winner();
        HandResult {
            dealer,
            starter: self.starter,
            heels,
            pegging_points,
            pegging_fifteens,
            pegging_thirty_ones,
            pegging_pairs,
            pegging_runs,
            pegging_last_card,
            hand_scores,
            crib_score,
            crib_owner: dealer,
            points_this_hand,
            final_scores: self.scores,
            winner,
            game_over: winner.is_some(),
            stages_counted,
        }
    }

    /// Builds a redacted view of the game from `viewer`'s perspective.
    ///
    /// The view exposes the viewer's own cards, public state and pegging
    /// history, and the viewer's legal moves. The opponent's unplayed cards
    /// and the crib are hidden during discards and pegging (only counts are
    /// present) and revealed during the show and after the hand completes. No
    /// seed, RNG state, or remaining deck order is included.
    #[must_use]
    pub fn masked_view(&self, viewer: Seat) -> MaskedView {
        MaskedView::build(self, viewer)
    }

    /// Returns a deterministic 64-bit FNV-1a hash of the complete canonical
    /// game state.
    ///
    /// The hash includes the domain tag `ldlt-cribbage:state:v1`, the full
    /// configuration, current hand seed, hand number, phase, show stage,
    /// dealer, active seat, starter, running count, round bookkeeping, go
    /// flags, discard flags, scores, current and kept hands, crib, pegging
    /// history, hand result, and winner. Integers are encoded little-endian;
    /// only live values are hashed (never padding, unused slots, or pointers),
    /// so the hash is stable across targets.
    #[must_use]
    pub fn state_hash(&self) -> u64 {
        game_state_hash(self)
    }
}
