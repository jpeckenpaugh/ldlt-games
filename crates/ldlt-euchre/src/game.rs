//! The Euchre hand and match state machine.

use ldlt_cards::{Card, CardSet, Deck, Rank, Suit};
use ldlt_rng::SplitMix64;

use crate::hash::game_state_hash;
use crate::rules::{
    effective_suit, trick_strength, Action, DealError, IllegalMove, Phase, Seat, Team,
    EUCHRE_DECK_LEN, TRICKS_PER_HAND,
};
use crate::state::{
    BidAction, BidRecord, BiddingHistory, Config, Event, Hand, HandResult, MoveList, ScoredHand,
    Trick, TrickHistory, TrickPlay, TrickRecord, PLACEHOLDER_CARD,
};
use crate::view::MaskedView;

const PERMUTATION_LEN: usize = EUCHRE_DECK_LEN;

/// Builds the deterministic 24-card deck order for `seed`.
///
/// The Euchre deck starts in ascending canonical card order (`9C` through
/// `AS` as produced by [`Deck::euchre`]) and is shuffled in place by
/// [`Deck::shuffle`] using `SplitMix64::new(seed)`. The resulting slice order
/// is the deal permutation:
///
/// - indices `0..20` are dealt round-robin, card `i` to seat `i % 4`,
/// - index `20` is the upcard,
/// - indices `21..24` are the three buried cards.
///
/// Each hand is sorted in canonical card order after dealing.
#[must_use]
pub fn shuffled_permutation(seed: u64) -> [Card; PERMUTATION_LEN] {
    let mut deck = Deck::euchre();
    let mut rng = SplitMix64::new(seed);
    deck.shuffle(&mut rng);
    let mut permutation = [PLACEHOLDER_CARD; PERMUTATION_LEN];
    for (slot, &card) in permutation.iter_mut().zip(deck.cards().iter()) {
        *slot = card;
    }
    permutation
}

fn validate_permutation(permutation: &[Card; PERMUTATION_LEN]) -> Result<(), DealError> {
    let mut seen = CardSet::empty();
    for &card in permutation {
        if card.rank() < Rank::Nine {
            return Err(DealError::InvalidCard(card));
        }
        if !seen.insert(card) {
            return Err(DealError::DuplicateCard(card));
        }
    }
    Ok(())
}

struct Outcome {
    trick_winner: Option<Seat>,
    hand_result: Option<HandResult>,
}

impl Outcome {
    const fn none() -> Self {
        Self {
            trick_winner: None,
            hand_result: None,
        }
    }
}

/// A deterministic, allocation-free Euchre match.
///
/// A game tracks scores across hands and owns the state of the current hand.
/// See the crate-level documentation for the complete rules summary and the
/// exact deterministic deal and state-hash encodings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    config: Config,
    seed: u64,
    hand_number: u32,
    phase: Phase,
    dealer: Seat,
    leader: Option<Seat>,
    current_player: Option<Seat>,
    calling_round: u8,
    upcard: Option<Card>,
    trump: Option<Suit>,
    maker: Option<Seat>,
    ordered_up_by: Option<Seat>,
    scores: [u16; 2],
    tricks_won: [u8; 2],
    hands: [Hand; 4],
    buried: [Card; 4],
    buried_len: u8,
    bidding_history: BiddingHistory,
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
    /// 24-card permutation instead of a seed.
    ///
    /// The permutation must contain each of the 24 Euchre cards exactly once
    /// in deck order (card `i` to seat `i % 4` for `i < 20`, index `20` as
    /// upcard, indices `21..24` buried). The recorded hand seed is
    /// `config.seed`.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::InvalidCard`] or [`DealError::DuplicateCard`] if
    /// the permutation is not a full Euchre deck.
    pub fn new_with_permutation(
        config: Config,
        permutation: [Card; PERMUTATION_LEN],
    ) -> Result<Self, DealError> {
        validate_permutation(&permutation)?;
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
            calling_round: 0,
            upcard: None,
            trump: None,
            maker: None,
            ordered_up_by: None,
            scores: [0, 0],
            tricks_won: [0, 0],
            hands: [Hand::empty(); 4],
            buried: [PLACEHOLDER_CARD; 4],
            buried_len: 0,
            bidding_history: BiddingHistory::new(),
            current_trick: Trick::empty(),
            trick_history: TrickHistory::new(),
            hand_result: None,
        }
    }

    fn deal_seeded(&mut self, seed: u64) {
        self.seed = seed;
        let permutation = shuffled_permutation(seed);
        self.deal_from_permutation(&permutation);
    }

    fn deal_from_permutation(&mut self, permutation: &[Card; PERMUTATION_LEN]) {
        self.phase = Phase::OrderUp;
        let left_of_dealer = self.dealer.next();
        self.leader = Some(left_of_dealer);
        self.current_player = Some(left_of_dealer);
        self.calling_round = 1;
        self.upcard = Some(permutation[20]);
        self.trump = None;
        self.maker = None;
        self.ordered_up_by = None;
        self.tricks_won = [0, 0];
        self.hands = [Hand::empty(); 4];
        self.buried = [PLACEHOLDER_CARD; 4];
        for (slot, &card) in self.buried[..3].iter_mut().zip(permutation[21..24].iter()) {
            *slot = card;
        }
        self.buried_len = 3;
        self.bidding_history = BiddingHistory::new();
        self.current_trick = Trick::empty();
        self.trick_history = TrickHistory::new();
        self.hand_result = None;

        for (index, &card) in permutation[..20].iter().enumerate() {
            self.hands[index % 4].insert_sorted(card);
        }
        self.hand_number = self.hand_number.saturating_add(1);
    }

    /// Rotates the dealer clockwise and deals the next hand from `seed`.
    ///
    /// Scores persist; the new hand resets all per-hand state and replaces
    /// [`hand_result`](Self::hand_result) with `None`.
    ///
    /// # Errors
    ///
    /// Returns [`IllegalMove::MatchOver`] without changing state when the
    /// match is already over.
    pub fn start_next_hand(&mut self, seed: u64) -> Result<(), IllegalMove> {
        if self.is_match_over() {
            return Err(IllegalMove::MatchOver);
        }
        self.dealer = self.dealer.next();
        self.deal_seeded(seed);
        Ok(())
    }

    /// Rotates the dealer clockwise and deals the next hand from an explicit
    /// 24-card permutation.
    ///
    /// The recorded hand seed is left unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is already over, or
    /// [`DealError::InvalidCard`] / [`DealError::DuplicateCard`] when the
    /// permutation is invalid.
    pub fn start_next_hand_with_permutation(
        &mut self,
        permutation: [Card; PERMUTATION_LEN],
    ) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        validate_permutation(&permutation)?;
        self.dealer = self.dealer.next();
        self.deal_from_permutation(&permutation);
        Ok(())
    }

    /// Re-deals the current hand at the current dealer from an explicit
    /// 24-card permutation without rotating the dealer.
    ///
    /// This is an explicit entry point for conformance tests and scripted
    /// setups. The recorded hand seed is left unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is already over, or
    /// [`DealError::InvalidCard`] / [`DealError::DuplicateCard`] when the
    /// permutation is invalid. State is unchanged on error.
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

    /// Returns the immutable configuration used to create this match.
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

    /// Returns `1` during order-up bidding and `2` during call-trump bidding.
    #[must_use]
    pub const fn calling_round(&self) -> u8 {
        self.calling_round
    }

    /// Returns the public upcard. It remains recorded after being picked up or
    /// discarded.
    #[must_use]
    pub const fn upcard(&self) -> Option<Card> {
        self.upcard
    }

    /// Returns the trump suit once named.
    #[must_use]
    pub const fn trump(&self) -> Option<Suit> {
        self.trump
    }

    /// Returns the maker (the seat that ordered up or called trump).
    #[must_use]
    pub const fn maker(&self) -> Option<Seat> {
        self.maker
    }

    /// Returns the seat that ordered up the upcard, if any.
    #[must_use]
    pub const fn ordered_up_by(&self) -> Option<Seat> {
        self.ordered_up_by
    }

    /// Returns match scores indexed by team (`[team 0, team 1]`).
    #[must_use]
    pub const fn scores(&self) -> [u16; 2] {
        self.scores
    }

    /// Returns the score for one team.
    #[must_use]
    pub const fn score(&self, team: Team) -> u16 {
        self.scores[team.index() as usize]
    }

    /// Returns tricks won in the current hand indexed by team.
    #[must_use]
    pub const fn tricks_won(&self) -> [u8; 2] {
        self.tricks_won
    }

    /// Returns the winning team once a score has reached the winning score.
    #[must_use]
    pub fn winning_team(&self) -> Option<Team> {
        if self.scores[0] >= self.config.winning_score {
            Some(Team::Zero)
        } else if self.scores[1] >= self.config.winning_score {
            Some(Team::One)
        } else {
            None
        }
    }

    /// Returns `true` when the match is over.
    #[must_use]
    pub fn is_match_over(&self) -> bool {
        self.winning_team().is_some()
    }

    /// Returns all four hands in seat order.
    #[must_use]
    pub fn hands(&self) -> &[Hand; 4] {
        &self.hands
    }

    /// Returns one seat's hand.
    #[must_use]
    pub fn hand(&self, seat: Seat) -> &Hand {
        &self.hands[seat.index() as usize]
    }

    /// Returns the buried cards in order: the three deck burial cards first,
    /// then the dealer's discard when present.
    #[must_use]
    pub fn buried(&self) -> &[Card] {
        &self.buried[..self.buried_len as usize]
    }

    /// Returns the public bidding history for the current hand.
    #[must_use]
    pub fn bidding_history(&self) -> &BiddingHistory {
        &self.bidding_history
    }

    /// Returns the trick currently in progress.
    #[must_use]
    pub fn current_trick(&self) -> &Trick {
        &self.current_trick
    }

    /// Returns the public history of completed tricks in the current hand.
    #[must_use]
    pub fn trick_history(&self) -> &TrickHistory {
        &self.trick_history
    }

    /// Returns the result of the current (or most recent) hand, once complete.
    #[must_use]
    pub fn hand_result(&self) -> Option<HandResult> {
        self.hand_result
    }

    /// Returns the legal moves for the active seat in canonical order.
    ///
    /// Ordering:
    ///
    /// - In [`Phase::OrderUp`], `Pass` then `OrderUp`.
    /// - In [`Phase::CallTrump`], `Pass` (omitted when the dealer is forced to
    ///   call), then `CallTrump` for each suit in [`Suit::ALL`] order except
    ///   the upcard suit.
    /// - In [`Phase::DealerDiscard`], `Discard` for each card in the dealer's
    ///   sorted hand.
    /// - In [`Phase::Playing`], `PlayCard` for each legal card in the active
    ///   seat's sorted hand.
    /// - In [`Phase::HandComplete`], the list is empty.
    #[must_use]
    pub fn legal_moves(&self) -> MoveList {
        match self.current_player {
            Some(seat) => self.legal_moves_for(seat),
            None => MoveList::new(),
        }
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
            Phase::OrderUp => {
                moves.push(Action::Pass);
                moves.push(Action::OrderUp);
            }
            Phase::CallTrump => {
                let forced = self.config.stick_the_dealer && seat == self.dealer;
                if !forced {
                    moves.push(Action::Pass);
                }
                let up_suit = self.upcard.map(Card::suit);
                for suit in Suit::ALL {
                    if Some(suit) != up_suit {
                        moves.push(Action::CallTrump(suit));
                    }
                }
            }
            Phase::DealerDiscard => {
                if seat != self.dealer {
                    return moves;
                }
                for &card in self.hands[seat.index() as usize].as_slice() {
                    moves.push(Action::Discard(card));
                }
            }
            Phase::Playing => {
                let hand = &self.hands[seat.index() as usize];
                if self.current_trick.is_empty() {
                    for &card in hand.as_slice() {
                        moves.push(Action::PlayCard(card));
                    }
                } else {
                    let led_suit =
                        effective_suit(self.current_trick.as_slice()[0].card, self.trump);
                    let has_follower = hand
                        .as_slice()
                        .iter()
                        .any(|&card| effective_suit(card, self.trump) == led_suit);
                    for &card in hand.as_slice() {
                        if !has_follower || effective_suit(card, self.trump) == led_suit {
                            moves.push(Action::PlayCard(card));
                        }
                    }
                }
            }
            Phase::HandComplete => {}
        }
        moves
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
            Phase::OrderUp => match action {
                Action::Pass => self.pass_order_up(actor),
                Action::OrderUp => self.order_up(actor)?,
                other => {
                    return Err(IllegalMove::ActionNotAllowed {
                        phase: phase_before,
                        action: other,
                    });
                }
            },
            Phase::CallTrump => match action {
                Action::Pass => self.pass_call_trump(actor)?,
                Action::CallTrump(suit) => self.call_trump(actor, suit)?,
                other => {
                    return Err(IllegalMove::ActionNotAllowed {
                        phase: phase_before,
                        action: other,
                    });
                }
            },
            Phase::DealerDiscard => match action {
                Action::Discard(card) => self.discard(actor, card)?,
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
            hand_result: outcome.hand_result,
            match_over: self.is_match_over(),
        })
    }

    fn pass_order_up(&mut self, actor: Seat) -> Outcome {
        self.bidding_history.push(BidRecord {
            player: actor,
            round: 1,
            action: BidAction::Pass,
        });
        if actor == self.dealer {
            self.phase = Phase::CallTrump;
            self.calling_round = 2;
            self.current_player = Some(self.dealer.next());
        } else {
            self.current_player = Some(actor.next());
        }
        Outcome::none()
    }

    fn order_up(&mut self, actor: Seat) -> Result<Outcome, IllegalMove> {
        let Some(upcard) = self.upcard else {
            return Err(IllegalMove::NoUpcard);
        };
        let trump = upcard.suit();
        let dealer = self.dealer;
        self.trump = Some(trump);
        self.maker = Some(actor);
        self.ordered_up_by = Some(actor);
        self.phase = Phase::DealerDiscard;
        self.current_player = Some(dealer);
        self.hands[dealer.index() as usize].insert_sorted(upcard);
        self.bidding_history.push(BidRecord {
            player: actor,
            round: 1,
            action: BidAction::OrderUp { trump, dealer },
        });
        Ok(Outcome::none())
    }

    fn pass_call_trump(&mut self, actor: Seat) -> Result<Outcome, IllegalMove> {
        if self.config.stick_the_dealer && actor == self.dealer {
            return Err(IllegalMove::DealerMustCall { seat: actor });
        }
        self.bidding_history.push(BidRecord {
            player: actor,
            round: 2,
            action: BidAction::Pass,
        });
        if actor == self.dealer {
            self.phase = Phase::HandComplete;
            self.current_player = None;
            let result = HandResult::PassedOut;
            self.hand_result = Some(result);
            Ok(Outcome {
                trick_winner: None,
                hand_result: Some(result),
            })
        } else {
            self.current_player = Some(actor.next());
            Ok(Outcome::none())
        }
    }

    fn call_trump(&mut self, actor: Seat, suit: Suit) -> Result<Outcome, IllegalMove> {
        if let Some(upcard) = self.upcard {
            if upcard.suit() == suit {
                return Err(IllegalMove::CannotCallUpcardSuit { suit });
            }
        }
        self.trump = Some(suit);
        self.maker = Some(actor);
        self.calling_round = 2;
        self.phase = Phase::Playing;
        let leader = self.dealer.next();
        self.leader = Some(leader);
        self.current_player = Some(leader);
        self.bidding_history.push(BidRecord {
            player: actor,
            round: 2,
            action: BidAction::CallTrump { trump: suit },
        });
        Ok(Outcome::none())
    }

    fn discard(&mut self, actor: Seat, card: Card) -> Result<Outcome, IllegalMove> {
        if actor != self.dealer {
            return Err(IllegalMove::NotYourTurn {
                expected: self.dealer,
                actual: actor,
            });
        }
        let dealer_index = self.dealer.index() as usize;
        if !self.hands[dealer_index].contains(card) {
            return Err(IllegalMove::CardNotInHand { seat: actor, card });
        }
        self.hands[dealer_index].remove(card);
        let buried_index = self.buried_len as usize;
        if buried_index < self.buried.len() {
            self.buried[buried_index] = card;
            self.buried_len += 1;
        }
        self.phase = Phase::Playing;
        let leader = self.dealer.next();
        self.leader = Some(leader);
        self.current_player = Some(leader);
        Ok(Outcome::none())
    }

    fn play_card(&mut self, actor: Seat, card: Card) -> Result<Outcome, IllegalMove> {
        let Some(trump) = self.trump else {
            return Err(IllegalMove::NoTrump);
        };
        let Some(maker) = self.maker else {
            return Err(IllegalMove::NoMaker);
        };
        let actor_index = actor.index() as usize;
        if !self.hands[actor_index].contains(card) {
            return Err(IllegalMove::CardNotInHand { seat: actor, card });
        }
        if !self.current_trick.is_empty() {
            let led_suit = effective_suit(self.current_trick.as_slice()[0].card, Some(trump));
            let has_follower = self.hands[actor_index]
                .as_slice()
                .iter()
                .any(|&held| effective_suit(held, Some(trump)) == led_suit);
            if has_follower && effective_suit(card, Some(trump)) != led_suit {
                return Err(IllegalMove::MustFollowSuit { card, led_suit });
            }
        }

        self.hands[actor_index].remove(card);
        self.current_trick.push(TrickPlay {
            player: actor,
            card,
        });

        if self.current_trick.len() < 4 {
            self.current_player = Some(actor.next());
            return Ok(Outcome::none());
        }

        let trick = self.current_trick;
        let plays = trick.as_slice();
        let first_play = plays[0];
        let led_suit = effective_suit(first_play.card, Some(trump));
        let mut winning_play = first_play;
        let mut best_strength = trick_strength(first_play.card, led_suit, trump);
        for &play in &plays[1..] {
            let strength = trick_strength(play.card, led_suit, trump);
            if strength > best_strength {
                best_strength = strength;
                winning_play = play;
            }
        }
        let winner = winning_play.player;
        let winner_team_index = winner.team().index() as usize;
        self.tricks_won[winner_team_index] = self.tricks_won[winner_team_index].saturating_add(1);
        let leader = self.leader.unwrap_or(first_play.player);
        self.trick_history.push(TrickRecord {
            leader,
            winner,
            led_suit,
            plays: [plays[0], plays[1], plays[2], plays[3]],
        });
        self.current_trick = Trick::empty();
        self.leader = Some(winner);

        let mut outcome = Outcome {
            trick_winner: Some(winner),
            hand_result: None,
        };
        let total_tricks = self.tricks_won[0].saturating_add(self.tricks_won[1]);
        if total_tricks >= TRICKS_PER_HAND {
            self.phase = Phase::HandComplete;
            self.current_player = None;
            let result = self.score_hand(maker);
            self.hand_result = Some(result);
            outcome.hand_result = Some(result);
        } else {
            self.current_player = Some(winner);
        }
        Ok(outcome)
    }

    fn score_hand(&mut self, maker: Seat) -> HandResult {
        let maker_team = maker.team();
        let defender_team = maker_team.opponent();
        let maker_tricks = self.tricks_won[maker_team.index() as usize];
        let defender_tricks = self.tricks_won[defender_team.index() as usize];
        let (winner_team, points, euchred, march) = if maker_tricks >= 3 {
            let march = maker_tricks == TRICKS_PER_HAND;
            (maker_team, if march { 2 } else { 1 }, false, march)
        } else {
            (defender_team, 2, true, false)
        };
        let winner_index = winner_team.index() as usize;
        self.scores[winner_index] = self.scores[winner_index].saturating_add(u16::from(points));
        let game_over = self.winning_team().is_some();
        HandResult::Scored(ScoredHand {
            winner_team,
            maker_team,
            maker_tricks,
            defender_tricks,
            points,
            euchred,
            march,
            game_over,
        })
    }

    /// Builds a redacted view of the game from `viewer`'s perspective.
    ///
    /// The view exposes the viewer's own hand, public state and histories,
    /// and the viewer's legal moves. Other hands are present only as counts,
    /// the buried pile is present only as a count, and no seed or RNG state
    /// is included.
    #[must_use]
    pub fn masked_view(&self, viewer: Seat) -> MaskedView {
        MaskedView::build(self, viewer)
    }

    /// Returns a deterministic 64-bit FNV-1a hash of the complete canonical
    /// game state.
    ///
    /// The hash includes the domain tag `ldlt-euchre:state:v1`, all fields of
    /// [`Config`] (winning score, stick-the-dealer flag, initial seed, initial
    /// dealer), the current hand seed, hand number, phase, calling round,
    /// dealer, leader, active player, upcard, trump, maker, ordered-up seat,
    /// scores, tricks won, every hand's length and sorted card bytes, buried
    /// length and card bytes, bidding history, current trick, trick history,
    /// hand result, and winning team. Integers are encoded little-endian; only
    /// live values are hashed (never padding, unused slots, or pointers), so
    /// the hash is stable across targets.
    #[must_use]
    pub fn state_hash(&self) -> u64 {
        game_state_hash(self)
    }
}
