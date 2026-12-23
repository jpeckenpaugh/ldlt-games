//! The Spades hand and match state machine.

use ldlt_cards::{Card, CardSet, Deck, Suit};
use ldlt_rng::SplitMix64;

use crate::hash::game_state_hash;
use crate::rules::{
    trick_winner, Action, DealError, IllegalMove, MatchResult, Phase, Seat, Team, BAGS_PER_PENALTY,
    BAG_PENALTY, DECK_LEN, NIL_BONUS, TRICKS_PER_HAND,
};
use crate::state::{
    BidRecord, BiddingHistory, Config, Event, Hand, HandResult, MoveList, NilResult, TeamHandScore,
    Trick, TrickHistory, TrickPlay, TrickRecord, PLACEHOLDER_CARD,
};
use crate::view::MaskedView;

const HAND_CAPACITY: usize = 13;
const MAX_BIDS: usize = 4;

/// Builds the deterministic 52-card deck order for `seed`.
///
/// The deck starts in ascending canonical card order (`2C` through `AS` as
/// produced by [`Deck::standard`]) and is shuffled in place by [`Deck::shuffle`]
/// using `SplitMix64::new(seed)`. Card `i` in the returned permutation is
/// dealt to seat `i % 4`; each hand is sorted in canonical card order after
/// dealing.
#[must_use]
pub fn shuffled_permutation(seed: u64) -> [Card; DECK_LEN] {
    let mut deck = Deck::standard();
    let mut rng = SplitMix64::new(seed);
    deck.shuffle(&mut rng);
    let mut permutation = [PLACEHOLDER_CARD; DECK_LEN];
    for (slot, &card) in permutation.iter_mut().zip(deck.cards().iter()) {
        *slot = card;
    }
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

fn permutation_from_deck(deck: &Deck) -> Result<[Card; DECK_LEN], DealError> {
    if deck.len() != DECK_LEN {
        return Err(DealError::WrongCardCount {
            expected: DECK_LEN,
            actual: deck.len(),
        });
    }
    let mut permutation = [PLACEHOLDER_CARD; DECK_LEN];
    for (slot, &card) in permutation.iter_mut().zip(deck.cards().iter()) {
        *slot = card;
    }
    validate_permutation(&permutation)?;
    Ok(permutation)
}

fn known_bid(bid: Option<u8>) -> u8 {
    bid.unwrap_or(0)
}

/// Chooses the contract team and bid from four completed bids.
///
/// Higher partnership total wins. On a tie, the team whose last positive bid
/// appears earliest in bidding order wins; a team with total zero uses its
/// first seat's position in bidding order. For an all-zero auction this gives
/// the tie to the team of the seat left of the dealer.
fn contract_from_bids(dealer: Seat, bids: &[Option<u8>; 4]) -> (Team, u8) {
    let totals = [
        known_bid(bids[0]).saturating_add(known_bid(bids[2])),
        known_bid(bids[1]).saturating_add(known_bid(bids[3])),
    ];
    if totals[0] > totals[1] {
        return (Team::Zero, totals[0]);
    }
    if totals[1] > totals[0] {
        return (Team::One, totals[1]);
    }

    let mut order = [Seat::Zero; 4];
    let mut seat = dealer.next();
    for slot in &mut order {
        *slot = seat;
        seat = seat.next();
    }

    let mut completion = [u8::MAX; 2];
    for team in Team::ALL {
        let team_index = team.index() as usize;
        let mut first_position = u8::MAX;
        let mut last_positive_position = u8::MAX;
        for (position, &player) in order.iter().enumerate() {
            if player.team() != team {
                continue;
            }
            let position = position as u8;
            if first_position == u8::MAX {
                first_position = position;
            }
            if known_bid(bids[player.index() as usize]) > 0 {
                last_positive_position = position;
            }
        }
        completion[team_index] = if last_positive_position != u8::MAX {
            last_positive_position
        } else {
            first_position
        };
    }
    if completion[0] <= completion[1] {
        (Team::Zero, totals[0])
    } else {
        (Team::One, totals[1])
    }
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

/// A deterministic, allocation-free four-player partnership Spades match.
///
/// A game owns persistent scores and bags plus the state of the current hand.
/// See the crate-level documentation and `docs/SPADES.md` for the complete
/// rules, tie-breaking, and scoring summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    config: Config,
    seed: u64,
    hand_number: u32,
    phase: Phase,
    dealer: Seat,
    leader: Option<Seat>,
    current_player: Option<Seat>,
    bids: [Option<u8>; 4],
    bidding_history: BiddingHistory,
    contract_team: Option<Team>,
    contract_bid: Option<u8>,
    scores: [i32; 2],
    bags: [u16; 2],
    tricks_won: [u8; 4],
    hands: [Hand; 4],
    spades_broken: bool,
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
        game.hand_number = 1;
        let permutation = shuffled_permutation(seed);
        game.setup_hand(&permutation);
        game
    }

    /// Creates a new match and immediately deals hand 1 from an explicit
    /// 52-card permutation instead of a seed.
    ///
    /// Card `i` is dealt to seat `i % 4`, and each hand is sorted. The
    /// permutation must contain all 52 cards exactly once.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::DuplicateCard`] if a card appears more than once.
    pub fn from_permutation(
        config: Config,
        permutation: [Card; DECK_LEN],
    ) -> Result<Self, DealError> {
        validate_permutation(&permutation)?;
        let mut game = Self::from_config(config);
        game.hand_number = 1;
        game.setup_hand(&permutation);
        Ok(game)
    }

    /// Creates a new match and immediately deals hand 1 from the order of
    /// `deck`.
    ///
    /// The deck must contain all 52 distinct cards. The recorded hand seed is
    /// `config.seed`.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::WrongCardCount`] if the deck does not hold 52
    /// cards, or [`DealError::DuplicateCard`] for a duplicate.
    pub fn from_deck(config: Config, deck: &Deck) -> Result<Self, DealError> {
        let permutation = permutation_from_deck(deck)?;
        Self::from_permutation(config, permutation)
    }

    fn from_config(mut config: Config) -> Self {
        if config.winning_score <= 0 {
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
            bids: [None; 4],
            bidding_history: BiddingHistory::new(),
            contract_team: None,
            contract_bid: None,
            scores: [0, 0],
            bags: [0, 0],
            tricks_won: [0; 4],
            hands: [Hand::empty(); 4],
            spades_broken: false,
            current_trick: Trick::empty(),
            trick_history: TrickHistory::new(),
            hand_result: None,
        }
    }

    fn setup_hand(&mut self, permutation: &[Card; DECK_LEN]) {
        self.phase = Phase::Bidding;
        let first = self.dealer.next();
        self.leader = Some(first);
        self.current_player = Some(first);
        self.bids = [None; 4];
        self.bidding_history = BiddingHistory::new();
        self.contract_team = None;
        self.contract_bid = None;
        self.tricks_won = [0; 4];
        self.hands = [Hand::empty(); 4];
        self.spades_broken = false;
        self.current_trick = Trick::empty();
        self.trick_history = TrickHistory::new();
        self.hand_result = None;

        for (index, &card) in permutation.iter().enumerate() {
            let inserted = self.hands[index % 4].insert_sorted(card);
            debug_assert!(inserted);
        }
        debug_assert!(self.hands.iter().all(|hand| hand.len() == HAND_CAPACITY));
    }

    /// Rotates the dealer clockwise and deals the next hand from `seed`.
    ///
    /// Scores and bags persist. The current hand must be complete.
    ///
    /// # Errors
    ///
    /// Returns [`IllegalMove::MatchOver`] when the match is over, or
    /// [`IllegalMove::HandNotComplete`] while a hand is still in progress.
    pub fn start_next_hand(&mut self, seed: u64) -> Result<(), IllegalMove> {
        if self.is_match_over() {
            return Err(IllegalMove::MatchOver);
        }
        if self.phase != Phase::HandComplete {
            return Err(IllegalMove::HandNotComplete { phase: self.phase });
        }
        self.dealer = self.dealer.next();
        self.seed = seed;
        self.hand_number = self.hand_number.saturating_add(1);
        let permutation = shuffled_permutation(seed);
        self.setup_hand(&permutation);
        Ok(())
    }

    /// Rotates the dealer clockwise and deals the next hand from an explicit
    /// 52-card permutation.
    ///
    /// Scores and bags persist. The recorded hand seed is left unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is over,
    /// [`DealError::HandNotComplete`] while a hand is still in progress, or
    /// [`DealError::DuplicateCard`] for an invalid permutation.
    pub fn start_next_hand_with_permutation(
        &mut self,
        permutation: [Card; DECK_LEN],
    ) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        if self.phase != Phase::HandComplete {
            return Err(DealError::HandNotComplete { phase: self.phase });
        }
        validate_permutation(&permutation)?;
        self.dealer = self.dealer.next();
        self.hand_number = self.hand_number.saturating_add(1);
        self.setup_hand(&permutation);
        Ok(())
    }

    /// Re-deals the current hand at the current dealer from an explicit
    /// 52-card permutation without rotating the dealer.
    ///
    /// This entry point is for scripted conformance tests. Persistent scores
    /// and bags are kept; all per-hand state is reset, the hand number is
    /// unchanged, and the recorded hand seed is unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`] when the match is over or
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
        self.setup_hand(&permutation);
        Ok(())
    }

    /// Re-deals the current hand at the current dealer from `deck` without
    /// rotating the dealer.
    ///
    /// # Errors
    ///
    /// Returns [`DealError::MatchOver`], [`DealError::WrongCardCount`], or
    /// [`DealError::DuplicateCard`].
    pub fn deal_with_deck(&mut self, deck: &Deck) -> Result<(), DealError> {
        if self.is_match_over() {
            return Err(DealError::MatchOver);
        }
        let permutation = permutation_from_deck(deck)?;
        self.setup_hand(&permutation);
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

    /// Returns the current dealer seat.
    #[must_use]
    pub const fn dealer(&self) -> Seat {
        self.dealer
    }

    /// Returns the leader of the current or next trick.
    ///
    /// During bidding this is the seat left of the dealer, which is also the
    /// first-trick leader once bidding completes.
    #[must_use]
    pub const fn leader(&self) -> Option<Seat> {
        self.leader
    }

    /// Returns the active seat, or `None` when the hand is complete.
    #[must_use]
    pub const fn current_player(&self) -> Option<Seat> {
        self.current_player
    }

    /// Returns all bids by seat (`None` for a seat that has not bid yet).
    #[must_use]
    pub const fn bids(&self) -> &[Option<u8>; 4] {
        &self.bids
    }

    /// Returns one seat's bid, or `None` if that seat has not bid yet.
    #[must_use]
    pub const fn bid(&self, seat: Seat) -> Option<u8> {
        self.bids[seat.index() as usize]
    }

    /// Returns running partnership bid totals indexed by team (`[team 0, team 1]`).
    ///
    /// Seats that have not bid yet contribute zero.
    #[must_use]
    pub fn team_bids(&self) -> [u8; 2] {
        [
            known_bid(self.bids[0]).saturating_add(known_bid(self.bids[2])),
            known_bid(self.bids[1]).saturating_add(known_bid(self.bids[3])),
        ]
    }

    /// Returns the currently leading partnership bid total, or `None` before
    /// the first bid.
    ///
    /// Once bidding is complete this equals [`contract_bid`](Self::contract_bid).
    #[must_use]
    pub fn current_bid(&self) -> Option<u8> {
        if self.bids.iter().all(Option::is_none) {
            return None;
        }
        let bids = self.team_bids();
        Some(bids[0].max(bids[1]))
    }

    /// Returns the contract team once all four bids are in.
    #[must_use]
    pub const fn contract_team(&self) -> Option<Team> {
        self.contract_team
    }

    /// Returns the contract bid once all four bids are in.
    #[must_use]
    pub const fn contract_bid(&self) -> Option<u8> {
        self.contract_bid
    }

    /// Returns match scores indexed by team (`[team 0, team 1]`).
    #[must_use]
    pub const fn scores(&self) -> [i32; 2] {
        self.scores
    }

    /// Returns the score for one team.
    #[must_use]
    pub const fn score(&self, team: Team) -> i32 {
        self.scores[team.index() as usize]
    }

    /// Returns accumulated bags indexed by team (`[team 0, team 1]`).
    #[must_use]
    pub const fn bags(&self) -> [u16; 2] {
        self.bags
    }

    /// Returns the bag count for one team (`0..=9` after each hand).
    #[must_use]
    pub const fn bag(&self, team: Team) -> u16 {
        self.bags[team.index() as usize]
    }

    /// Returns tricks won in the current hand indexed by team.
    #[must_use]
    pub fn tricks_won(&self) -> [u8; 2] {
        [
            self.tricks_won[0] + self.tricks_won[2],
            self.tricks_won[1] + self.tricks_won[3],
        ]
    }

    /// Returns tricks won by each seat in seat order.
    #[must_use]
    pub const fn tricks_by_seat(&self) -> [u8; 4] {
        self.tricks_won
    }

    /// Returns tricks won by one seat in the current hand.
    #[must_use]
    pub const fn tricks_won_by(&self, seat: Seat) -> u8 {
        self.tricks_won[seat.index() as usize]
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

    /// Returns `true` once any spade has been played in the current hand.
    #[must_use]
    pub const fn spades_broken(&self) -> bool {
        self.spades_broken
    }

    /// Returns the public bidding history for the current hand.
    #[must_use]
    pub const fn bidding_history(&self) -> &BiddingHistory {
        &self.bidding_history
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

    /// Returns the match result derived from the current scores.
    #[must_use]
    pub fn match_result(&self) -> MatchResult {
        let threshold = self.config.winning_score;
        let reached_zero = self.scores[0] >= threshold;
        let reached_one = self.scores[1] >= threshold;
        match (reached_zero, reached_one) {
            (false, false) => MatchResult::Ongoing,
            (true, false) => MatchResult::Win(Team::Zero),
            (false, true) => MatchResult::Win(Team::One),
            (true, true) => {
                if self.scores[0] > self.scores[1] {
                    MatchResult::Win(Team::Zero)
                } else if self.scores[1] > self.scores[0] {
                    MatchResult::Win(Team::One)
                } else {
                    MatchResult::Tie
                }
            }
        }
    }

    /// Returns the winning team, or `None` while ongoing or after a tie.
    #[must_use]
    pub fn winning_team(&self) -> Option<Team> {
        self.match_result().winner()
    }

    /// Returns `true` when the match is over (won or tied).
    #[must_use]
    pub fn is_match_over(&self) -> bool {
        self.match_result().is_over()
    }

    /// Returns the legal moves for the active seat in canonical order.
    ///
    /// Ordering:
    ///
    /// - In [`Phase::Bidding`], `Bid(0)` through `Bid(13)` when nil bids are
    ///   enabled, otherwise `Bid(1)` through `Bid(13)`.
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
    /// the active player and the match is not over.
    #[must_use]
    pub fn legal_moves_for(&self, seat: Seat) -> MoveList {
        if self.is_match_over() || self.current_player != Some(seat) {
            return MoveList::new();
        }
        let mut moves = MoveList::new();
        match self.phase {
            Phase::Bidding => {
                let first_bid = u8::from(!self.config.nil_bids_enabled);
                for bid in first_bid..=13 {
                    moves.push(Action::Bid(bid));
                }
            }
            Phase::Playing => {
                let hand = &self.hands[seat.index() as usize];
                if self.current_trick.is_empty() {
                    let all_spades = hand
                        .as_slice()
                        .iter()
                        .all(|&card| card.suit() == Suit::Spades);
                    for &card in hand.as_slice() {
                        if self.spades_broken || card.suit() != Suit::Spades || all_spades {
                            moves.push(Action::PlayCard(card));
                        }
                    }
                } else {
                    let led_suit = self.current_trick.as_slice()[0].card.suit();
                    let must_follow = hand.as_slice().iter().any(|&card| card.suit() == led_suit);
                    for &card in hand.as_slice() {
                        if !must_follow || card.suit() == led_suit {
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
    /// Returns [`IllegalMove::NotYourTurn`] for the wrong seat, or any other
    /// precise [`IllegalMove`] without mutating state.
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
            Phase::Bidding => match action {
                Action::Bid(bid) => self.apply_bid(actor, bid)?,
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

    fn apply_bid(&mut self, actor: Seat, bid: u8) -> Result<Outcome, IllegalMove> {
        if bid > 13 {
            return Err(IllegalMove::InvalidBid { bid });
        }
        if bid == 0 && !self.config.nil_bids_enabled {
            return Err(IllegalMove::NilBidsDisabled);
        }
        let seat_index = actor.index() as usize;
        debug_assert!(self.bids[seat_index].is_none());
        self.bids[seat_index] = Some(bid);
        self.bidding_history.push(BidRecord { player: actor, bid });
        if self.bidding_history.len() == MAX_BIDS {
            let (team, total) = contract_from_bids(self.dealer, &self.bids);
            self.contract_team = Some(team);
            self.contract_bid = Some(total);
            self.phase = Phase::Playing;
            let leader = self.dealer.next();
            self.leader = Some(leader);
            self.current_player = Some(leader);
        } else {
            self.current_player = Some(actor.next());
        }
        Ok(Outcome::none())
    }

    fn play_card(&mut self, actor: Seat, card: Card) -> Result<Outcome, IllegalMove> {
        let actor_index = actor.index() as usize;
        if !self.hands[actor_index].contains(card) {
            return Err(IllegalMove::CardNotInHand { seat: actor, card });
        }
        if self.current_trick.is_empty() {
            if card.suit() == Suit::Spades && !self.spades_broken {
                let has_non_spade = self.hands[actor_index]
                    .as_slice()
                    .iter()
                    .any(|&held| held.suit() != Suit::Spades);
                if has_non_spade {
                    return Err(IllegalMove::MustNotLeadSpades { card });
                }
            }
        } else {
            let led_suit = self.current_trick.as_slice()[0].card.suit();
            let must_follow = self.hands[actor_index]
                .as_slice()
                .iter()
                .any(|&held| held.suit() == led_suit);
            if must_follow && card.suit() != led_suit {
                return Err(IllegalMove::MustFollowSuit { card, led_suit });
            }
        }

        self.hands[actor_index].remove(card);
        self.current_trick.push(TrickPlay {
            player: actor,
            card,
        });
        if card.suit() == Suit::Spades {
            self.spades_broken = true;
        }

        if self.current_trick.len() < 4 {
            self.current_player = Some(actor.next());
            return Ok(Outcome::none());
        }

        let trick = self.current_trick;
        let plays = trick.as_slice();
        let winner = trick_winner(plays).unwrap_or(actor);
        let led_suit = plays[0].card.suit();
        let record_plays = [plays[0], plays[1], plays[2], plays[3]];
        let leader = self.leader.unwrap_or(record_plays[0].player);
        let winner_index = winner.index() as usize;
        self.tricks_won[winner_index] = self.tricks_won[winner_index].saturating_add(1);
        self.trick_history.push(TrickRecord {
            leader,
            winner,
            led_suit,
            plays: record_plays,
        });
        self.current_trick = Trick::empty();
        self.leader = Some(winner);

        if self.trick_history.len() >= usize::from(TRICKS_PER_HAND) {
            self.phase = Phase::HandComplete;
            self.current_player = None;
            let result = self.score_hand();
            self.hand_result = Some(result);
            Ok(Outcome {
                trick_winner: Some(winner),
                hand_result: Some(result),
            })
        } else {
            self.current_player = Some(winner);
            Ok(Outcome {
                trick_winner: Some(winner),
                hand_result: None,
            })
        }
    }

    fn score_team(&mut self, team: Team, bids: [u8; 4], tricks: [u8; 4]) -> TeamHandScore {
        let mut bid = 0u8;
        let mut eligible_tricks = 0u8;
        let mut total_tricks = 0u8;
        let mut nil_points = 0i32;
        for seat in team.seats() {
            let index = seat.index() as usize;
            let seat_bid = bids[index];
            let seat_tricks = tricks[index];
            total_tricks = total_tricks.saturating_add(seat_tricks);
            if seat_bid == 0 {
                if seat_tricks == 0 {
                    nil_points += NIL_BONUS;
                } else {
                    nil_points -= NIL_BONUS;
                }
            } else {
                bid = bid.saturating_add(seat_bid);
                eligible_tricks = eligible_tricks.saturating_add(seat_tricks);
            }
        }
        let made = eligible_tricks >= bid;
        let signed_contract = i32::from(bid) * 10;
        let contract_points = if made {
            signed_contract
        } else {
            -signed_contract
        };
        let overtricks = if made { eligible_tricks - bid } else { 0 };
        let team_index = team.index() as usize;
        let bags_before = self.bags[team_index];
        let raw_bags = bags_before.saturating_add(u16::from(overtricks));
        let penalty_sets = raw_bags / BAGS_PER_PENALTY;
        let bag_penalty = -(i32::from(penalty_sets) * BAG_PENALTY);
        let bags_after = raw_bags % BAGS_PER_PENALTY;
        let score_delta = contract_points + nil_points + bag_penalty;
        self.bags[team_index] = bags_after;
        self.scores[team_index] = self.scores[team_index].saturating_add(score_delta);
        TeamHandScore {
            team,
            bid,
            tricks: eligible_tricks,
            total_tricks,
            made,
            contract_points,
            overtricks,
            nil_points,
            bag_penalty,
            score_delta,
            bags_before,
            bags_after,
        }
    }

    fn score_hand(&mut self) -> HandResult {
        let bids = [
            self.bids[0].unwrap_or(0),
            self.bids[1].unwrap_or(0),
            self.bids[2].unwrap_or(0),
            self.bids[3].unwrap_or(0),
        ];
        let tricks = self.tricks_won;
        let mut nil_results = [None; 4];
        for (index, &bid) in bids.iter().enumerate() {
            if bid == 0 {
                nil_results[index] = Some(if tricks[index] == 0 {
                    NilResult::Success
                } else {
                    NilResult::Failed
                });
            }
        }
        let team_zero = self.score_team(Team::Zero, bids, tricks);
        let team_one = self.score_team(Team::One, bids, tricks);
        let contract_team = self.contract_team.unwrap_or(Team::Zero);
        let contract_bid = self.contract_bid.unwrap_or(0);
        let match_result = self.match_result();
        HandResult {
            bids,
            tricks,
            contract_team,
            contract_bid,
            nil_results,
            teams: [team_zero, team_one],
            scores: self.scores,
            match_result,
        }
    }

    /// Builds a redacted view of the game from `viewer`'s perspective.
    ///
    /// The view exposes the viewer's own hand, public table state and
    /// histories, and the viewer's legal moves. Other hands are present only
    /// as counts, and no seed, deck order, or hidden card identity is included.
    #[must_use]
    pub fn masked_view(&self, viewer: Seat) -> MaskedView {
        MaskedView::build(self, viewer)
    }

    /// Returns a deterministic 64-bit FNV-1a hash of the complete canonical
    /// game state.
    ///
    /// The hash uses the domain tag `ldlt-spades:state:v1` and includes all
    /// fields of [`Config`], the current hand seed, hand number, phase, dealer,
    /// leader, active player, all bids, contract team and bid, scores, bags,
    /// seat tricks, spade-broken flag, every hand's length and sorted card
    /// bytes, bidding history, current trick, trick history, hand result, and
    /// match result. Integers are encoded little-endian; only live values are
    /// hashed, never padding, unused slots, or pointers.
    #[must_use]
    pub fn state_hash(&self) -> u64 {
        game_state_hash(self)
    }
}
