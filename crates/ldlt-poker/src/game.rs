//! The heads-up fixed-limit Texas Hold'em state machine.

use ldlt_cards::{Card, CardSet, Deck};
use ldlt_rng::SplitMix64;

use crate::config::{Config, ConfigError, SetupError};
use crate::evaluate::best_five;
use crate::hash::game_state_hash;
use crate::rules::{Action, BettingState, LegalActions, Phase, Reject, Seat, Street};
use crate::state::{Event, HandResult, Player, Showdown, ShowdownHand, PLACEHOLDER_CARD};
use crate::view::MaskedView;

/// Returns a standard 52-card deck shuffled deterministically for `seed`.
///
/// The deck starts in ascending canonical order from [`Deck::standard`] and is
/// shuffled with [`Deck::shuffle`] using `SplitMix64::new(seed)` (descending
/// Fisher–Yates). Cards are drawn from the top/end of [`Deck::cards`].
#[must_use]
pub fn shuffled_deck(seed: u64) -> Deck {
    shuffled_deck_and_state(seed).0
}

fn shuffled_deck_and_state(seed: u64) -> (Deck, u64) {
    let mut rng = SplitMix64::new(seed);
    let mut deck = Deck::standard();
    deck.shuffle(&mut rng);
    (deck, rng.state())
}

/// Derives the deterministic shuffle seed for `hand_number` from `base_seed`.
///
/// Hand 1 returns `base_seed` unchanged, matching [`Game::new`]. Every later
/// hand returns the first [`SplitMix64::next_u64`] draw of a generator seeded
/// with `base_seed ^ hand_number`. [`Action::NextHand`] uses this function.
#[must_use]
pub fn hand_seed_for(base_seed: u64, hand_number: u32) -> u64 {
    if hand_number <= 1 {
        base_seed
    } else {
        SplitMix64::new(base_seed ^ u64::from(hand_number)).next_u64()
    }
}

fn validate_deck(cards: &[Card]) -> Result<(), SetupError> {
    if cards.len() != 52 {
        return Err(SetupError::DeckLength { len: cards.len() });
    }
    let mut seen = CardSet::empty();
    for &card in cards {
        if !seen.insert(card) {
            return Err(SetupError::DuplicateCard(card));
        }
    }
    Ok(())
}

/// Splits `pot` in half, awarding an odd chip to the non-button seat.
fn split_awards(pot: u32, button: Seat) -> ([u32; 2], Option<Seat>) {
    let half = pot / 2;
    let mut awards = [half, half];
    if pot % 2 == 1 {
        let odd_seat = button.other();
        awards[odd_seat.index()] += 1;
        (awards, Some(odd_seat))
    } else {
        (awards, None)
    }
}

fn evaluate_showdown_hand(seat: Seat, hole: [Card; 2], board: [Card; 5]) -> ShowdownHand {
    let mut seven = [PLACEHOLDER_CARD; 7];
    seven[0] = hole[0];
    seven[1] = hole[1];
    seven[2..7].copy_from_slice(&board);
    let best = best_five(&seven).expect("seven cards always contain a five-card hand");
    ShowdownHand {
        seat,
        hole_cards: hole,
        value: best.value,
        best_five: best.cards,
    }
}

/// A deterministic, allocation-free heads-up fixed-limit Texas Hold'em game.
///
/// `Game` owns the full state of one hand plus the stacks and button position
/// carried between hands. `no_std` builds allocate nothing; all collections
/// are fixed-size arrays and [`Deck`].
///
/// # Construction and replay
///
/// - [`Game::new`] validates a [`Config`], shuffles a standard deck with
///   `SplitMix64::new(config.seed)`, and deals hand 1 with seat 0 on the
///   button.
/// - [`Game::from_deck`] and [`Game::from_permutation`] accept an explicit
///   bottom-to-top deck (the last card is the top/deck draw) for golden tests.
///   Passing [`shuffled_deck`]`(config.seed)` reproduces [`Game::new`]
///   exactly, including `rng_state`.
/// - [`Game::start_next_hand`] rotates the button and deals the next hand
///   from a caller-supplied seed after the current hand settles.
/// - [`Action::NextHand`] does the same using
///   [`hand_seed_for`]`(config.seed, next_hand_number)`.
///
/// `Game` implements `Clone`, `PartialEq`, `Eq`, and `Debug`; a clone is an
/// exact canonical snapshot.
///
/// # Betting rules summary
///
/// - The button posts the small blind and acts first preflop. The other seat
///   posts the big blind and acts first on the flop, turn, and river.
/// - Fixed-limit bet size is `small_bet` preflop/flop and `big_bet`
///   turn/river. An opening postflop [`Action::Bet`] adds the street bet size
///   to the current bet; each [`Action::Raise`] increases the current bet by
///   exactly the street bet size. Preflop starts at the posted big blind and
///   counts as bet unit 1, so a raise adds the street bet size to the big
///   blind. With the defaults (blinds 1/2, bets 1/2), preflop raises go 3, 4,
///   5, flop bets go 1, 2, 3, 4, and turn/river bets go 2, 4, 6, 8.
/// - [`Config::max_raises`] caps total bet units per street: the big blind or
///   opening postflop bet is unit 1, so the default 4 allows at most three
///   raises above the opening bet/blind.
/// - A full raise requires enough stack for the call plus a full raise
///   increment. A player short of a full raise may only fold or call. A call
///   may be a short all-in for less than `to_call`; any excess committed by
///   the opponent above the caller's street commitment is refunded
///   immediately.
/// - If either player is all-in and the wager is matched (or an all-in call
///   is made), no further betting occurs: the remaining streets are dealt
///   with standard burns and the hand goes to showdown. Facing an all-in
///   bet/raise, the opponent may only fold or call.
/// - [`Action::Fold`] is always legal on the actor's turn, including when a
///   check is available. The winner's current-street contribution above the
///   folder's contribution is uncalled and returned; the remaining matched
///   pot is awarded to the winner.
/// - When both players tie at showdown the pot is split. An odd chip (if one
///   could ever exist) goes to the non-button seat, the first seat left of
///   the button. With equal starting stacks and matched heads-up
///   contributions every showdown pot is even, so the odd-chip rule is a
///   defensive invariant in this scope; it is still implemented and covered
///   by unit tests.
///
/// # State hash
///
/// [`Game::state_hash`] is FNV-1a 64 over the canonical encoding documented in
/// `docs/POKER.md`: the literal bytes `LDLTPOKER` and version byte `1`, then
/// the complete configuration, hand/seed/RNG state, button, street/phase,
/// actor, live board, all hole cards, the remaining deck order, stacks,
/// committed amounts, betting flags, and the full hand result. Any change to
/// hidden or public state changes the hash; it is deterministic across
/// targets and is not cryptographic.
///
/// # Example
///
/// ```
/// use ldlt_poker::{Action, Config, Event, Game, Seat, Street};
///
/// let mut game = Game::new(Config::new(0)).unwrap();
/// assert_eq!(game.street(), Street::Preflop);
/// assert_eq!(game.current_player(), Some(Seat::Zero));
/// assert_eq!(game.pot(), 3);
///
/// // Button (seat 0) calls, big blind checks, and the flop is dealt.
/// assert!(matches!(game.apply(Action::Call).unwrap(), Event::Call { amount: 1, .. }));
/// assert!(matches!(game.apply(Action::Check).unwrap(), Event::Check { street_complete: true, .. }));
/// assert_eq!(game.street(), Street::Flop);
/// assert_eq!(game.board().len(), 3);
/// assert_eq!(game.current_player(), Some(Seat::One));
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    config: Config,
    hand_number: u32,
    hand_seed: u64,
    rng_state: u64,
    button: Seat,
    street: Street,
    phase: Phase,
    players: [Player; 2],
    board: [Card; 5],
    board_len: u8,
    deck: Deck,
    current_player: Option<Seat>,
    current_bet: u32,
    bet_units: u8,
    needs_to_act: [bool; 2],
    hand_result: Option<HandResult>,
}

impl Game {
    /// Creates a new match, validates `config`, and deals hand 1 with seat 0
    /// on the button using `config.seed` for the shuffle.
    ///
    /// # Errors
    ///
    /// Returns the [`ConfigError`] from [`Config::validate`].
    pub fn new(config: Config) -> Result<Self, ConfigError> {
        config.validate()?;
        let (deck, rng_state) = shuffled_deck_and_state(config.seed());
        Ok(Self::from_validated(config, deck, rng_state))
    }

    /// Creates a new match and deals hand 1 from an explicit 52-card deck.
    ///
    /// The deck is interpreted exactly like [`Deck::cards`]: index 0 is the
    /// bottom and the last card is the top drawn first. `config.seed` is
    /// recorded as [`Game::hand_seed`], and `rng_state` records the
    /// SplitMix64 state after the canonical shuffle for that seed, so
    /// `from_deck(config, shuffled_deck(config.seed))` equals
    /// [`Game::new`]`(config)`.
    ///
    /// # Errors
    ///
    /// Returns [`SetupError::Config`] for an invalid configuration,
    /// [`SetupError::DeckLength`] unless the deck has exactly 52 cards, and
    /// [`SetupError::DuplicateCard`] if a card repeats.
    pub fn from_deck(config: Config, deck: Deck) -> Result<Self, SetupError> {
        config.validate()?;
        validate_deck(deck.cards())?;
        let (_, rng_state) = shuffled_deck_and_state(config.seed());
        Ok(Self::from_validated(config, deck, rng_state))
    }

    /// Creates a new match and deals hand 1 from an explicit 52-card
    /// permutation.
    ///
    /// `cards` is bottom-to-top like [`Deck::cards`]: `cards[0]` is the
    /// bottom and `cards[51]` is the top drawn first. The permutation must
    /// contain all 52 cards exactly once. As with [`Game::from_deck`], the
    /// recorded `rng_state` is the canonical seed shuffle state, so passing
    /// the card order from [`shuffled_deck`]`(config.seed)` reproduces
    /// [`Game::new`].
    ///
    /// # Errors
    ///
    /// Returns [`SetupError::Config`], [`SetupError::DeckLength`], or
    /// [`SetupError::DuplicateCard`].
    pub fn from_permutation(config: Config, cards: &[Card]) -> Result<Self, SetupError> {
        config.validate()?;
        validate_deck(cards)?;
        let deck =
            Deck::from_cards(cards).map_err(|_| SetupError::DeckLength { len: cards.len() })?;
        let (_, rng_state) = shuffled_deck_and_state(config.seed());
        Ok(Self::from_validated(config, deck, rng_state))
    }

    fn from_validated(config: Config, deck: Deck, rng_state: u64) -> Self {
        let mut game = Self {
            config,
            hand_number: 1,
            hand_seed: config.seed(),
            rng_state,
            button: Seat::Zero,
            street: Street::Preflop,
            phase: Phase::HandComplete,
            players: [
                Player::new(Seat::Zero, config.starting_stack()),
                Player::new(Seat::One, config.starting_stack()),
            ],
            board: [PLACEHOLDER_CARD; 5],
            board_len: 0,
            deck: Deck::empty(),
            current_player: None,
            current_bet: 0,
            bet_units: 0,
            needs_to_act: [false, false],
            hand_result: None,
        };
        game.begin_hand(1, config.seed(), rng_state, Seat::Zero, deck);
        game
    }

    fn begin_hand(
        &mut self,
        hand_number: u32,
        hand_seed: u64,
        rng_state: u64,
        button: Seat,
        deck: Deck,
    ) {
        self.hand_number = hand_number;
        self.hand_seed = hand_seed;
        self.rng_state = rng_state;
        self.button = button;
        self.street = Street::Preflop;
        self.phase = Phase::Betting(Street::Preflop);
        self.board = [PLACEHOLDER_CARD; 5];
        self.board_len = 0;
        self.deck = deck;
        self.current_player = None;
        self.current_bet = 0;
        self.bet_units = 0;
        self.needs_to_act = [false, false];
        self.hand_result = None;

        for player in &mut self.players {
            player.committed = 0;
            player.street_committed = 0;
            player.hole = [PLACEHOLDER_CARD; 2];
            player.folded = false;
        }

        let small_blind_seat = button;
        let big_blind_seat = button.other();

        // Deal order: button/SB first, BB second, button third, BB fourth.
        let sb_first = self.draw_top();
        let bb_first = self.draw_top();
        let sb_second = self.draw_top();
        let bb_second = self.draw_top();
        self.players[small_blind_seat.index()].hole = [sb_first, sb_second];
        self.players[big_blind_seat.index()].hole = [bb_first, bb_second];

        let small_post = self
            .config
            .small_blind()
            .min(self.players[small_blind_seat.index()].stack);
        self.put_chips(small_blind_seat, small_post);
        let big_post = self
            .config
            .big_blind()
            .min(self.players[big_blind_seat.index()].stack);
        self.put_chips(big_blind_seat, big_post);

        let sb_all_in = self.players[small_blind_seat.index()].stack == 0;
        let bb_all_in = self.players[big_blind_seat.index()].stack == 0;

        if sb_all_in || bb_all_in {
            let sb_commit = self.players[small_blind_seat.index()].street_committed;
            let bb_commit = self.players[big_blind_seat.index()].street_committed;
            let low_commit = sb_commit.min(bb_commit);
            let high_commit = sb_commit.max(bb_commit);
            let high_seat = if sb_commit >= bb_commit {
                small_blind_seat
            } else {
                big_blind_seat
            };
            let low_seat = high_seat.other();
            let low_all_in = self.players[low_seat.index()].stack == 0;

            if sb_commit == bb_commit {
                self.current_bet = sb_commit;
                self.run_out_and_showdown();
            } else if low_all_in {
                self.refund_chips(high_seat, high_commit - low_commit);
                self.current_bet = low_commit;
                self.run_out_and_showdown();
            } else {
                self.current_bet = high_commit;
                self.bet_units = 1;
                self.needs_to_act[low_seat.index()] = true;
                self.needs_to_act[high_seat.index()] = false;
                self.current_player = Some(low_seat);
            }
            return;
        }

        self.current_bet = self.players[small_blind_seat.index()]
            .street_committed
            .max(self.players[big_blind_seat.index()].street_committed);
        self.bet_units = 1;
        self.needs_to_act = [true, true];
        self.current_player = Some(small_blind_seat);
    }

    fn draw_top(&mut self) -> Card {
        debug_assert!(!self.deck.is_empty());
        self.deck.draw().unwrap_or(PLACEHOLDER_CARD)
    }

    fn put_chips(&mut self, seat: Seat, amount: u32) {
        let player = &mut self.players[seat.index()];
        debug_assert!(amount <= player.stack);
        player.stack -= amount;
        player.committed += amount;
        player.street_committed += amount;
    }

    fn refund_chips(&mut self, seat: Seat, amount: u32) {
        if amount == 0 {
            return;
        }
        let player = &mut self.players[seat.index()];
        debug_assert!(amount <= player.street_committed);
        debug_assert!(amount <= player.committed);
        player.stack += amount;
        player.committed -= amount;
        player.street_committed -= amount;
    }

    fn total_committed(&self) -> u32 {
        self.players[0].committed + self.players[1].committed
    }

    fn any_all_in(&self) -> bool {
        self.players[0].stack == 0 || self.players[1].stack == 0
    }

    fn advance_board(&mut self, next: Street) {
        let _burn = self.draw_top();
        let count = match next {
            Street::Preflop => 0,
            Street::Flop => 3,
            Street::Turn => 1,
            Street::River => 1,
        };
        for _ in 0..count {
            let card = self.draw_top();
            self.board[self.board_len as usize] = card;
            self.board_len += 1;
        }
        self.street = next;
    }

    fn start_street(&mut self, next: Street) {
        self.advance_board(next);
        self.phase = Phase::Betting(next);
        self.current_bet = 0;
        self.bet_units = 0;
        for player in &mut self.players {
            player.street_committed = 0;
        }
        self.needs_to_act = [true, true];
        self.current_player = Some(self.button.other());
    }

    fn finish_betting_round(&mut self) {
        if self.any_all_in() {
            self.run_out_and_showdown();
            return;
        }
        match self.street {
            Street::Preflop => self.start_street(Street::Flop),
            Street::Flop => self.start_street(Street::Turn),
            Street::Turn => self.start_street(Street::River),
            Street::River => {
                self.settle_showdown();
            }
        }
    }

    fn run_out_and_showdown(&mut self) {
        while let Some(next) = self.street.next() {
            self.advance_board(next);
        }
        self.settle_showdown();
    }

    fn finish_hand(&mut self, result: HandResult) {
        for player in &mut self.players {
            player.committed = 0;
            player.street_committed = 0;
        }
        self.current_bet = 0;
        self.bet_units = 0;
        self.needs_to_act = [false, false];
        self.current_player = None;
        self.phase = Phase::HandComplete;
        self.hand_result = Some(result);
    }

    fn settle_fold(&mut self, folder: Seat) -> HandResult {
        let winner = folder.other();
        self.players[folder.index()].folded = true;

        let winner_street = self.players[winner.index()].street_committed;
        let folder_street = self.players[folder.index()].street_committed;
        let excess = winner_street.saturating_sub(folder_street);
        self.refund_chips(winner, excess);

        let pot = self.total_committed();
        let mut awards = [0u32; 2];
        awards[winner.index()] = pot;
        self.players[winner.index()].stack += pot;

        let result = HandResult {
            hand_number: self.hand_number,
            pot,
            awards,
            folded: Some(folder),
            showdown: None,
            odd_chip: None,
        };
        self.finish_hand(result);
        result
    }

    fn settle_showdown(&mut self) -> HandResult {
        let board = self.board;
        let hand_zero = evaluate_showdown_hand(Seat::Zero, self.players[0].hole, board);
        let hand_one = evaluate_showdown_hand(Seat::One, self.players[1].hole, board);
        let pot = self.total_committed();
        let (awards, odd_chip) = if hand_zero.value == hand_one.value {
            split_awards(pot, self.button)
        } else if hand_zero.value > hand_one.value {
            ([pot, 0], None)
        } else {
            ([0, pot], None)
        };
        for (index, player) in self.players.iter_mut().enumerate() {
            player.stack += awards[index];
        }
        let result = HandResult {
            hand_number: self.hand_number,
            pot,
            awards,
            folded: None,
            showdown: Some(Showdown {
                board,
                hands: [hand_zero, hand_one],
            }),
            odd_chip,
        };
        self.finish_hand(result);
        result
    }

    fn start_next_hand_internal(&mut self, seed: u64) -> Result<Event, Reject> {
        if !self.is_hand_complete() {
            return Err(Reject::HandInProgress);
        }
        if self.is_match_over() {
            return Err(Reject::MatchOver);
        }
        let new_number = self.hand_number + 1;
        let new_button = self.button.other();
        let (deck, rng_state) = shuffled_deck_and_state(seed);
        self.begin_hand(new_number, seed, rng_state, new_button, deck);
        Ok(Event::NextHand {
            hand_number: new_number,
            button: new_button,
            seed,
        })
    }

    /// Starts the next hand after the current hand has settled.
    ///
    /// The button rotates to the other seat and the new hand is shuffled from
    /// `seed`. Stacks carry over from the previous hand.
    ///
    /// # Errors
    ///
    /// Returns [`Reject::HandInProgress`] if the current hand has not settled,
    /// and [`Reject::MatchOver`] if one seat has no chips left.
    pub fn start_next_hand(&mut self, seed: u64) -> Result<Event, Reject> {
        self.start_next_hand_internal(seed)
    }

    /// Applies an action for the current actor.
    ///
    /// After the hand settles, only [`Action::NextHand`] is accepted; it
    /// rotates the button and derives the next seed with [`hand_seed_for`].
    ///
    /// # Errors
    ///
    /// Returns [`Reject::HandComplete`] for a betting action after the hand
    /// settled, [`Reject::HandInProgress`] for [`Action::NextHand`] before the
    /// hand settles, [`Reject::MatchOver`] when no chips remain to start a
    /// next hand, and [`Reject::IllegalAction`] when the action is not in
    /// [`legal_actions`](Self::legal_actions). Rejected calls never mutate
    /// state.
    pub fn apply(&mut self, action: Action) -> Result<Event, Reject> {
        if self.is_hand_complete() {
            return match action {
                Action::NextHand => {
                    let next_number = self.hand_number + 1;
                    let seed = hand_seed_for(self.config.seed(), next_number);
                    self.start_next_hand_internal(seed)
                }
                _ => Err(Reject::HandComplete),
            };
        }
        if action == Action::NextHand {
            return Err(Reject::HandInProgress);
        }
        let seat = self.current_player.ok_or(Reject::HandComplete)?;
        self.apply_action(seat, action)
    }

    /// Applies `action` submitted on behalf of `seat`.
    ///
    /// [`Action::NextHand`] is not seat-specific and is forwarded directly to
    /// [`apply`](Self::apply); its `seat` argument is ignored.
    ///
    /// # Errors
    ///
    /// Returns [`Reject::WrongPlayer`] when `seat` is not the current actor,
    /// plus any rejection from [`apply`](Self::apply).
    pub fn apply_as(&mut self, seat: Seat, action: Action) -> Result<Event, Reject> {
        if action == Action::NextHand {
            return self.apply(action);
        }
        if self.is_hand_complete() {
            return Err(Reject::HandComplete);
        }
        let expected = self.current_player.ok_or(Reject::HandComplete)?;
        if expected != seat {
            return Err(Reject::WrongPlayer {
                expected,
                actual: seat,
            });
        }
        self.apply(action)
    }

    fn apply_action(&mut self, seat: Seat, action: Action) -> Result<Event, Reject> {
        if !self.legal_actions().contains(action) {
            return Err(Reject::IllegalAction { action });
        }
        let street = self.street;
        let opponent = seat.other();
        let bet_size = self.bet_size();

        match action {
            Action::Fold => {
                let result = self.settle_fold(seat);
                Ok(Event::Fold {
                    seat,
                    street,
                    result,
                })
            }
            Action::Check => {
                self.needs_to_act[seat.index()] = false;
                let street_complete = !self.needs_to_act[0] && !self.needs_to_act[1];
                if street_complete {
                    self.finish_betting_round();
                } else {
                    self.current_player = Some(opponent);
                }
                Ok(Event::Check {
                    seat,
                    street,
                    street_complete,
                })
            }
            Action::Call => {
                let to_call = self.to_call_for(seat);
                let stack = self.players[seat.index()].stack;
                let amount = to_call.min(stack);
                self.put_chips(seat, amount);
                self.needs_to_act[seat.index()] = false;
                let all_in = self.players[seat.index()].stack == 0;

                if amount < to_call {
                    let opponent_street = self.players[opponent.index()].street_committed;
                    let actor_street = self.players[seat.index()].street_committed;
                    let excess = opponent_street.saturating_sub(actor_street);
                    self.refund_chips(opponent, excess);
                    self.current_bet = actor_street;
                }

                if self.any_all_in() {
                    self.run_out_and_showdown();
                    Ok(Event::Call {
                        seat,
                        street,
                        amount,
                        all_in,
                        street_complete: true,
                    })
                } else {
                    let street_complete = !self.needs_to_act[0] && !self.needs_to_act[1];
                    if street_complete {
                        self.finish_betting_round();
                    } else {
                        self.current_player = Some(opponent);
                    }
                    Ok(Event::Call {
                        seat,
                        street,
                        amount,
                        all_in,
                        street_complete,
                    })
                }
            }
            Action::Bet => {
                self.put_chips(seat, bet_size);
                self.current_bet = self.players[seat.index()].street_committed;
                self.bet_units += 1;
                self.needs_to_act[seat.index()] = false;
                self.needs_to_act[opponent.index()] = true;
                self.current_player = Some(opponent);
                let all_in = self.players[seat.index()].stack == 0;
                Ok(Event::Bet {
                    seat,
                    street,
                    amount: bet_size,
                    to: self.current_bet,
                    all_in,
                })
            }
            Action::Raise => {
                let to_call = self.to_call_for(seat);
                let amount = to_call + bet_size;
                self.put_chips(seat, amount);
                self.current_bet = self.players[seat.index()].street_committed;
                self.bet_units += 1;
                self.needs_to_act[seat.index()] = false;
                self.needs_to_act[opponent.index()] = true;
                self.current_player = Some(opponent);
                let all_in = self.players[seat.index()].stack == 0;
                Ok(Event::Raise {
                    seat,
                    street,
                    amount,
                    to: self.current_bet,
                    all_in,
                })
            }
            Action::NextHand => Err(Reject::IllegalAction { action }),
        }
    }

    /// Returns the configuration this game was created with.
    #[must_use]
    pub const fn config(&self) -> &Config {
        &self.config
    }

    /// Returns the one-based hand number.
    #[must_use]
    pub const fn hand_number(&self) -> u32 {
        self.hand_number
    }

    /// Returns the shuffle seed recorded for the current hand.
    #[must_use]
    pub const fn hand_seed(&self) -> u64 {
        self.hand_seed
    }

    /// Returns the shuffle seed recorded for the current hand.
    ///
    /// Alias for [`hand_seed`](Self::hand_seed).
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.hand_seed
    }

    /// Returns the SplitMix64 state recorded after the canonical hand shuffle.
    #[must_use]
    pub const fn rng_state(&self) -> u64 {
        self.rng_state
    }

    /// Returns the button seat for the current hand.
    ///
    /// The button posts the small blind and acts first preflop.
    #[must_use]
    pub const fn button(&self) -> Seat {
        self.button
    }

    /// Returns the small-blind seat (the button in heads-up play).
    #[must_use]
    pub const fn small_blind_seat(&self) -> Seat {
        self.button
    }

    /// Returns the big-blind seat (the non-button).
    #[must_use]
    pub const fn big_blind_seat(&self) -> Seat {
        self.button.other()
    }

    /// Returns the configured `(small_blind, big_blind)`.
    #[must_use]
    pub const fn blinds(&self) -> (u32, u32) {
        (self.config.small_blind(), self.config.big_blind())
    }

    /// Returns the configured small blind.
    #[must_use]
    pub const fn small_blind(&self) -> u32 {
        self.config.small_blind()
    }

    /// Returns the configured big blind.
    #[must_use]
    pub const fn big_blind(&self) -> u32 {
        self.config.big_blind()
    }

    /// Returns the configured small bet (preflop and flop).
    #[must_use]
    pub const fn small_bet(&self) -> u32 {
        self.config.small_bet()
    }

    /// Returns the configured big bet (turn and river).
    #[must_use]
    pub const fn big_bet(&self) -> u32 {
        self.config.big_bet()
    }

    /// Returns the current (or final) street.
    #[must_use]
    pub const fn street(&self) -> Street {
        self.street
    }

    /// Returns the current phase.
    #[must_use]
    pub const fn phase(&self) -> Phase {
        self.phase
    }

    /// Returns `true` once the current hand has settled.
    #[must_use]
    pub const fn is_hand_complete(&self) -> bool {
        self.phase.is_complete()
    }

    /// Returns `true` once the current hand has settled.
    ///
    /// Alias for [`is_hand_complete`](Self::is_hand_complete).
    #[must_use]
    pub const fn is_complete(&self) -> bool {
        self.is_hand_complete()
    }

    /// Returns `true` when the hand is complete and one seat has no chips.
    #[must_use]
    pub const fn is_match_over(&self) -> bool {
        self.is_hand_complete() && (self.players[0].stack == 0 || self.players[1].stack == 0)
    }

    /// Returns `true` when the match is over.
    ///
    /// Alias for [`is_match_over`](Self::is_match_over).
    #[must_use]
    pub const fn is_match_complete(&self) -> bool {
        self.is_match_over()
    }

    /// Returns the seat holding all remaining chips once the match is over.
    #[must_use]
    pub const fn match_winner(&self) -> Option<Seat> {
        if self.is_match_over() {
            if self.players[0].stack > 0 {
                Some(Seat::Zero)
            } else if self.players[1].stack > 0 {
                Some(Seat::One)
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Returns the seat to act, or `None` when the hand is complete.
    #[must_use]
    pub const fn current_player(&self) -> Option<Seat> {
        self.current_player
    }

    /// Returns the live community cards (`0`, `3`, `4`, or `5` cards).
    #[must_use]
    pub fn board(&self) -> &[Card] {
        &self.board[..self.board_len as usize]
    }

    /// Returns the remaining deck in bottom-to-top order.
    ///
    /// This includes undealt cards only; burn cards and dealt cards have
    /// already been removed. Never include this in a masked view.
    #[must_use]
    pub const fn deck(&self) -> &Deck {
        &self.deck
    }

    /// Returns the remaining deck cards in bottom-to-top order.
    #[must_use]
    pub fn remaining_deck(&self) -> &[Card] {
        self.deck.cards()
    }

    /// Returns `seat`'s two hole cards.
    #[must_use]
    pub fn hole_cards(&self, seat: Seat) -> [Card; 2] {
        self.players[seat.index()].hole
    }

    /// Returns a snapshot of `seat`'s player state.
    #[must_use]
    pub fn player(&self, seat: Seat) -> Player {
        self.players[seat.index()]
    }

    /// Returns snapshots of both players indexed by seat.
    #[must_use]
    pub const fn players(&self) -> [Player; 2] {
        self.players
    }

    /// Returns `seat`'s stack (chips behind, excluding committed chips).
    #[must_use]
    pub const fn stack(&self, seat: Seat) -> u32 {
        self.players[seat.index()].stack
    }

    /// Returns both stacks indexed by seat.
    #[must_use]
    pub const fn stacks(&self) -> [u32; 2] {
        [self.players[0].stack, self.players[1].stack]
    }

    /// Returns chips `seat` has committed to the current hand's pot.
    #[must_use]
    pub const fn committed(&self, seat: Seat) -> u32 {
        self.players[seat.index()].committed
    }

    /// Returns the current pot (`committed[0] + committed[1]`).
    ///
    /// The pot is `0` after the hand settles; the awarded pot is recorded in
    /// [`HandResult::pot`].
    #[must_use]
    pub const fn pot(&self) -> u32 {
        self.players[0].committed + self.players[1].committed
    }

    /// Returns the highest amount committed on the current street.
    #[must_use]
    pub const fn current_bet(&self) -> u32 {
        self.current_bet
    }

    /// Returns the fixed-limit bet size for the current street.
    #[must_use]
    pub const fn bet_size(&self) -> u32 {
        match self.street {
            Street::Preflop | Street::Flop => self.config.small_bet(),
            Street::Turn | Street::River => self.config.big_bet(),
        }
    }

    /// Returns bet units used on the current street (opening bet/blind = 1).
    #[must_use]
    pub const fn bet_units(&self) -> u8 {
        self.bet_units
    }

    /// Returns the per-street cap on bet units.
    #[must_use]
    pub const fn max_raises(&self) -> u8 {
        self.config.max_raises()
    }

    /// Returns how much `seat` would need to put in to match the current bet.
    #[must_use]
    pub const fn to_call_for(&self, seat: Seat) -> u32 {
        self.current_bet
            .saturating_sub(self.players[seat.index()].street_committed)
    }

    /// Returns how much the seat to act must call, or `0` when nobody is to act.
    #[must_use]
    pub const fn to_call(&self) -> u32 {
        match self.current_player {
            Some(seat) => self.to_call_for(seat),
            None => 0,
        }
    }

    /// Returns a snapshot of the public betting state.
    #[must_use]
    pub const fn betting_state(&self) -> BettingState {
        BettingState {
            street: self.street,
            bet_size: self.bet_size(),
            current_bet: self.current_bet,
            to_call: self.to_call(),
            bet_units: self.bet_units,
            max_raises: self.config.max_raises(),
            street_committed: [
                self.players[0].street_committed,
                self.players[1].street_committed,
            ],
            needs_to_act: self.needs_to_act,
        }
    }

    /// Returns the legal actions for the current state.
    ///
    /// While a hand is in progress this is the active actor's action list in
    /// canonical order: fold, check or call, then bet or raise. After the hand
    /// settles it is `[NextHand]` when the match is still live and empty when
    /// the match is over.
    #[must_use]
    pub fn legal_actions(&self) -> LegalActions {
        if self.is_hand_complete() {
            if self.is_match_over() {
                return LegalActions::empty();
            }
            return LegalActions::single(Action::NextHand);
        }
        let Some(seat) = self.current_player else {
            return LegalActions::empty();
        };
        let mut list = LegalActions::empty();
        list.push(Action::Fold);

        let actor = &self.players[seat.index()];
        let opponent = &self.players[seat.other().index()];
        let to_call = self.current_bet.saturating_sub(actor.street_committed);
        let opponent_all_in = opponent.stack == 0;
        let bet_size = self.bet_size();

        if to_call == 0 {
            list.push(Action::Check);
            let can_add_bet = !opponent_all_in
                && self.bet_units < self.config.max_raises()
                && actor.stack >= bet_size;
            if can_add_bet {
                if self.street == Street::Preflop || self.current_bet > 0 {
                    list.push(Action::Raise);
                } else {
                    list.push(Action::Bet);
                }
            }
        } else {
            list.push(Action::Call);
            let can_raise = !opponent_all_in
                && self.bet_units < self.config.max_raises()
                && actor.stack >= to_call + bet_size;
            if can_raise {
                list.push(Action::Raise);
            }
        }
        list
    }

    /// Returns the settled hand result, or `None` while the hand is live.
    #[must_use]
    pub const fn hand_result(&self) -> Option<HandResult> {
        self.hand_result
    }

    /// Returns the settled hand result, or `None` while the hand is live.
    ///
    /// Alias for [`hand_result`](Self::hand_result).
    #[must_use]
    pub const fn result(&self) -> Option<HandResult> {
        self.hand_result
    }

    /// Returns the single winning seat of the settled hand, or `None` for a
    /// split pot or an unfinished hand.
    #[must_use]
    pub const fn winner(&self) -> Option<Seat> {
        match self.hand_result {
            Some(result) => result.winner(),
            None => None,
        }
    }

    /// Returns the winning seats of the settled hand indexed by seat.
    #[must_use]
    pub const fn winners(&self) -> [bool; 2] {
        match self.hand_result {
            Some(result) => result.winners(),
            None => [false, false],
        }
    }

    /// Returns a redacted snapshot of the game from `viewer`'s perspective.
    ///
    /// Opponent hole cards, the seed, RNG state, burn cards, and the
    /// remaining deck order are not stored in the returned view.
    #[must_use]
    pub fn masked_view(&self, viewer: Seat) -> MaskedView {
        MaskedView::build(self, viewer)
    }

    /// Returns the deterministic FNV-1a 64-bit hash of the complete state.
    ///
    /// The encoding includes all public and hidden state. See `docs/POKER.md`
    /// for the exact byte layout.
    #[must_use]
    pub fn state_hash(&self) -> u64 {
        game_state_hash(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn odd_chip_goes_to_non_button() {
        assert_eq!(split_awards(8, Seat::Zero), ([4, 4], None));
        assert_eq!(split_awards(7, Seat::Zero), ([3, 4], Some(Seat::One)));
        assert_eq!(split_awards(7, Seat::One), ([4, 3], Some(Seat::Zero)));
        assert_eq!(split_awards(1, Seat::Zero), ([0, 1], Some(Seat::One)));
        assert_eq!(split_awards(1, Seat::One), ([1, 0], Some(Seat::Zero)));
        assert_eq!(split_awards(9, Seat::Zero), ([4, 5], Some(Seat::One)));
    }

    #[test]
    fn hand_seed_for_hand_one_is_base_seed() {
        assert_eq!(hand_seed_for(0, 1), 0);
        assert_eq!(hand_seed_for(42, 1), 42);
        assert_eq!(hand_seed_for(42, 2), SplitMix64::new(42 ^ 2).next_u64());
    }

    #[test]
    fn evaluate_showdown_hand_uses_seven_cards() {
        use ldlt_cards::{Rank, Suit};
        let hole = [
            Card::new(Rank::Ace, Suit::Spades),
            Card::new(Rank::King, Suit::Spades),
        ];
        let board = [
            Card::new(Rank::Queen, Suit::Spades),
            Card::new(Rank::Jack, Suit::Spades),
            Card::new(Rank::Ten, Suit::Spades),
            Card::new(Rank::Two, Suit::Clubs),
            Card::new(Rank::Three, Suit::Diamonds),
        ];
        let hand = evaluate_showdown_hand(Seat::Zero, hole, board);
        assert_eq!(hand.seat, Seat::Zero);
        assert_eq!(
            hand.value.category(),
            crate::evaluate::HandCategory::StraightFlush
        );
        assert_eq!(hand.best_five.len(), 5);
    }
}
