//! Game configuration, validation, and setup errors.

use core::fmt;

use ldlt_cards::Card;

/// Default starting stack for each seat: 200 chips (100 big blinds at the
/// default 1/2 blinds).
pub const DEFAULT_STARTING_STACK: u32 = 200;

/// Default small blind posted by the button: 1 chip.
pub const DEFAULT_SMALL_BLIND: u32 = 1;

/// Default big blind posted by the other seat: 2 chips.
pub const DEFAULT_BIG_BLIND: u32 = 2;

/// Default fixed-limit small bet used preflop and on the flop: 1 chip.
pub const DEFAULT_SMALL_BET: u32 = 1;

/// Default fixed-limit big bet used on the turn and river: 2 chips.
pub const DEFAULT_BIG_BET: u32 = 2;

/// Default per-street cap on bet units, counting the opening blind/bet:
/// 4 units total (the opening bet plus at most three raises).
pub const DEFAULT_MAX_RAISES: u8 = 4;

/// Errors from invalid [`Config`] values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConfigError {
    /// The small blind is zero.
    SmallBlindZero,
    /// The big blind is zero.
    BigBlindZero,
    /// The small blind is larger than the big blind.
    SmallBlindExceedsBigBlind {
        /// The rejected small blind.
        small_blind: u32,
        /// The configured big blind.
        big_blind: u32,
    },
    /// The small bet is zero.
    SmallBetZero,
    /// The big bet is zero.
    BigBetZero,
    /// The small bet is larger than the big bet.
    SmallBetExceedsBigBet {
        /// The rejected small bet.
        small_bet: u32,
        /// The configured big bet.
        big_bet: u32,
    },
    /// The starting stack cannot cover the big blind.
    StartingStackBelowBigBlind {
        /// The rejected starting stack.
        starting_stack: u32,
        /// The configured big blind.
        big_blind: u32,
    },
    /// The per-street bet-unit cap is zero.
    MaxRaisesZero,
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SmallBlindZero => f.write_str("small_blind_zero"),
            Self::BigBlindZero => f.write_str("big_blind_zero"),
            Self::SmallBlindExceedsBigBlind {
                small_blind,
                big_blind,
            } => write!(
                f,
                "small_blind_exceeds_big_blind: {small_blind} > {big_blind}"
            ),
            Self::SmallBetZero => f.write_str("small_bet_zero"),
            Self::BigBetZero => f.write_str("big_bet_zero"),
            Self::SmallBetExceedsBigBet { small_bet, big_bet } => {
                write!(f, "small_bet_exceeds_big_bet: {small_bet} > {big_bet}")
            }
            Self::StartingStackBelowBigBlind {
                starting_stack,
                big_blind,
            } => write!(
                f,
                "starting_stack_below_big_blind: {starting_stack} < {big_blind}"
            ),
            Self::MaxRaisesZero => f.write_str("max_raises_zero"),
        }
    }
}

/// Errors from explicit deck or permutation setup.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SetupError {
    /// The configuration was invalid.
    Config(ConfigError),
    /// The supplied deck or permutation did not contain exactly 52 cards.
    DeckLength {
        /// The number of cards supplied.
        len: usize,
    },
    /// The supplied deck or permutation repeated a card.
    DuplicateCard(Card),
}

impl fmt::Display for SetupError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Config(error) => write!(f, "{error}"),
            Self::DeckLength { len } => write!(f, "deck_length: expected 52, got {len}"),
            Self::DuplicateCard(card) => write!(f, "duplicate_card: {card}"),
        }
    }
}

impl From<ConfigError> for SetupError {
    fn from(error: ConfigError) -> Self {
        Self::Config(error)
    }
}

/// Configuration for a deterministic heads-up fixed-limit Hold'em match.
///
/// Defaults are:
///
/// - `starting_stack = 200`
/// - `small_blind = 1`, `big_blind = 2`
/// - `small_bet = 1`, `big_bet = 2`
/// - `max_raises = 4` bet units per street
///
/// The configuration is not validated until [`validate`](Self::validate),
/// [`Game::new`](crate::Game::new), [`Game::from_deck`](crate::Game::from_deck),
/// or [`Game::from_permutation`](crate::Game::from_permutation) is called, so
/// builder methods may temporarily hold invalid values.
///
/// ```
/// use ldlt_poker::Config;
///
/// let config = Config::new(42)
///     .with_starting_stack(100)
///     .with_blinds(1, 2)
///     .with_bets(2, 4)
///     .with_max_raises(3);
/// assert_eq!(config.seed(), 42);
/// assert_eq!(config.small_bet(), 2);
/// assert!(config.validate().is_ok());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Config {
    seed: u64,
    starting_stack: u32,
    small_blind: u32,
    big_blind: u32,
    small_bet: u32,
    big_bet: u32,
    max_raises: u8,
}

impl Config {
    /// Creates a configuration with the given seed and all defaults.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            seed,
            starting_stack: DEFAULT_STARTING_STACK,
            small_blind: DEFAULT_SMALL_BLIND,
            big_blind: DEFAULT_BIG_BLIND,
            small_bet: DEFAULT_SMALL_BET,
            big_bet: DEFAULT_BIG_BET,
            max_raises: DEFAULT_MAX_RAISES,
        }
    }

    /// Returns the base seed. Hand 1 is shuffled with this seed directly.
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.seed
    }

    /// Returns each seat's starting stack in chips.
    #[must_use]
    pub const fn starting_stack(&self) -> u32 {
        self.starting_stack
    }

    /// Returns the small blind posted by the button each hand.
    #[must_use]
    pub const fn small_blind(&self) -> u32 {
        self.small_blind
    }

    /// Returns the big blind posted by the non-button each hand.
    #[must_use]
    pub const fn big_blind(&self) -> u32 {
        self.big_blind
    }

    /// Returns the fixed-limit small bet (preflop and flop).
    #[must_use]
    pub const fn small_bet(&self) -> u32 {
        self.small_bet
    }

    /// Returns the fixed-limit big bet (turn and river).
    #[must_use]
    pub const fn big_bet(&self) -> u32 {
        self.big_bet
    }

    /// Returns the per-street cap on bet units.
    ///
    /// The preflop big blind counts as unit one and an opening postflop bet
    /// counts as unit one. The default of 4 therefore allows at most three
    /// raises after the opening bet/blind: four bet units total on a street.
    #[must_use]
    pub const fn max_raises(&self) -> u8 {
        self.max_raises
    }

    /// Sets each seat's starting stack.
    #[must_use]
    pub const fn with_starting_stack(mut self, starting_stack: u32) -> Self {
        self.starting_stack = starting_stack;
        self
    }

    /// Sets the small and big blinds.
    #[must_use]
    pub const fn with_blinds(mut self, small_blind: u32, big_blind: u32) -> Self {
        self.small_blind = small_blind;
        self.big_blind = big_blind;
        self
    }

    /// Sets the small and big fixed-limit bet amounts.
    #[must_use]
    pub const fn with_bets(mut self, small_bet: u32, big_bet: u32) -> Self {
        self.small_bet = small_bet;
        self.big_bet = big_bet;
        self
    }

    /// Sets the per-street cap on bet units (including the opening bet/blind).
    #[must_use]
    pub const fn with_max_raises(mut self, max_raises: u8) -> Self {
        self.max_raises = max_raises;
        self
    }

    /// Validates the configuration.
    ///
    /// # Errors
    ///
    /// Returns:
    ///
    /// - [`ConfigError::SmallBlindZero`] or [`ConfigError::BigBlindZero`] when
    ///   a blind is zero,
    /// - [`ConfigError::SmallBlindExceedsBigBlind`] when `small_blind > big_blind`,
    /// - [`ConfigError::SmallBetZero`] or [`ConfigError::BigBetZero`] when a
    ///   bet is zero,
    /// - [`ConfigError::SmallBetExceedsBigBet`] when `small_bet > big_bet`,
    /// - [`ConfigError::StartingStackBelowBigBlind`] when
    ///   `starting_stack < big_blind`,
    /// - [`ConfigError::MaxRaisesZero`] when `max_raises == 0`.
    pub fn validate(&self) -> Result<(), ConfigError> {
        if self.small_blind == 0 {
            return Err(ConfigError::SmallBlindZero);
        }
        if self.big_blind == 0 {
            return Err(ConfigError::BigBlindZero);
        }
        if self.small_blind > self.big_blind {
            return Err(ConfigError::SmallBlindExceedsBigBlind {
                small_blind: self.small_blind,
                big_blind: self.big_blind,
            });
        }
        if self.small_bet == 0 {
            return Err(ConfigError::SmallBetZero);
        }
        if self.big_bet == 0 {
            return Err(ConfigError::BigBetZero);
        }
        if self.small_bet > self.big_bet {
            return Err(ConfigError::SmallBetExceedsBigBet {
                small_bet: self.small_bet,
                big_bet: self.big_bet,
            });
        }
        if self.starting_stack < self.big_blind {
            return Err(ConfigError::StartingStackBelowBigBlind {
                starting_stack: self.starting_stack,
                big_blind: self.big_blind,
            });
        }
        if self.max_raises == 0 {
            return Err(ConfigError::MaxRaisesZero);
        }
        Ok(())
    }
}

impl Default for Config {
    fn default() -> Self {
        Self::new(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_are_documented_values() {
        let config = Config::new(7);
        assert_eq!(config.seed(), 7);
        assert_eq!(config.starting_stack(), 200);
        assert_eq!(config.small_blind(), 1);
        assert_eq!(config.big_blind(), 2);
        assert_eq!(config.small_bet(), 1);
        assert_eq!(config.big_bet(), 2);
        assert_eq!(config.max_raises(), 4);
        assert!(config.validate().is_ok());

        let default = Config::default();
        assert_eq!(default, Config::new(0));
    }

    #[test]
    fn builders_update_fields() {
        let config = Config::new(99)
            .with_starting_stack(300)
            .with_blinds(2, 4)
            .with_bets(4, 8)
            .with_max_raises(3);
        assert_eq!(config.seed(), 99);
        assert_eq!(config.starting_stack(), 300);
        assert_eq!(config.small_blind(), 2);
        assert_eq!(config.big_blind(), 4);
        assert_eq!(config.small_bet(), 4);
        assert_eq!(config.big_bet(), 8);
        assert_eq!(config.max_raises(), 3);
        assert!(config.validate().is_ok());
    }

    #[test]
    fn validation_reports_each_error() {
        assert_eq!(
            Config::new(0).with_blinds(0, 2).validate(),
            Err(ConfigError::SmallBlindZero)
        );
        assert_eq!(
            Config::new(0).with_blinds(1, 0).validate(),
            Err(ConfigError::BigBlindZero)
        );
        assert_eq!(
            Config::new(0).with_blinds(3, 2).validate(),
            Err(ConfigError::SmallBlindExceedsBigBlind {
                small_blind: 3,
                big_blind: 2
            })
        );
        assert_eq!(
            Config::new(0).with_bets(0, 2).validate(),
            Err(ConfigError::SmallBetZero)
        );
        assert_eq!(
            Config::new(0).with_bets(1, 0).validate(),
            Err(ConfigError::BigBetZero)
        );
        assert_eq!(
            Config::new(0).with_bets(3, 2).validate(),
            Err(ConfigError::SmallBetExceedsBigBet {
                small_bet: 3,
                big_bet: 2
            })
        );
        assert_eq!(
            Config::new(0).with_starting_stack(1).validate(),
            Err(ConfigError::StartingStackBelowBigBlind {
                starting_stack: 1,
                big_blind: 2
            })
        );
        assert_eq!(
            Config::new(0).with_max_raises(0).validate(),
            Err(ConfigError::MaxRaisesZero)
        );
        assert!(Config::new(0).with_starting_stack(2).validate().is_ok());
    }

    #[test]
    fn error_messages_are_descriptive() {
        assert!(ConfigError::SmallBlindZero
            .to_string()
            .contains("small_blind"));
        assert!(ConfigError::MaxRaisesZero
            .to_string()
            .contains("max_raises"));
        assert!(SetupError::DeckLength { len: 51 }
            .to_string()
            .contains("expected 52"));
        let card = Card::from_index(0).unwrap();
        assert!(SetupError::DuplicateCard(card)
            .to_string()
            .contains("duplicate_card"));
        assert_eq!(
            SetupError::from(ConfigError::BigBetZero),
            SetupError::Config(ConfigError::BigBetZero)
        );
    }
}
