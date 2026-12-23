//! Game configuration: seed, shoe size, dealer rule, double-down, and cut card.

use core::fmt;

/// Minimum number of standard decks in a shoe.
pub const MIN_DECKS: u8 = 1;

/// Maximum number of standard decks in a shoe.
pub const MAX_DECKS: u8 = 8;

/// Default cut-card threshold: reshuffle before a hand when fewer than this
/// many cards remain in the shoe.
pub const DEFAULT_CUT_CARD: u16 = 26;

/// The dealer's soft-17 rule.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum DealerRule {
    /// Dealer stands on all 17s, including soft 17 (S17). This is the default.
    #[default]
    StandsOnSoft17,
    /// Dealer hits soft 17 (H17).
    HitsSoft17,
}

impl DealerRule {
    /// Returns `true` when the dealer hits soft 17.
    #[must_use]
    pub const fn hits_soft_17(self) -> bool {
        matches!(self, Self::HitsSoft17)
    }

    /// Returns the stable numeric encoding used by state hashing.
    const fn hash_code(self) -> u8 {
        match self {
            Self::StandsOnSoft17 => 0,
            Self::HitsSoft17 => 1,
        }
    }

    pub(crate) const fn code(self) -> u8 {
        self.hash_code()
    }
}

/// Errors from invalid [`GameConfig`] values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    /// The deck count is outside [`MIN_DECKS`]`..=`[`MAX_DECKS`].
    DecksOutOfRange(u8),
    /// The cut-card threshold is larger than the configured shoe.
    CutCardExceedsShoe {
        /// The rejected threshold.
        cut_card: u16,
        /// The total number of cards in the configured shoe.
        shoe_cards: u16,
    },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DecksOutOfRange(decks) => write!(
                f,
                "decks_out_of_range: {decks} is not in {MIN_DECKS}..={MAX_DECKS}"
            ),
            Self::CutCardExceedsShoe {
                cut_card,
                shoe_cards,
            } => write!(
                f,
                "cut_card_exceeds_shoe: {cut_card} is greater than {shoe_cards}"
            ),
        }
    }
}

/// Configuration for a deterministic Blackjack [`crate::Game`].
///
/// The default configuration is one deck, dealer stands on soft 17 (S17),
/// double down allowed, and a cut-card threshold of [`DEFAULT_CUT_CARD`].
///
/// ```
/// use ldlt_blackjack::{DealerRule, GameConfig};
///
/// let config = GameConfig::new(42)
///     .with_decks(6)
///     .with_dealer_rule(DealerRule::HitsSoft17)
///     .with_double_down(false)
///     .with_cut_card(52);
/// assert_eq!(config.seed(), 42);
/// assert_eq!(config.decks(), 6);
/// assert!(config.validate().is_ok());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GameConfig {
    seed: u64,
    decks: u8,
    dealer_rule: DealerRule,
    allow_double_down: bool,
    cut_card: u16,
}

impl GameConfig {
    /// Creates a configuration with the given seed and defaults: one deck,
    /// S17, double down allowed, and a cut-card threshold of
    /// [`DEFAULT_CUT_CARD`].
    ///
    /// The result is not validated until [`validate`](Self::validate) or
    /// [`Game::new`](crate::Game::new) is called, so builder methods may
    /// temporarily hold out-of-range values.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            seed,
            decks: MIN_DECKS,
            dealer_rule: DealerRule::StandsOnSoft17,
            allow_double_down: true,
            cut_card: DEFAULT_CUT_CARD,
        }
    }

    /// Returns the shoe shuffle seed.
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.seed
    }

    /// Returns the number of standard decks in the shoe.
    #[must_use]
    pub const fn decks(&self) -> u8 {
        self.decks
    }

    /// Returns the dealer soft-17 rule.
    #[must_use]
    pub const fn dealer_rule(&self) -> DealerRule {
        self.dealer_rule
    }

    /// Returns whether double down is allowed.
    #[must_use]
    pub const fn allow_double_down(&self) -> bool {
        self.allow_double_down
    }

    /// Returns the cut-card threshold in cards.
    #[must_use]
    pub const fn cut_card(&self) -> u16 {
        self.cut_card
    }

    /// Sets the number of standard decks (1..=8).
    #[must_use]
    pub const fn with_decks(mut self, decks: u8) -> Self {
        self.decks = decks;
        self
    }

    /// Sets the dealer soft-17 rule.
    #[must_use]
    pub const fn with_dealer_rule(mut self, dealer_rule: DealerRule) -> Self {
        self.dealer_rule = dealer_rule;
        self
    }

    /// Sets whether double down is allowed.
    #[must_use]
    pub const fn with_double_down(mut self, allow_double_down: bool) -> Self {
        self.allow_double_down = allow_double_down;
        self
    }

    /// Sets the cut-card threshold in cards.
    #[must_use]
    pub const fn with_cut_card(mut self, cut_card: u16) -> Self {
        self.cut_card = cut_card;
        self
    }

    /// Validates the configuration.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigError::DecksOutOfRange`] when `decks` is outside
    /// 1..=8, and [`ConfigError::CutCardExceedsShoe`] when `cut_card` is
    /// larger than `decks * 52`.
    pub fn validate(&self) -> Result<(), ConfigError> {
        if !(MIN_DECKS..=MAX_DECKS).contains(&self.decks) {
            return Err(ConfigError::DecksOutOfRange(self.decks));
        }
        let shoe_cards = u16::from(self.decks) * 52;
        if self.cut_card > shoe_cards {
            return Err(ConfigError::CutCardExceedsShoe {
                cut_card: self.cut_card,
                shoe_cards,
            });
        }
        Ok(())
    }

    pub(crate) fn dealer_rule_code(&self) -> u8 {
        self.dealer_rule.code()
    }
}

impl Default for GameConfig {
    fn default() -> Self {
        Self::new(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_are_documented_values() {
        let config = GameConfig::new(7);
        assert_eq!(config.seed(), 7);
        assert_eq!(config.decks(), 1);
        assert_eq!(config.dealer_rule(), DealerRule::StandsOnSoft17);
        assert!(config.allow_double_down());
        assert_eq!(config.cut_card(), DEFAULT_CUT_CARD);
        let default = GameConfig::default();
        assert_eq!(default.seed(), 0);
        assert_eq!(default.decks(), 1);
        assert_eq!(default.dealer_rule(), DealerRule::StandsOnSoft17);
        assert!(default.allow_double_down());
        assert_eq!(default.cut_card(), DEFAULT_CUT_CARD);
    }

    #[test]
    fn validation_bounds() {
        assert!(GameConfig::new(0).validate().is_ok());
        for decks in MIN_DECKS..=MAX_DECKS {
            let config = GameConfig::new(0)
                .with_decks(decks)
                .with_cut_card(u16::from(decks) * 52);
            assert!(config.validate().is_ok());
        }
        assert_eq!(
            GameConfig::new(0).with_decks(0).validate(),
            Err(ConfigError::DecksOutOfRange(0))
        );
        assert_eq!(
            GameConfig::new(0).with_decks(9).validate(),
            Err(ConfigError::DecksOutOfRange(9))
        );
        assert_eq!(
            GameConfig::new(0)
                .with_decks(1)
                .with_cut_card(53)
                .validate(),
            Err(ConfigError::CutCardExceedsShoe {
                cut_card: 53,
                shoe_cards: 52
            })
        );
    }

    #[test]
    fn dealer_rule_helpers() {
        assert!(!DealerRule::StandsOnSoft17.hits_soft_17());
        assert!(DealerRule::HitsSoft17.hits_soft_17());
        assert_eq!(DealerRule::default(), DealerRule::StandsOnSoft17);
        assert_eq!(DealerRule::StandsOnSoft17.code(), 0);
        assert_eq!(DealerRule::HitsSoft17.code(), 1);
    }

    #[test]
    fn error_messages_are_descriptive() {
        assert!(ConfigError::DecksOutOfRange(9)
            .to_string()
            .contains("decks_out_of_range"));
        assert!(ConfigError::CutCardExceedsShoe {
            cut_card: 99,
            shoe_cards: 52
        }
        .to_string()
        .contains("cut_card_exceeds_shoe"));
    }
}
