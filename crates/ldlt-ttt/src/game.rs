//! The best-of-N match state machine.
//!
//! A [`Game`] chains up to [`MAX_ROUNDS`] [`Round`]s. The format is chosen when
//! the game is constructed (default: best of 3). A player wins as soon as the
//! opponent cannot catch up; otherwise the higher round-win count after the
//! scheduled rounds wins, and equal wins are a draw.

use core::fmt;
use core::fmt::Write as _;

use crate::contract::contract_fingerprint;
use crate::hash::Fnv1a64;
use crate::round::{Mark, Round, RoundReject, RoundStatus, Square};

/// Smallest supported match length.
pub const MIN_ROUNDS: u8 = 1;

/// Largest supported match length.
pub const MAX_ROUNDS: u8 = 10;

/// Default match length.
pub const DEFAULT_ROUNDS: u8 = 3;

/// Invalid match configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    /// The requested number of rounds is outside `MIN_ROUNDS..=MAX_ROUNDS`.
    RoundsOutOfRange(u8),
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RoundsOutOfRange(rounds) => write!(
                f,
                "rounds_out_of_range: {rounds} is not in {MIN_ROUNDS}..={MAX_ROUNDS}"
            ),
        }
    }
}

/// The state of a match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchStatus {
    /// The match is still being played.
    InProgress,
    /// `X` won the match.
    XWins,
    /// `O` won the match.
    OWins,
    /// Equal round wins after the scheduled rounds.
    Draw,
}

impl MatchStatus {
    /// Whether the match has finished.
    pub const fn is_over(self) -> bool {
        !matches!(self, Self::InProgress)
    }

    /// The stable machine spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InProgress => "in_progress",
            Self::XWins => "x_wins",
            Self::OWins => "o_wins",
            Self::Draw => "draw",
        }
    }
}

impl fmt::Display for MatchStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A match-level action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// Place the active mark on the current round's board.
    Place(Square),
    /// Start the next round after the current one has finished.
    NextRound,
    /// Start a fresh match with the same number of rounds.
    Reset,
}

/// Why a match action was rejected. Rejections never mutate the game.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    /// The match is already finished.
    MatchOver,
    /// The current round is finished; call `next_round`.
    RoundOver,
    /// `next_round` was called before the current round finished.
    RoundInProgress,
    /// The square is not in `0..8`.
    OutOfRange,
    /// The square already holds a mark.
    Occupied,
}

impl From<RoundReject> for Reject {
    fn from(reject: RoundReject) -> Self {
        match reject {
            RoundReject::RoundOver => Self::RoundOver,
            RoundReject::OutOfRange => Self::OutOfRange,
            RoundReject::Occupied => Self::Occupied,
        }
    }
}

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::MatchOver => "match_over: the match is already finished",
            Self::RoundOver => "round_over: the round is finished; press n for the next round",
            Self::RoundInProgress => {
                "round_in_progress: finish the current round before starting the next"
            }
            Self::OutOfRange => "out_of_range: square must be 0..8",
            Self::Occupied => "occupied: that square already holds a mark",
        })
    }
}

/// A round-win scoreboard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Score {
    /// Round wins for `X`.
    pub x: u8,
    /// Round wins for `O`.
    pub o: u8,
    /// Drawn rounds.
    pub draws: u8,
}

impl Score {
    /// Total completed rounds.
    pub const fn played(self) -> u8 {
        self.x + self.o + self.draws
    }
}

/// A deterministic best-of-N tic-tac-toe match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Game {
    rounds: u8,
    round: Round,
    results: [Option<RoundStatus>; MAX_ROUNDS as usize],
    status: MatchStatus,
}

impl Game {
    fn from_rounds(rounds: u8) -> Self {
        Self {
            rounds,
            round: Round::new(),
            results: [None; MAX_ROUNDS as usize],
            status: MatchStatus::InProgress,
        }
    }

    /// Create a match with `rounds` scheduled rounds in `1..=10`.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigError::RoundsOutOfRange`] when the format is invalid.
    pub fn new(rounds: u8) -> Result<Self, ConfigError> {
        if !(MIN_ROUNDS..=MAX_ROUNDS).contains(&rounds) {
            return Err(ConfigError::RoundsOutOfRange(rounds));
        }
        Ok(Self::from_rounds(rounds))
    }

    /// The configured maximum number of rounds (1..=10).
    pub const fn rounds(&self) -> u8 {
        self.rounds
    }

    /// The current or last-played round.
    pub const fn round(&self) -> &Round {
        &self.round
    }

    /// The match status.
    pub const fn status(&self) -> MatchStatus {
        self.status
    }

    /// The round-win scoreboard.
    pub fn score(&self) -> Score {
        Score {
            x: self.x_wins(),
            o: self.o_wins(),
            draws: self.draws(),
        }
    }

    /// Results for the scheduled rounds. Unplayed rounds are `None`.
    pub fn results(&self) -> &[Option<RoundStatus>] {
        &self.results[..self.rounds as usize]
    }

    /// Number of completed rounds.
    pub fn completed_rounds(&self) -> u8 {
        self.results[..self.rounds as usize]
            .iter()
            .filter(|result| result.is_some())
            .count() as u8
    }

    /// Rounds left to play, or zero when the match is over.
    pub fn remaining_rounds(&self) -> u8 {
        if self.status.is_over() {
            0
        } else {
            self.rounds - self.completed_rounds()
        }
    }

    /// The current round number, or the last-played round number after the
    /// match ends.
    pub fn round_number(&self) -> u8 {
        let completed = self.completed_rounds();
        if self.status.is_over() || self.round.status().is_over() {
            completed
        } else {
            completed + 1
        }
    }

    /// The nominal strict-majority target. With drawn rounds, the match can
    /// clinch before this number is reached; use `status` for the actual end.
    pub const fn win_target(&self) -> u8 {
        self.rounds / 2 + 1
    }

    /// Whether the match has finished.
    pub const fn is_over(&self) -> bool {
        self.status.is_over()
    }

    /// Reset to a fresh match with a new number of rounds.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigError::RoundsOutOfRange`] and leaves the game unchanged
    /// when the format is invalid.
    pub fn reset_with_rounds(&mut self, rounds: u8) -> Result<(), ConfigError> {
        let next = Self::new(rounds)?;
        *self = next;
        Ok(())
    }

    /// Apply one match action.
    ///
    /// # Errors
    ///
    /// Returns [`Reject`] without changing the game when the action is illegal.
    pub fn apply(&mut self, action: Action) -> Result<(), Reject> {
        match action {
            Action::Place(square) => self.place(square),
            Action::NextRound => self.next_round(),
            Action::Reset => {
                *self = Self::from_rounds(self.rounds);
                Ok(())
            }
        }
    }

    fn place(&mut self, square: Square) -> Result<(), Reject> {
        if self.status.is_over() {
            return Err(Reject::MatchOver);
        }
        if self.round.status().is_over() {
            return Err(Reject::RoundOver);
        }

        self.round.place(square)?;

        if self.round.status().is_over() {
            let index = self.completed_rounds() as usize;
            debug_assert!(index < self.rounds as usize);
            if index < self.rounds as usize {
                self.results[index] = Some(self.round.status());
            }
            self.status = self.decide();
        }

        Ok(())
    }

    fn next_round(&mut self) -> Result<(), Reject> {
        if self.status.is_over() {
            return Err(Reject::MatchOver);
        }
        if self.round.status() == RoundStatus::InProgress {
            return Err(Reject::RoundInProgress);
        }

        let first = if self.completed_rounds().is_multiple_of(2) {
            Mark::X
        } else {
            Mark::O
        };
        self.round = Round::new_with_first(first);
        Ok(())
    }

    fn decide(&self) -> MatchStatus {
        let x = self.x_wins();
        let o = self.o_wins();
        let remaining = self.rounds - self.completed_rounds();

        if x > o.saturating_add(remaining) {
            MatchStatus::XWins
        } else if o > x.saturating_add(remaining) {
            MatchStatus::OWins
        } else if remaining == 0 {
            MatchStatus::Draw
        } else {
            MatchStatus::InProgress
        }
    }

    fn x_wins(&self) -> u8 {
        self.results[..self.rounds as usize]
            .iter()
            .filter(|result| **result == Some(RoundStatus::XWins))
            .count() as u8
    }

    fn o_wins(&self) -> u8 {
        self.results[..self.rounds as usize]
            .iter()
            .filter(|result| **result == Some(RoundStatus::OWins))
            .count() as u8
    }

    fn draws(&self) -> u8 {
        self.results[..self.rounds as usize]
            .iter()
            .filter(|result| **result == Some(RoundStatus::Draw))
            .count() as u8
    }

    /// Deterministic hash of the full match state.
    pub fn state_hash(&self) -> u64 {
        let mut hasher = Fnv1a64::new();
        let _ = writeln!(
            hasher,
            "game|lodolite-ttt|match|1|contract|0x{:016x}",
            contract_fingerprint()
        );
        let _ = writeln!(
            hasher,
            "rounds|{}|status|{}|played|{}",
            self.rounds,
            self.status.as_str(),
            self.completed_rounds()
        );
        for result in self.results {
            let _ = write!(
                hasher,
                "{}",
                match result {
                    None => '-',
                    Some(RoundStatus::InProgress) => '?',
                    Some(RoundStatus::XWins) => 'X',
                    Some(RoundStatus::OWins) => 'O',
                    Some(RoundStatus::Draw) => 'D',
                }
            );
        }
        let _ = writeln!(hasher, "|round|0x{:016x}", self.round.state_hash());
        hasher.finish()
    }

    /// Write a match report: format, score, round history, board, and hashes.
    pub fn write_report(&self, out: &mut impl fmt::Write) -> fmt::Result {
        let score = self.score();
        writeln!(out, "lodolite-ttt — match report")?;
        writeln!(out)?;
        if self.rounds == 1 {
            writeln!(out, "Format: best of 1 (one scheduled round)")?;
        } else {
            writeln!(
                out,
                "Format: best of {} (up to {} rounds)",
                self.rounds, self.rounds
            )?;
        }
        writeln!(out, "Status: {}", self.status)?;
        writeln!(
            out,
            "Round wins: X {} — {} O ({} draws)",
            score.x, score.o, score.draws
        )?;
        writeln!(
            out,
            "Rounds: {}/{} played",
            self.completed_rounds(),
            self.rounds
        )?;
        writeln!(out)?;

        for (index, result) in self.results[..self.rounds as usize].iter().enumerate() {
            match result {
                Some(result) => writeln!(out, "R{}: {}", index + 1, result)?,
                None => writeln!(out, "R{}: not played", index + 1)?,
            }
        }

        writeln!(out)?;
        self.round.write_board(out)?;
        writeln!(out)?;

        if self.status.is_over() {
            let result = match self.status {
                MatchStatus::XWins => "X wins the match",
                MatchStatus::OWins => "O wins the match",
                MatchStatus::Draw => "match drawn",
                MatchStatus::InProgress => unreachable!(),
            };
            writeln!(out, "Result: {result}")?;
        } else if self.round.status().is_over() {
            writeln!(
                out,
                "Round {} of {} complete — call next_round",
                self.round_number(),
                self.rounds
            )?;
            writeln!(out, "Rounds remaining: {}", self.remaining_rounds())?;
        } else {
            writeln!(
                out,
                "Round {} of {} — {} to move",
                self.round_number(),
                self.rounds,
                self.round.turn()
            )?;
            writeln!(out, "Rounds remaining: {}", self.remaining_rounds())?;
        }

        writeln!(out, "State hash: 0x{:016x}", self.state_hash())?;
        writeln!(out, "Contract:   0x{:016x}", contract_fingerprint())?;
        Ok(())
    }
}

impl Default for Game {
    fn default() -> Self {
        Self::from_rounds(DEFAULT_ROUNDS)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn x_round(game: &mut Game) {
        let moves: &[Square] = if game.round().turn() == Mark::X {
            &[0, 3, 1, 4, 2]
        } else {
            &[3, 0, 4, 1, 8, 2]
        };
        for square in moves {
            game.apply(Action::Place(*square)).unwrap();
        }
    }

    fn o_round(game: &mut Game) {
        let moves: &[Square] = if game.round().turn() == Mark::X {
            &[0, 4, 1, 2, 8, 6]
        } else {
            &[4, 0, 2, 1, 6]
        };
        for square in moves {
            game.apply(Action::Place(*square)).unwrap();
        }
    }

    fn draw_round(game: &mut Game) {
        for square in [0, 1, 2, 4, 3, 5, 7, 6, 8] {
            game.apply(Action::Place(square)).unwrap();
        }
    }

    fn next(game: &mut Game) {
        game.apply(Action::NextRound).unwrap();
    }

    fn render(game: &Game) -> String {
        let mut text = String::new();
        game.write_report(&mut text).unwrap();
        text
    }

    #[test]
    fn validates_rounds() {
        for rounds in [MIN_ROUNDS, 2, 3, 10] {
            assert!(Game::new(rounds).is_ok());
        }
        assert_eq!(Game::new(0), Err(ConfigError::RoundsOutOfRange(0)));
        assert_eq!(Game::new(11), Err(ConfigError::RoundsOutOfRange(11)));
    }

    #[test]
    fn default_is_three_rounds() {
        let game = Game::default();
        assert_eq!(game.rounds(), 3);
        assert_eq!(game.status(), MatchStatus::InProgress);
        assert_eq!(
            game.score(),
            Score {
                x: 0,
                o: 0,
                draws: 0
            }
        );
        assert_eq!(game.round_number(), 1);
        assert_eq!(game.round().turn(), Mark::X);
    }

    #[test]
    fn opening_player_alternates_each_round() {
        let mut game = Game::new(3).unwrap();
        assert_eq!(game.round().turn(), Mark::X);

        x_round(&mut game);
        next(&mut game);
        assert_eq!(game.round().turn(), Mark::O);

        draw_round(&mut game);
        next(&mut game);
        assert_eq!(game.round().turn(), Mark::X);
    }

    #[test]
    fn a_drawn_round_still_advances_the_opener() {
        let mut game = Game::new(3).unwrap();
        draw_round(&mut game);
        next(&mut game);
        assert_eq!(game.round().turn(), Mark::O);
    }

    #[test]
    fn x_takes_two_rounds_and_clinches() {
        let mut game = Game::new(3).unwrap();
        x_round(&mut game);
        assert_eq!(game.status(), MatchStatus::InProgress);
        assert_eq!(
            game.score(),
            Score {
                x: 1,
                o: 0,
                draws: 0
            }
        );

        next(&mut game);
        x_round(&mut game);

        assert_eq!(game.status(), MatchStatus::XWins);
        assert_eq!(
            game.score(),
            Score {
                x: 2,
                o: 0,
                draws: 0
            }
        );
        assert_eq!(game.completed_rounds(), 2);
        assert_eq!(
            game.results(),
            &[Some(RoundStatus::XWins), Some(RoundStatus::XWins), None]
        );
        assert_eq!(game.round_number(), 2);
        assert_eq!(game.remaining_rounds(), 0);
        assert_eq!(game.apply(Action::NextRound), Err(Reject::MatchOver));
        assert_eq!(game.apply(Action::Place(8)), Err(Reject::MatchOver));

        let report = render(&game);
        assert!(report.contains("R3: not played"));
        assert!(report.contains("X wins the match"));
    }

    #[test]
    fn x_o_x_plays_all_three_rounds() {
        let mut game = Game::new(3).unwrap();
        x_round(&mut game);
        next(&mut game);
        o_round(&mut game);
        assert_eq!(game.status(), MatchStatus::InProgress);
        next(&mut game);
        x_round(&mut game);

        assert_eq!(game.status(), MatchStatus::XWins);
        assert_eq!(
            game.score(),
            Score {
                x: 2,
                o: 1,
                draws: 0
            }
        );
        assert_eq!(game.completed_rounds(), 3);
    }

    #[test]
    fn x_o_draw_is_a_match_draw() {
        let mut game = Game::new(3).unwrap();
        x_round(&mut game);
        next(&mut game);
        o_round(&mut game);
        next(&mut game);
        draw_round(&mut game);

        assert_eq!(game.status(), MatchStatus::Draw);
        assert_eq!(
            game.score(),
            Score {
                x: 1,
                o: 1,
                draws: 1
            }
        );
        assert_eq!(game.completed_rounds(), 3);
        assert!(render(&game).contains("match drawn"));
    }

    #[test]
    fn x_with_two_drawn_rounds_wins_by_majority() {
        let mut game = Game::new(3).unwrap();
        x_round(&mut game);
        next(&mut game);
        draw_round(&mut game);
        next(&mut game);
        draw_round(&mut game);

        assert_eq!(game.status(), MatchStatus::XWins);
        assert_eq!(
            game.score(),
            Score {
                x: 1,
                o: 0,
                draws: 2
            }
        );
        assert_eq!(game.completed_rounds(), 3);
    }

    #[test]
    fn three_draws_are_a_match_draw() {
        let mut game = Game::new(3).unwrap();
        draw_round(&mut game);
        next(&mut game);
        draw_round(&mut game);
        next(&mut game);
        draw_round(&mut game);

        assert_eq!(game.status(), MatchStatus::Draw);
        assert_eq!(
            game.score(),
            Score {
                x: 0,
                o: 0,
                draws: 3
            }
        );
    }

    #[test]
    fn next_round_requires_a_finished_round() {
        let mut game = Game::new(3).unwrap();
        assert_eq!(game.apply(Action::NextRound), Err(Reject::RoundInProgress));
    }

    #[test]
    fn place_after_round_requires_next_round() {
        let mut game = Game::new(3).unwrap();
        x_round(&mut game);
        assert_eq!(game.apply(Action::Place(8)), Err(Reject::RoundOver));
    }

    #[test]
    fn reset_preserves_rounds() {
        let mut game = Game::new(10).unwrap();
        x_round(&mut game);
        game.apply(Action::Reset).unwrap();
        assert_eq!(game.rounds(), 10);
        assert_eq!(game.status(), MatchStatus::InProgress);
        assert_eq!(game.completed_rounds(), 0);
        assert_eq!(game.round_number(), 1);
        assert_eq!(game.round().turn(), Mark::X);
    }

    #[test]
    fn reset_with_rounds_changes_format() {
        let mut game = Game::new(3).unwrap();
        x_round(&mut game);
        game.reset_with_rounds(10).unwrap();
        assert_eq!(game.rounds(), 10);
        assert_eq!(game.status(), MatchStatus::InProgress);
        assert_eq!(game.completed_rounds(), 0);
        assert_eq!(game.round().turn(), Mark::X);

        let before = game;
        assert_eq!(
            game.reset_with_rounds(0),
            Err(ConfigError::RoundsOutOfRange(0))
        );
        assert_eq!(game, before);
    }

    #[test]
    fn one_round_match() {
        let mut win = Game::new(1).unwrap();
        x_round(&mut win);
        assert_eq!(win.status(), MatchStatus::XWins);
        assert_eq!(win.completed_rounds(), 1);

        let mut draw = Game::new(1).unwrap();
        draw_round(&mut draw);
        assert_eq!(draw.status(), MatchStatus::Draw);
    }

    #[test]
    fn two_round_match_uses_majority() {
        let mut majority = Game::new(2).unwrap();
        x_round(&mut majority);
        next(&mut majority);
        draw_round(&mut majority);
        assert_eq!(majority.status(), MatchStatus::XWins);
        assert_eq!(
            majority.score(),
            Score {
                x: 1,
                o: 0,
                draws: 1
            }
        );

        let mut split = Game::new(2).unwrap();
        x_round(&mut split);
        next(&mut split);
        o_round(&mut split);
        assert_eq!(split.status(), MatchStatus::Draw);
        assert_eq!(
            split.score(),
            Score {
                x: 1,
                o: 1,
                draws: 0
            }
        );
    }

    #[test]
    fn ten_round_match_clinches_at_six_wins() {
        let mut game = Game::new(10).unwrap();
        for round in 1..=6 {
            x_round(&mut game);
            if round < 6 {
                assert_eq!(game.status(), MatchStatus::InProgress);
                next(&mut game);
            }
        }

        assert_eq!(game.status(), MatchStatus::XWins);
        assert_eq!(
            game.score(),
            Score {
                x: 6,
                o: 0,
                draws: 0
            }
        );
        assert_eq!(game.completed_rounds(), 6);
        assert_eq!(game.round_number(), 6);
        assert_eq!(game.remaining_rounds(), 0);
        assert_eq!(game.results()[6], None);
    }

    #[test]
    fn ten_round_match_can_clinch_early_with_draws() {
        let mut game = Game::new(10).unwrap();
        for _ in 0..5 {
            x_round(&mut game);
            next(&mut game);
        }
        assert_eq!(game.status(), MatchStatus::InProgress);

        draw_round(&mut game);
        assert_eq!(game.status(), MatchStatus::XWins);
        assert_eq!(
            game.score(),
            Score {
                x: 5,
                o: 0,
                draws: 1
            }
        );
        assert_eq!(game.completed_rounds(), 6);
        assert_eq!(game.remaining_rounds(), 0);
    }

    #[test]
    fn state_hash_is_deterministic_and_includes_format() {
        let one = Game::new(1).unwrap();
        let two = Game::new(2).unwrap();
        assert_ne!(one.state_hash(), two.state_hash());

        let mut first = Game::new(3).unwrap();
        x_round(&mut first);
        let mut replay = Game::new(3).unwrap();
        x_round(&mut replay);
        assert_eq!(first.state_hash(), replay.state_hash());

        next(&mut first);
        assert_ne!(first.state_hash(), replay.state_hash());
    }

    #[test]
    fn report_renders_format_score_and_history() {
        let mut game = Game::new(10).unwrap();
        x_round(&mut game);
        let report = render(&game);
        assert!(report.contains("Format: best of 10"));
        assert!(report.contains("Round wins: X 1 — 0 O (0 draws)"));
        assert!(report.contains("R1: x_wins"));
        assert!(report.contains("R2: not played"));
        assert!(report.contains("Round 1 of 10 complete — call next_round"));
        assert!(report.contains("State hash: 0x"));
        assert!(report.contains("Contract:   0x"));
    }
}
