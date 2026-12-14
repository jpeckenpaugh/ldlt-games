//! One tic-tac-toe round.
//!
//! A [`Round`] owns the 3×3 board, the active mark, the round status, and the
//! ply count. [`Round::place`] is the only mutator. It is total over its input
//! domain and leaves the state untouched on rejection.

use core::fmt;
use core::fmt::Write as _;

use crate::hash::Fnv1a64;

/// Number of squares on the board.
pub const BOARD_LEN: usize = 9;

/// A row-major square index in `0..8`.
pub type Square = u8;

/// The eight winning lines.
pub const WIN_LINES: [[Square; 3]; 8] = [
    [0, 1, 2],
    [3, 4, 5],
    [6, 7, 8],
    [0, 3, 6],
    [1, 4, 7],
    [2, 5, 8],
    [0, 4, 8],
    [2, 4, 6],
];

/// A player's mark.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    /// First player.
    X,
    /// Second player.
    O,
}

impl Mark {
    /// The other mark.
    pub const fn other(self) -> Self {
        match self {
            Self::X => Self::O,
            Self::O => Self::X,
        }
    }

    /// The printed glyph.
    pub const fn glyph(self) -> char {
        match self {
            Self::X => 'X',
            Self::O => 'O',
        }
    }

    /// The stable machine spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X => "X",
            Self::O => "O",
        }
    }

    /// The stable numeric encoding used by the state hash.
    pub const fn code(self) -> u8 {
        match self {
            Self::X => 1,
            Self::O => 2,
        }
    }
}

impl fmt::Display for Mark {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The state of one round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoundStatus {
    /// Squares remain and no line is complete.
    InProgress,
    /// `X` completed a line.
    XWins,
    /// `O` completed a line.
    OWins,
    /// The board is full with no line.
    Draw,
}

impl RoundStatus {
    /// Whether the round has finished.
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

impl fmt::Display for RoundStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Why a round move was rejected. Rejections never mutate the round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoundReject {
    /// The round is already over.
    RoundOver,
    /// The square is not in `0..8`.
    OutOfRange,
    /// The square already holds a mark.
    Occupied,
}

impl fmt::Display for RoundReject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::RoundOver => "round_over: the round is already finished",
            Self::OutOfRange => "out_of_range: square must be 0..8",
            Self::Occupied => "occupied: that square already holds a mark",
        })
    }
}

/// One deterministic tic-tac-toe round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Round {
    board: [Option<Mark>; BOARD_LEN],
    turn: Mark,
    status: RoundStatus,
    ply: u8,
    winning_line: Option<[Square; 3]>,
}

impl Round {
    /// A fresh round with `X` to move.
    pub const fn new() -> Self {
        Self::new_with_first(Mark::X)
    }

    /// A fresh round with the chosen opening mark.
    pub const fn new_with_first(first: Mark) -> Self {
        Self {
            board: [None; BOARD_LEN],
            turn: first,
            status: RoundStatus::InProgress,
            ply: 0,
            winning_line: None,
        }
    }

    /// The mark that moves next. This is still the last mover after a win.
    pub const fn turn(&self) -> Mark {
        self.turn
    }

    /// The current round status.
    pub const fn status(&self) -> RoundStatus {
        self.status
    }

    /// Number of marks placed this round.
    pub const fn ply(&self) -> u8 {
        self.ply
    }

    /// The completed winning line, if any.
    pub const fn winning_line(&self) -> Option<[Square; 3]> {
        self.winning_line
    }

    /// Read a square. Returns `None` for an empty square or an invalid index.
    pub const fn cell(&self, square: Square) -> Option<Mark> {
        if (square as usize) < BOARD_LEN {
            self.board[square as usize]
        } else {
            None
        }
    }

    /// Whether a `place` on this square would be accepted.
    pub fn is_legal(&self, square: Square) -> bool {
        (square as usize) < BOARD_LEN
            && self.status == RoundStatus::InProgress
            && self.board[square as usize].is_none()
    }

    /// Bit `i` is set when square `i` is legal.
    pub fn legal_mask(&self) -> u16 {
        let mut mask = 0;
        for square in 0..BOARD_LEN {
            if self.is_legal(square as Square) {
                mask |= 1 << square;
            }
        }
        mask
    }

    /// Place the active mark on a square.
    ///
    /// # Errors
    ///
    /// Returns [`RoundReject`] without changing the round when the move is
    /// illegal.
    pub fn place(&mut self, square: Square) -> Result<(), RoundReject> {
        if self.status.is_over() {
            return Err(RoundReject::RoundOver);
        }
        if (square as usize) >= BOARD_LEN {
            return Err(RoundReject::OutOfRange);
        }
        if self.board[square as usize].is_some() {
            return Err(RoundReject::Occupied);
        }

        self.board[square as usize] = Some(self.turn);
        self.ply += 1;

        if let Some(line) = find_win(&self.board, self.turn) {
            self.winning_line = Some(line);
            self.status = match self.turn {
                Mark::X => RoundStatus::XWins,
                Mark::O => RoundStatus::OWins,
            };
        } else if self.ply as usize == BOARD_LEN {
            self.status = RoundStatus::Draw;
        } else {
            self.turn = self.turn.other();
        }

        Ok(())
    }

    /// Start a fresh round.
    pub fn reset(&mut self) {
        *self = Self::new();
    }

    /// Deterministic hash of the round state.
    pub fn state_hash(&self) -> u64 {
        let mut hasher = Fnv1a64::new();
        let _ = writeln!(hasher, "game|lodolite-ttt|round|1");
        for cell in self.board {
            let _ = write!(
                hasher,
                "{}",
                match cell {
                    None => '.',
                    Some(mark) => mark.glyph(),
                }
            );
        }
        let _ = writeln!(
            hasher,
            "|turn|{}|status|{}|ply|{}",
            self.turn.as_str(),
            self.status.as_str(),
            self.ply
        );
        hasher.finish()
    }

    /// Write the numbered/occupied board.
    pub fn write_board(&self, out: &mut impl fmt::Write) -> fmt::Result {
        for row in 0..3 {
            for col in 0..3 {
                let square = row * 3 + col;
                match self.board[square] {
                    Some(mark) => write!(out, " {} ", mark.glyph())?,
                    None => write!(out, " {} ", square + 1)?,
                }
                if col < 2 {
                    write!(out, "|")?;
                }
            }
            writeln!(out)?;
            if row < 2 {
                writeln!(out, "---+---+---")?;
            }
        }
        Ok(())
    }

    /// Write a compact round report: board, turn, status, legal moves, hash.
    pub fn write_report(&self, out: &mut impl fmt::Write) -> fmt::Result {
        writeln!(out, "lodolite-ttt — round report")?;
        writeln!(out)?;
        self.write_board(out)?;
        writeln!(out)?;
        writeln!(out, "Status: {}", self.status)?;
        if self.status == RoundStatus::InProgress {
            writeln!(out, "Turn: {}", self.turn)?;
        } else {
            writeln!(out, "Turn: —")?;
        }
        writeln!(out, "Ply: {}/{}", self.ply, BOARD_LEN)?;

        if let Some(line) = self.winning_line {
            writeln!(
                out,
                "Winning line: {}-{}-{}",
                line[0] + 1,
                line[1] + 1,
                line[2] + 1
            )?;
        }

        write!(out, "Legal:")?;
        if self.status == RoundStatus::InProgress {
            for square in 0..BOARD_LEN {
                if self.is_legal(square as Square) {
                    write!(out, " {}", square + 1)?;
                }
            }
        } else {
            write!(out, " —")?;
        }
        writeln!(out)?;
        writeln!(out, "Round hash: 0x{:016x}", self.state_hash())?;
        Ok(())
    }
}

impl Default for Round {
    fn default() -> Self {
        Self::new()
    }
}

fn find_win(board: &[Option<Mark>; BOARD_LEN], mark: Mark) -> Option<[Square; 3]> {
    WIN_LINES.into_iter().find(|line| {
        line.iter()
            .all(|square| board[*square as usize] == Some(mark))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn play(moves: &[Square]) -> Round {
        let mut round = Round::new();
        for square in moves {
            round.place(*square).unwrap();
        }
        round
    }

    fn render(round: &Round) -> String {
        let mut text = String::new();
        round.write_report(&mut text).unwrap();
        text
    }

    #[test]
    fn new_round_is_x_turn_and_empty() {
        let round = Round::new();
        assert_eq!(round.turn(), Mark::X);
        assert_eq!(round.status(), RoundStatus::InProgress);
        assert_eq!(round.ply(), 0);
        assert_eq!(round.legal_mask(), 0b1_1111_1111);
        for square in 0..BOARD_LEN as Square {
            assert_eq!(round.cell(square), None);
        }
    }

    #[test]
    fn new_round_can_start_with_o() {
        let round = Round::new_with_first(Mark::O);
        assert_eq!(round.turn(), Mark::O);
        assert_eq!(round.status(), RoundStatus::InProgress);
        assert_eq!(round.ply(), 0);

        let mut round = round;
        round.place(4).unwrap();
        assert_eq!(round.cell(4), Some(Mark::O));
        assert_eq!(round.turn(), Mark::X);
    }

    #[test]
    fn turns_alternate_and_marks_are_placed() {
        let mut round = Round::new();
        round.place(4).unwrap();
        assert_eq!(round.cell(4), Some(Mark::X));
        assert_eq!(round.turn(), Mark::O);
        round.place(0).unwrap();
        assert_eq!(round.cell(0), Some(Mark::O));
        assert_eq!(round.turn(), Mark::X);
        assert_eq!(round.ply(), 2);
    }

    #[test]
    fn occupied_move_is_rejected_without_mutation() {
        let mut round = play(&[4]);
        let before = round;
        assert_eq!(round.place(4), Err(RoundReject::Occupied));
        assert_eq!(round, before);
    }

    #[test]
    fn out_of_range_is_rejected_without_mutation() {
        let mut round = Round::new();
        let before = round;
        assert_eq!(round.place(9), Err(RoundReject::OutOfRange));
        assert_eq!(round, before);
    }

    #[test]
    fn x_wins_top_row() {
        let round = play(&[0, 3, 1, 4, 2]);
        assert_eq!(round.status(), RoundStatus::XWins);
        assert_eq!(round.winning_line(), Some([0, 1, 2]));
        assert_eq!(round.ply(), 5);
        assert_eq!(round.turn(), Mark::X);
    }

    #[test]
    fn o_wins_diagonal() {
        let round = play(&[0, 4, 1, 2, 8, 6]);
        assert_eq!(round.status(), RoundStatus::OWins);
        assert_eq!(round.winning_line(), Some([2, 4, 6]));
    }

    #[test]
    fn full_board_without_line_is_a_draw() {
        // X O X
        // X O O
        // O X X
        let round = play(&[0, 1, 2, 4, 3, 5, 7, 6, 8]);
        assert_eq!(round.status(), RoundStatus::Draw);
        assert_eq!(round.winning_line(), None);
        assert_eq!(round.ply(), 9);
    }

    #[test]
    fn finished_round_rejects_place_until_reset() {
        let mut round = play(&[0, 3, 1, 4, 2]);
        let before = round;
        assert_eq!(round.place(8), Err(RoundReject::RoundOver));
        assert_eq!(round, before);

        round.reset();
        assert_eq!(round, Round::new());
    }

    #[test]
    fn reset_works_mid_round() {
        let mut round = play(&[4, 0]);
        round.reset();
        assert_eq!(round.status(), RoundStatus::InProgress);
        assert_eq!(round.ply(), 0);
        assert_eq!(round.turn(), Mark::X);
        assert_eq!(round.cell(4), None);
    }

    #[test]
    fn state_hash_is_deterministic_and_order_sensitive() {
        let first = play(&[4, 0, 8, 2]);
        let replay = play(&[4, 0, 8, 2]);
        let other = play(&[0, 4, 8, 2]);

        assert_eq!(first.state_hash(), replay.state_hash());
        assert_ne!(first.state_hash(), other.state_hash());
        assert_ne!(first.state_hash(), Round::new().state_hash());
    }

    #[test]
    fn legal_mask_tracks_occupied_squares() {
        let round = play(&[4, 0]);
        assert_eq!(round.legal_mask() & (1 << 4), 0);
        assert_eq!(round.legal_mask() & (1 << 0), 0);
        assert_ne!(round.legal_mask() & (1 << 8), 0);
    }

    #[test]
    fn board_and_report_render() {
        let round = play(&[0, 3, 1, 4, 2]);
        let mut board = String::new();
        round.write_board(&mut board).unwrap();
        assert!(board.contains('X'));
        assert!(board.contains('O'));

        let report = render(&round);
        assert!(report.contains("Status: x_wins"));
        assert!(report.contains("Winning line: 1-2-3"));
        assert!(report.contains("Round hash: 0x"));
    }

    #[test]
    fn draw_report_has_no_legal_moves() {
        let round = play(&[0, 1, 2, 4, 3, 5, 7, 6, 8]);
        let report = render(&round);
        assert!(report.contains("Status: draw"));
        assert!(report.contains("Legal: —"));
    }
}
