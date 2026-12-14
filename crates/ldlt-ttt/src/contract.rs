//! Self-describing match contract.
//!
//! The contract is declared once and projected three ways:
//!
//! - [`write_manifest`] — the canonical, line-oriented machine-readable shape.
//! - [`write_help`] — a short player-facing summary.
//! - [`write_manual`] — the full manual, generated from the same declarations.
//!
//! The contract fingerprint hashes the manifest plus every declared action and
//! argument. It identifies shape, not build: two hosts agree on the game and
//! action vocabulary before exchanging a single move.

use core::fmt;
use core::fmt::Write as _;

use crate::game::{DEFAULT_ROUNDS, MAX_ROUNDS, MIN_ROUNDS};
use crate::hash::Fnv1a64;

/// ABI version for the contract and action vocabulary.
pub const ABI_VERSION: u32 = 2;

/// Stable machine name.
pub const GAME_NAME: &str = "lodolite-ttt";

/// Stable variant name.
pub const VARIANT: &str = "best-of-n";

/// Crate version, announced by the manual but excluded from the fingerprint.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Action id for `place`.
pub const ACTION_PLACE: u8 = 1;

/// Action id for `next_round`.
pub const ACTION_NEXT_ROUND: u8 = 2;

/// Action id for `reset`.
pub const ACTION_RESET: u8 = 3;

/// Canonical manifest. This text is the contract's source of truth.
///
/// Keep lines append-only within an ABI version. The fingerprint covers this
/// exact text and the action declarations below.
pub const MANIFEST: &str = "\
schema|contract|1
abi|2
game|lodolite-ttt
variant|best-of-n
version|2
seats|2
players|X,O
turn_mode|alternating
visibility|open
board|3x3
squares|0..8
rounds_min|1
rounds_max|10
rounds_default|3
opening|X_first_then_alternate
clinch|opponent_cannot_catch_up
draw|equal_wins_after_all_rounds
tiebreak|none
states|in_progress,x_wins,o_wins,draw
round_states|in_progress,x_wins,o_wins,draw
rejections|match_over,round_over,round_in_progress,out_of_range,occupied
actions|place,next_round,reset
state_hash|fnv1a64
";

/// One declared argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgSpec {
    /// Argument name.
    pub name: &'static str,
    /// Inclusive minimum.
    pub min: i16,
    /// Inclusive maximum.
    pub max: i16,
    /// Whether the argument is required.
    pub required: bool,
}

/// One declared action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ActionSpec {
    /// Stable numeric id.
    pub id: u8,
    /// Stable programmatic name.
    pub name: &'static str,
    /// Human display label.
    pub label: &'static str,
    /// Optional host key hint.
    pub key: &'static str,
    /// Declared arguments.
    pub args: &'static [ArgSpec],
}

const SQUARE_ARG: ArgSpec = ArgSpec {
    name: "square",
    min: 0,
    max: 8,
    required: true,
};

/// Every action the machine accepts.
pub const ACTIONS: &[ActionSpec] = &[
    ActionSpec {
        id: ACTION_PLACE,
        name: "place",
        label: "Place the current mark",
        key: "0-8",
        args: &[SQUARE_ARG],
    },
    ActionSpec {
        id: ACTION_NEXT_ROUND,
        name: "next_round",
        label: "Start the next round",
        key: "n",
        args: &[],
    },
    ActionSpec {
        id: ACTION_RESET,
        name: "reset",
        label: "Start a new match",
        key: "r",
        args: &[],
    },
];

/// The declared game shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Contract {
    /// Stable machine name.
    pub game: &'static str,
    /// Stable variant name.
    pub variant: &'static str,
    /// Contract ABI version.
    pub abi: u32,
    /// Canonical manifest text.
    pub manifest: &'static str,
    /// Declared actions.
    pub actions: &'static [ActionSpec],
    /// Minimum configured rounds.
    pub rounds_min: u8,
    /// Maximum configured rounds.
    pub rounds_max: u8,
    /// Default configured rounds.
    pub rounds_default: u8,
}

/// The lodolite-ttt contract.
pub const CONTRACT: Contract = Contract {
    game: GAME_NAME,
    variant: VARIANT,
    abi: ABI_VERSION,
    manifest: MANIFEST,
    actions: ACTIONS,
    rounds_min: MIN_ROUNDS,
    rounds_max: MAX_ROUNDS,
    rounds_default: DEFAULT_ROUNDS,
};

impl Contract {
    /// FNV-1a over the manifest plus every action and argument declaration.
    pub fn fingerprint(&self) -> u64 {
        let mut hasher = Fnv1a64::new();
        let _ = hasher.write_str(self.manifest);
        for action in self.actions {
            let _ = writeln!(
                hasher,
                "action|{}|{}|{}|{}",
                action.id, action.name, action.label, action.key
            );
            for arg in action.args {
                let _ = writeln!(
                    hasher,
                    "arg|{}|{}|{}|{}|{}",
                    action.name, arg.name, arg.min, arg.max, arg.required
                );
            }
        }
        hasher.finish()
    }

    /// Write the canonical machine-readable manifest plus its fingerprint.
    pub fn write_manifest(&self, out: &mut impl fmt::Write) -> fmt::Result {
        for line in self.manifest.lines() {
            writeln!(out, "{line}")?;
        }
        writeln!(out, "fingerprint|0x{:016x}", self.fingerprint())
    }

    /// Write the short player-facing help text.
    pub fn write_help(&self, out: &mut impl fmt::Write) -> fmt::Result {
        writeln!(
            out,
            "{} {} — deterministic no_std tic-tac-toe match",
            self.game, VERSION
        )?;
        writeln!(out)?;
        writeln!(out, "ABI: {}", self.abi)?;
        writeln!(
            out,
            "Format: best of 1..={} rounds (default {})",
            self.rounds_max, self.rounds_default
        )?;
        writeln!(out, "Opening: X in round 1, then alternates each round")?;
        writeln!(out, "Contract fingerprint: 0x{:016x}", self.fingerprint())?;
        writeln!(out)?;
        writeln!(out, "Commands:")?;
        for action in self.actions {
            writeln!(
                out,
                "  {} — {} (`{}`)",
                action.label, action.key, action.name
            )?;
        }
        writeln!(out, "  1-9 — place on the numbered square")?;
        writeln!(
            out,
            "  b — board, h — help, m — manual, c — contract, q — quit"
        )?;
        writeln!(out)?;
        writeln!(
            out,
            "A player wins when the opponent cannot catch up; equal round wins"
        )?;
        writeln!(out, "after the scheduled rounds are a draw.")?;
        writeln!(out)?;
        writeln!(out, "See `--manual` for the full contract and rules.")
    }

    /// Write the full self-describing instruction manual.
    pub fn write_manual(&self, out: &mut impl fmt::Write) -> fmt::Result {
        writeln!(out, "# {} — machine manual", self.game)?;
        writeln!(out)?;
        writeln!(
            out,
            "A deterministic, allocation-free `no_std` Rust state machine for a"
        )?;
        writeln!(
            out,
            "best-of-N tic-tac-toe match. Each round is a fixed 3×3 board; the"
        )?;
        writeln!(
            out,
            "match chains up to N rounds, where N is chosen at construction in"
        )?;
        writeln!(
            out,
            "`{}..={}` (default `{}`).",
            self.rounds_min, self.rounds_max, self.rounds_default
        )?;
        writeln!(out)?;
        writeln!(out, "ABI: {}", self.abi)?;
        writeln!(out, "Variant: `{}`", self.variant)?;
        writeln!(out, "Version: {}", VERSION)?;
        writeln!(out, "Contract fingerprint: 0x{:016x}", self.fingerprint())?;
        writeln!(out)?;
        writeln!(out, "## Format")?;
        writeln!(out)?;
        writeln!(
            out,
            "- `rounds` is selected when the match is created: {}..={}.",
            self.rounds_min, self.rounds_max
        )?;
        writeln!(out, "- The default is {} rounds.", self.rounds_default)?;
        writeln!(
            out,
            "- `reset` starts a fresh match with the same number of rounds."
        )?;
        writeln!(
            out,
            "- To change the format, construct a new match or call `reset_with_rounds`."
        )?;
        writeln!(out)?;
        writeln!(out, "## Rules")?;
        writeln!(out)?;
        writeln!(
            out,
            "- `X` moves first in round 1. The opening player alternates each"
        )?;
        writeln!(out, "  round: round 1 X, round 2 O, round 3 X, and so on.")?;
        writeln!(
            out,
            "- A drawn round still advances the opening-player alternation."
        )?;
        writeln!(
            out,
            "- Within a round, marks alternate until the round ends."
        )?;
        writeln!(
            out,
            "- A round is won by three matching marks in a row, column, or diagonal."
        )?;
        writeln!(
            out,
            "- A full round board with no line is a drawn round. It consumes a"
        )?;
        writeln!(
            out,
            "  scheduled round but awards no round win to either player."
        )?;
        writeln!(
            out,
            "- The match ends early when one player has more round wins than the"
        )?;
        writeln!(
            out,
            "  opponent can still earn from the remaining scheduled rounds."
        )?;
        writeln!(
            out,
            "- Otherwise, after all scheduled rounds, the higher round-win count"
        )?;
        writeln!(out, "  wins.")?;
        writeln!(
            out,
            "- Equal round wins after all scheduled rounds are a match draw."
        )?;
        writeln!(out, "- Tie-break is not implemented; `tiebreak|none`.")?;
        writeln!(
            out,
            "- Rounds left unplayed after an early clinch are reported as unplayed,"
        )?;
        writeln!(out, "  not as draws or forfeits.")?;
        writeln!(out)?;
        writeln!(out, "## Square numbering")?;
        writeln!(out)?;
        writeln!(out, "The machine uses row-major squares `0..8`.")?;
        writeln!(out, "The terminal client maps them to keys `1..9`:")?;
        writeln!(out)?;
        writeln!(out, "```")?;
        writeln!(out, " 1 | 2 | 3       0 | 1 | 2")?;
        writeln!(out, "---+---+---     ---+---+---")?;
        writeln!(out, " 4 | 5 | 6   =   3 | 4 | 5")?;
        writeln!(out, "---+---+---     ---+---+---")?;
        writeln!(out, " 7 | 8 | 9       6 | 7 | 8")?;
        writeln!(out, "```")?;
        writeln!(out)?;
        writeln!(out, "## Actions")?;
        writeln!(out)?;
        writeln!(out, "| id | name | label | key | args |")?;
        writeln!(out, "|---:|---|---|---|---|")?;
        for action in self.actions {
            write!(
                out,
                "| {} | `{}` | {} | {} | ",
                action.id, action.name, action.label, action.key
            )?;
            if action.args.is_empty() {
                writeln!(out, "— |")?;
            } else {
                for (index, arg) in action.args.iter().enumerate() {
                    if index != 0 {
                        write!(out, ", ")?;
                    }
                    write!(
                        out,
                        "`{}`: {}..{} ({})",
                        arg.name,
                        arg.min,
                        arg.max,
                        if arg.required { "required" } else { "optional" }
                    )?;
                }
                writeln!(out, " |")?;
            }
        }
        writeln!(out)?;
        writeln!(out, "## Match states")?;
        writeln!(out)?;
        writeln!(out, "- `in_progress` — the match is being played.")?;
        writeln!(out, "- `x_wins` — `X` clinched or won on round wins.")?;
        writeln!(out, "- `o_wins` — `O` clinched or won on round wins.")?;
        writeln!(
            out,
            "- `draw` — equal round wins after all scheduled rounds."
        )?;
        writeln!(out)?;
        writeln!(out, "## Round states")?;
        writeln!(out)?;
        writeln!(
            out,
            "- `in_progress` — a mark may be placed; `turn` is the next player."
        )?;
        writeln!(out, "- `x_wins` — `X` completed a line in this round.")?;
        writeln!(out, "- `o_wins` — `O` completed a line in this round.")?;
        writeln!(out, "- `draw` — the round board is full with no line.")?;
        writeln!(
            out,
            "- A round draw is terminal for the round, not for the match."
        )?;
        writeln!(out)?;
        writeln!(out, "## Rejections")?;
        writeln!(out)?;
        writeln!(out, "- `match_over` — the match has already finished.")?;
        writeln!(
            out,
            "- `round_over` — the current round is finished; call `next_round`."
        )?;
        writeln!(
            out,
            "- `round_in_progress` — `next_round` was called too early."
        )?;
        writeln!(out, "- `out_of_range` — the square is not in `0..8`.")?;
        writeln!(out, "- `occupied` — the square already holds a mark.")?;
        writeln!(out)?;
        writeln!(out, "## Determinism and replay")?;
        writeln!(out)?;
        writeln!(
            out,
            "The state hash is FNV-1a 64 over the contract fingerprint, the"
        )?;
        writeln!(
            out,
            "configured round count, the match status, the round-result history,"
        )?;
        writeln!(
            out,
            "and the current round hash. A replay is the configured `rounds` value"
        )?;
        writeln!(
            out,
            "plus the ordered action transcript from a fresh match: the same"
        )?;
        writeln!(
            out,
            "inputs produce the same board, score, status, and state hash on every"
        )?;
        writeln!(out, "host.")?;
        writeln!(out)?;
        writeln!(out, "## Contract")?;
        writeln!(out)?;
        writeln!(
            out,
            "The full canonical shape is emitted by `write_manifest`. The fingerprint"
        )?;
        writeln!(
            out,
            "covers the manifest text and every action/argument declaration, so it"
        )?;
        writeln!(
            out,
            "changes when the action vocabulary or declared shape changes."
        )
    }
}

/// Convenience: the contract fingerprint.
pub fn contract_fingerprint() -> u64 {
    CONTRACT.fingerprint()
}

/// Convenience: write the canonical manifest.
pub fn write_manifest(out: &mut impl fmt::Write) -> fmt::Result {
    CONTRACT.write_manifest(out)
}

/// Convenience: write the short help text.
pub fn write_help(out: &mut impl fmt::Write) -> fmt::Result {
    CONTRACT.write_help(out)
}

/// Convenience: write the full manual.
pub fn write_manual(out: &mut impl fmt::Write) -> fmt::Result {
    CONTRACT.write_manual(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TextSink {
        text: [u8; 24 * 1024],
        len: usize,
    }

    impl TextSink {
        fn new() -> Self {
            Self {
                text: [0; 24 * 1024],
                len: 0,
            }
        }

        fn as_str(&self) -> &str {
            core::str::from_utf8(&self.text[..self.len]).unwrap()
        }
    }

    impl fmt::Write for TextSink {
        fn write_str(&mut self, value: &str) -> fmt::Result {
            let end = self.len + value.len();
            if end > self.text.len() {
                return Err(fmt::Error);
            }
            self.text[self.len..end].copy_from_slice(value.as_bytes());
            self.len = end;
            Ok(())
        }
    }

    #[test]
    fn fingerprint_is_stable() {
        assert_eq!(contract_fingerprint(), contract_fingerprint());
        assert_eq!(contract_fingerprint(), 0x3eaa_ab20_2591_e6a5);
        assert_ne!(contract_fingerprint(), 0);
    }

    #[test]
    fn manifest_mentions_the_declared_shape() {
        let mut sink = TextSink::new();
        write_manifest(&mut sink).unwrap();
        let text = sink.as_str();
        assert!(text.contains("game|lodolite-ttt"));
        assert!(text.contains("rounds_min|1"));
        assert!(text.contains("rounds_max|10"));
        assert!(text.contains("rounds_default|3"));
        assert!(text.contains("opening|X_first_then_alternate"));
        assert!(text.contains("clinch|opponent_cannot_catch_up"));
        assert!(text.contains("actions|place,next_round,reset"));
        assert!(text.contains("fingerprint|0x"));
    }

    #[test]
    fn help_and_manual_mention_every_action() {
        let mut help = TextSink::new();
        write_help(&mut help).unwrap();
        let mut manual = TextSink::new();
        write_manual(&mut manual).unwrap();

        for action in ACTIONS {
            assert!(help.as_str().contains(action.name));
            assert!(manual.as_str().contains(action.name));
        }
    }

    #[test]
    fn manual_documents_rules_and_rejections() {
        let mut manual = TextSink::new();
        write_manual(&mut manual).unwrap();
        let text = manual.as_str();
        for needle in [
            "match_over",
            "round_over",
            "round_in_progress",
            "out_of_range",
            "occupied",
            "opponent can still earn",
            "match draw",
            "round draw",
            "opening player alternates",
            "Tie-break is not implemented",
            "unplayed",
        ] {
            assert!(text.contains(needle), "manual is missing {needle:?}");
        }
    }
}
