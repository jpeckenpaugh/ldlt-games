//! Deterministic five-card Cribbage hand and crib scoring.
//!
//! A five-card scoring set is four held cards plus the shared starter. For
//! both [`score_hand`] and [`score_crib`], `cards[0..4]` are the four held
//! cards and `cards[4]` is the starter.
//!
//! # Counting rules
//!
//! - **Fifteens**: every non-empty subset of the five cards whose counting
//!   values sum to 15 scores 2 points. Cards are distinct even when they have
//!   the same rank, so duplicate ranks produce multiple subsets.
//! - **Pairs**: for each rank appearing `n >= 2` times, `2 * C(n, 2)` points
//!   are scored (`2` for a pair, `6` for three of a kind, `12` for four of a
//!   kind).
//! - **Runs**: the longest stretch of consecutive ranks present in the five
//!   cards, with ace low and no wrap-around, scores its length once for every
//!   combination of one card of each rank in the stretch. A stretch of fewer
//!   than three ranks does not score.
//! - **Flush**: if all four held cards share a suit, a hand scores 4 points, or
//!   5 when the starter also shares that suit. A crib scores 5 only when all
//!   five cards share a suit; a four-card crib flush scores nothing.
//! - **Nobs**: a hand scores 1 when it holds the jack of the starter's suit.
//!   A crib never scores nobs.
//!
//! The returned [`HandScore`] records each component in points; `total` is
//! their sum.

use ldlt_cards::Card;

use crate::rules::{card_value, run_rank_index};

/// The number of cards in a scoring set: four held cards plus the starter.
pub const SCORING_CARDS: usize = 5;

/// The point breakdown of a scored hand or crib.
///
/// Each field is that component's point value, not a raw count of patterns:
/// for example, four fifteens give `fifteens == 8`, and four of a kind gives
/// `pairs == 12`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct HandScore {
    /// Points from fifteens (2 per subset summing to 15).
    pub fifteens: u8,
    /// Points from pairs, three of a kind, and four of a kind.
    pub pairs: u8,
    /// Points from runs of three or more consecutive ranks.
    pub runs: u8,
    /// Points from a flush (4 or 5 in a hand; 5 only in a crib).
    pub flush: u8,
    /// Points from his nobs (1 when the held cards contain the starter-suit
    /// jack); always 0 for a crib.
    pub nobs: u8,
    /// Sum of all scoring components.
    pub total: u8,
}

impl HandScore {
    /// Builds a score from component point values and computes `total`.
    ///
    /// The total saturates at `u8::MAX`; real Cribbage hands never approach
    /// that bound (the maximum is 29).
    #[must_use]
    pub const fn new(fifteens: u8, pairs: u8, runs: u8, flush: u8, nobs: u8) -> Self {
        let total = fifteens
            .saturating_add(pairs)
            .saturating_add(runs)
            .saturating_add(flush)
            .saturating_add(nobs);
        Self {
            fifteens,
            pairs,
            runs,
            flush,
            nobs,
            total,
        }
    }

    /// Returns `true` when no component scored.
    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.total == 0
    }
}

/// Scores a five-card hand: `cards[0..4]` are held cards, `cards[4]` is the
/// starter.
///
/// The hand may score a four-card flush plus a fifth point for a matching
/// starter, and may score nobs.
#[must_use]
pub fn score_hand(cards: &[Card; SCORING_CARDS]) -> HandScore {
    score_five(cards, false)
}

/// Scores a five-card crib: `cards[0..4]` are the crib cards, `cards[4]` is
/// the starter.
///
/// A crib scores a flush only when all five cards share a suit and never
/// scores nobs.
#[must_use]
pub fn score_crib(cards: &[Card; SCORING_CARDS]) -> HandScore {
    score_five(cards, true)
}

fn score_five(cards: &[Card; SCORING_CARDS], crib: bool) -> HandScore {
    let starter = cards[4];

    let mut fifteens = 0u8;
    for mask in 1u8..(1 << SCORING_CARDS) {
        let mut sum = 0u8;
        for (index, &card) in cards.iter().enumerate() {
            if mask & (1 << index) != 0 {
                sum += card_value(card);
            }
        }
        if sum == 15 {
            fifteens += 2;
        }
    }

    let mut rank_counts = [0u8; 13];
    for &card in cards {
        rank_counts[run_rank_index(card) as usize] += 1;
    }

    let mut pairs = 0u8;
    for &count in &rank_counts {
        if count >= 2 {
            pairs += count * (count - 1);
        }
    }

    let runs = run_points(&rank_counts);

    let hand_suit = cards[0].suit();
    let held_flush = cards[..4].iter().all(|card| card.suit() == hand_suit);
    let starter_matches = starter.suit() == hand_suit;
    let flush = if crib {
        if held_flush && starter_matches {
            5
        } else {
            0
        }
    } else if held_flush {
        if starter_matches {
            5
        } else {
            4
        }
    } else {
        0
    };

    let nobs = if !crib
        && cards[..4]
            .iter()
            .any(|card| card.rank() == ldlt_cards::Rank::Jack && card.suit() == starter.suit())
    {
        1
    } else {
        0
    };

    HandScore::new(fifteens, pairs, runs, flush, nobs)
}

fn run_points(rank_counts: &[u8; 13]) -> u8 {
    let mut best_length = 0usize;
    let mut best_multiplier = 0u32;
    let mut start = 0usize;

    while start < rank_counts.len() {
        if rank_counts[start] == 0 {
            start += 1;
            continue;
        }
        let mut end = start;
        let mut multiplier = 1u32;
        while end < rank_counts.len() && rank_counts[end] > 0 {
            multiplier *= u32::from(rank_counts[end]);
            end += 1;
        }
        let length = end - start;
        if length >= 3
            && (length > best_length || (length == best_length && multiplier > best_multiplier))
        {
            best_length = length;
            best_multiplier = multiplier;
        }
        start = end;
    }

    if best_length == 0 {
        0
    } else {
        (best_length as u32 * best_multiplier).min(u32::from(u8::MAX)) as u8
    }
}
