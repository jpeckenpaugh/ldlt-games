# ldlt-hearts rules and determinism

This document pins the exact behavior of `ldlt-hearts` 0.1.0.

## Table and seats

There are four independent seats, `0..=3` (`Seat::Zero` through
`Seat::Three`), arranged clockwise. `Seat::next()` is the next clockwise seat
and `Seat::previous()` is the next counter-clockwise seat. There are no
partnerships: every seat scores and wins individually.

A hand uses the standard 52-card `ldlt_cards::Deck` (no jokers) and deals 13
cards to each seat.

## Configuration

`Config` has public fields and chainable `const` builders. `Config::new(seed)`
sets the standard defaults:

| Field | Default | Meaning |
| --- | --- | --- |
| `seed` | supplied | Seed for the first seeded deal |
| `dealer` | `Seat::Zero` | Dealer seat of the first hand |
| `winning_score` | `100` | Match ends after a hand if any score is at least this |
| `passing_enabled` | `true` | Whether cards are passed at all |
| `first_pass_direction` | `PassDirection::Left` | Pass direction for hand 1 |
| `max_hands` | `0` | `0` means unlimited; otherwise match ends after this many hands |
| `moon_rule` | `MoonRule::AddToOpponents` | Standard shoot-the-moon scoring |

A `winning_score` of `0` is normalized to `1` when a `Game` is constructed.
`max_hands == 0` means no hand limit. The game always ends immediately when
any seat's score reaches or exceeds `winning_score`, or when the hand number
reaches a non-zero `max_hands`, after that hand has been scored.

## Pass rotation

The pass direction for hand `n` (one-based) is:

```text
if !passing_enabled: Hold
else: advance first_pass_direction by (n - 1) mod 4 steps in the cycle
      Left -> Right -> Across -> Hold -> Left -> ...
```

With the standard defaults, hands 1, 2, 3, 4, 5, ... pass Left, Right, Across,
Hold, Left, ...

- `PassDirection::Left`: each seat passes to `seat.next()` (clockwise).
- `PassDirection::Right`: each seat passes to `seat.previous()`.
- `PassDirection::Across`: each seat passes to `seat.across()` (two seats away).
- `PassDirection::Hold`: no passing.

## Dealing and deterministic permutation

`shuffled_permutation(seed)` creates `Deck::standard()` (canonical order),
shuffles it in place with `ldlt_cards::Deck::shuffle` using
`SplitMix64::new(seed)`, and returns the resulting 52-card order. The shuffle
is the descending Fisher-Yates loop documented by `ldlt-cards`.

From that permutation, card `i` is dealt to seat `i % 4` for `i in 0..52`
(13 rounds of `0, 1, 2, 3`, independent of the dealer), and each hand is then
sorted in ascending canonical card order (clubs, diamonds, hearts, spades,
then two through ace).

`Game::new(config)` deals hand 1 from `config.seed`.
`Game::new_with_permutation(config, permutation)` (alias
`Game::from_permutation`) validates that the array contains 52 distinct cards
and deals it directly; the recorded hand seed remains `config.seed`.
`Game::from_deck(config, &deck)` validates that the deck contains exactly 52
distinct cards and uses `deck.cards()` order.

`Game::deal_with_permutation(permutation)` (and `deal_with_deck(&deck)`)
re-deals the current hand at the current dealer without rotating the dealer or
changing the recorded seed. It increments the hand number, so it advances the
pass rotation, scores are preserved, and any in-progress hand state or hand
result is replaced. It is the scripted-setup entry point.

`Game::start_next_hand(seed)` requires `Phase::HandComplete`, rejects an
in-progress hand, rotates the dealer clockwise, records `seed`, and deals a
fresh hand. `Game::start_next_hand_with_permutation(permutation)` does the
same with an explicit permutation, leaving the recorded seed unchanged.

## Passing phase

When the direction is not `Hold`, a hand starts in `Phase::Passing`. Seats
choose their pass cards in clockwise order starting left of the dealer:
`dealer.next()`, then `next()`, then `next()`, then the dealer.

Each active seat applies `Action::Pass([Card; 3])`. The three cards must be
distinct and all held by the acting seat; the array is sorted canonically
before being stored. Validation errors, in order, are
`IllegalMove::DuplicatePassCard` for the first repeated card and
`IllegalMove::CardNotInHand` for the first card not in the hand.

While passing is in progress, cards are not removed from hands. Only after all
four seats have chosen are the three selected cards removed from each hand and
inserted into the recipient's hand (sorted canonically). All four selections
become public at that point in `passed_cards()`. The phase then becomes
`Phase::Playing`, and the seat left of the dealer (`leader`) is the first to
play.

For `Hold` (including `passing_enabled == false`), the hand starts directly in
`Phase::Playing` after the deal, with no pass selections and the seat left of
the dealer leading.

During `Passing`, the active seat's legal moves are every 3-card combination
of the active hand, in lexicographic canonical order of the sorted hand. A
hand of 13 cards has `C(13, 3) = 286` legal pass actions, so
`MAX_LEGAL_MOVES = 286`.

## Playing rules

The leader of a trick may play any legal card. Followers, in clockwise order,
must follow the led suit if they hold any card of that suit. The highest card
of the led suit wins the trick; there is no trump. The trick winner leads the
next trick.

- **Hearts broken**: `hearts_broken` starts `false` each hand and becomes
  `true` as soon as any heart is played, including a discard. A heart may not
  be led while `hearts_broken` is `false` if the leader holds any non-heart
  card. If the leader holds only hearts, a heart may be led even though
  `hearts_broken` is still `false`.
- **First trick**: on the first trick of a hand, no player may play a heart or
  the queen of spades unless they have no non-point card. A point card is a
  heart or `Q♠`. This applies to the lead and to off-suit discards when void
  in the led suit. It does **not** override follow-suit: a player who must
  follow spades may play `Q♠`, and a player who must follow hearts may play a
  heart.
- **Error precedence while playing**: (1) `CardNotInHand`; (2) if following
  suit and holding the led suit, a card of another suit is
  `MustFollowSuit`; (3) if void in the led suit and it is the first trick, a
  point card when holding a non-point card is `FirstTrickPointCard`; (4) when
  leading, an unbroken hearts lead with a non-heart in hand is
  `HeartsNotBroken`; (5) a first-trick point lead when holding a non-point
  card is `FirstTrickPointCard`.

In particular, with a hand of `Q♠` plus hearts on the first trick, leading
`Q♠` is legal (there is no non-point card), while leading a heart is
`HeartsNotBroken` because the leader holds the non-heart `Q♠`.

## Trick scoring

When the fourth card of a trick is played, the trick winner receives one point
for each heart and 13 points for the queen of spades contained in the trick.
`tricks_won` counts tricks won per seat; `points_taken` accumulates penalty
points per seat during the hand. A completed trick is recorded in
`trick_history()` with its leader, winner, led suit, points, and four plays.

A hand has 13 tricks. After the thirteenth trick, the hand is scored and the
phase becomes `Phase::HandComplete` with `current_player() == None`.

## Hand scoring and match end

`points_taken` sums to 26 over the four seats. Normally each seat's score
increases by its own `points_taken`.

- **Shoot the moon** (`MoonRule::AddToOpponents`, standard default): if one
  seat took all 26 points (every heart and `Q♠`), that seat's score increases
  by 0 and every other seat's score increases by 26.
- **Shooter variant** (`MoonRule::AddToShooter`): the seat that took all 26
  points increases by 26, and the other seats increase by 0.

`HandResult` records the hand number, raw `points_taken`, the applied
`score_deltas`, the `shooter` (`Some(seat)` exactly when shooting the moon
occurred), the resulting cumulative `scores`, `match_over`, and the match
`winner` when the match ended.

After scoring, the match is over when either:

- any seat's cumulative score is at least `winning_score`, or
- `max_hands != 0` and `hand_number >= max_hands`.

The match winner is the seat with the lowest cumulative score. Ties for the
lowest score are broken deterministically by the lowest seat index
(`Seat::Zero` beats `Seat::One`, etc.). `Game::winner()` returns `None` until
the match is over.

Once the match is over, all actions and hand/deal entry points are rejected
with the match-over error (`IllegalMove::MatchOver` or
`DealError::MatchOver`).

## Rejections

All rejected actions leave the complete game state byte-for-byte unchanged
(verified through `state_hash()` and equality).

- `apply` / `apply_as` reject a finished match with `IllegalMove::MatchOver`,
  a completed hand with `IllegalMove::HandComplete`, and an invalid action for
  the current phase with `IllegalMove::ActionNotAllowed { phase, action }`.
- `apply_as` rejects a non-active seat with `IllegalMove::NotYourTurn`.
- `start_next_hand` rejects an in-progress hand with
  `IllegalMove::HandInProgress` and a finished match with
  `IllegalMove::MatchOver`.
- `start_next_hand_with_permutation` rejects an in-progress hand with
  `DealError::HandInProgress` and a finished match with
  `DealError::MatchOver`.
- `deal_with_permutation` and `deal_with_deck` are allowed while a hand is in
  progress (redeal), but reject a finished match with `DealError::MatchOver`
  and invalid input with `DealError::WrongCardCount` or
  `DealError::DuplicateCard`.

## Legal move ordering

`legal_moves()` (alias `legal_actions()`) returns the moves for the active
seat; `legal_moves_for(seat)` (alias `legal_actions_for(seat)`) returns an
empty list unless `seat` is active and the match is not over.

- `Phase::Passing`: `Action::Pass([a, b, c])` for every 3-card combination of
  the active hand in ascending canonical hand order (indices `i < j < k` in
  lexicographic combination order).
- `Phase::Playing`: `Action::PlayCard(card)` for each legal card in ascending
  canonical hand order.
- `Phase::HandComplete`: empty.

## Masked views

`Game::masked_view(viewer)` returns a `MaskedView` containing only:

- the viewer's own sorted hand,
- public table state: phase, dealer, leader, active seat, hand number, pass
  direction, pass-submitted flags, hearts-broken flag, scores, tricks won,
  points taken, hand counts, current trick, trick history, completed public
  pass selections, hand result, match-over flag, and winner,
- the viewer's own pending pass selection while `Phase::Passing` (if already
  submitted),
- the viewer's legal moves.

`MaskedView` contains no other seat's hand, no pending pass selection of
another seat, no seed, no RNG state, and no deck order. Pass selections become
visible in `passed_cards` only after all four seats have submitted and the
cards have been transferred. Its derived `Debug` therefore cannot print
hidden card identities or hidden pass choices.

## State hash

`Game::state_hash()` is FNV-1a 64 (offset basis `0xcbf29ce484222325`, prime
`0x100000001b3`) over the following bytes in order, with all multi-byte
integers little-endian:

1. ASCII tag `ldlt-hearts:state:v1`
2. Normalized config: `seed` (u64), initial `dealer` (u8), `winning_score`
   (u16), `passing_enabled` (bool u8), `first_pass_direction` tag, `max_hands`
   (u32), `moon_rule` tag
3. Current hand `seed` (u64), `hand_number` (u32)
4. Phase tag (`0` Passing, `1` Playing, `2` HandComplete)
5. `dealer` (u8), `leader` option seat, `current_player` option seat,
   `pass_direction` tag
6. `hearts_broken` (bool u8)
7. `scores` (four u16), `tricks_won` (four u8), `points_taken` (four u8)
8. Four hands in seat order: length (u8) plus each sorted card index (u8)
9. Four pending-pass slots in seat order: submitted flag (bool u8), then
   `0` or count `3` followed by the three sorted card indices
10. `passed_cards`: `0` or `1` followed by each seat's three sorted card
    indices in seat order
11. Current trick: length (u8) plus `(player u8, card index u8)` per play
12. Trick history: length (u8) plus per record `leader u8`, `winner u8`,
    `led_suit u8`, `points u8`, and four `(player u8, card index u8)` plays
13. Hand result: `0` or `1` followed by `hand_number u32`, `points_taken`
    (four u8), `score_deltas` (four u16), `shooter` option seat,
    `scores` (four u16), `match_over` (bool u8), `winner` option seat
14. Match `winner` option seat, `is_match_over` (bool u8)

Option seats encode `0` for `None` and `seat.index() + 1` for `Some`.
`PassDirection` tags are Left `0`, Right `1`, Across `2`, Hold `3`;
`MoonRule` tags are AddToOpponents `0`, AddToShooter `1`. Unused array slots
and padding are never hashed.

## Out of scope

- UI, networking, AI, and wasm bindings; the crate is a rules engine only.
- Variants beyond the configured pass rotation, hand limit, shooting-the-moon
  rule, and winning score (for example, no "no-pass first hand" toggle other
  than setting `first_pass_direction`).
