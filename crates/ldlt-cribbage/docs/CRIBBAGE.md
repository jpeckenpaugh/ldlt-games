# ldlt-cribbage design notes

This document records the exact rule decisions, state machine, masked-view
policy, and state-hash encoding for `ldlt-cribbage` 0.1.0.

## Deal and dealer

- Two seats: `Seat::Zero` (index 0) and `Seat::One` (index 1). `Player` is an
  alias for `Seat`.
- `Config { seed, winning_score, first_dealer }`; defaults are `seed = 0`,
  `winning_score = 121`, `first_dealer = Seat::Zero`. A zero `winning_score`
  is normalized to 1 when a `Game` is constructed.
- `shuffled_permutation(seed)` shuffles `Deck::standard()` with
  `SplitMix64::new(seed)` using `Deck::shuffle`. The top/end card is drawn
  first by the shuffle contract; the resulting slice order `perm` is used as:
  - `perm[0..12]`: dealt one at a time, starting with the non-dealer; even
    indices go to the non-dealer, odd indices to the dealer. Each hand is kept
    sorted in canonical `ldlt_cards` order (clubs, diamonds, hearts, spades;
    two through ace).
  - `perm[12]`: the starter (cut card).
  - `perm[13..52]`: unused, not stored in game state.
- `Game::new(config)` deals hand 1 with `config.seed` and
  `config.first_dealer`. `start_next_hand(seed)` rotates the dealer to the
  other seat and deals the next hand with `seed`, requiring the current hand
  to be `HandComplete` and the match not over.
- Explicit permutation entry points validate that all 52 cards are distinct:
  `Game::new_with_permutation`, `Game::from_permutation`, `Game::from_deck`
  (requires a 52-card `Deck`), `Game::start_next_hand_with_permutation`
  (requires `HandComplete`), and `Game::deal_with_permutation` (re-deals the
  current hand at the same dealer without changing scores or the recorded
  seed).

## Discard phase

- Current player is the non-dealer first, then the dealer.
- Legal action: `Action::Discard(a, b)` for every unordered pair of distinct
  cards in the active player's six-card hand. Canonical order iterates the
  first card in sorted hand order and then the second card after it (15
  pairs).
- The two cards are added to the dealer's crib (sorted canonically), and the
  player keeps four cards, recorded as `kept_hand(seat)`.
- Rejections: `CannotDiscardSameCard`, `CardNotInHand`, `NotYourTurn`,
  `ActionNotAllowed`. Rejections never mutate state.
- After the dealer's discard the starter is revealed (`Event::revealed_starter`)
  and the phase advances to `Pegging`, with the non-dealer to lead.
- If the starter is a jack, the dealer scores 2 for his heels immediately
  (`Event::points[dealer] == 2`). If this reaches the winning score, the match
  ends immediately and the hand completes without pegging.

## Pegging phase

- Current player is the active seat. At the start of pegging, the non-dealer
  leads with running count 0.
- Legal actions:
  - If at least one card in the active hand keeps the count at or below 31:
    `Action::PlayCard(card)` for each playable card in sorted hand order.
    `Action::Go` is not legal (`IllegalMove::MustPlay`).
  - Otherwise the only legal action is `Action::Go`.
- `Action::PlayCard(card)`:
  - Must be held by the active player and must not make the count exceed 31
    (`ExceedsThirtyOne`).
  - One point total per play is calculated from:
    - 2 for reaching exactly 15;
    - 2 for reaching exactly 31;
    - pairs based on the trailing consecutive cards of the same rank as the
      just-played card: 2 for two, 6 for three (pair royal), 12 for four
      (implemented generally as `n * (n - 1)` for `n >= 2`);
    - runs: the longest suffix of the current count's plays (length >= 3)
      whose ranks are all distinct and consecutive, with ace low and no
      wrap-around; the score is that suffix length (3, 4, or 5 in practice).
      Only the longest such suffix scores.
    - 1 for last card when this play ends the count below 31.
  - If the count reaches 31, the count ends immediately, the 2 points for 31
    include the last-card point (no extra 1), the count resets to 0, go flags
    clear, and the player who laid the last card leads the next count (unless
    they have no cards left, in which case the other player continues).
  - If all eight cards have been played and the count is below 31, the player
    who laid the last card scores 1 and pegging ends; the phase advances to
    `Show`.
  - If the other player has already said go and the active player has just
    played their last card while the other still has cards, the count ends
    below 31, the active player scores 1 for last card, the count resets, and
    the other player leads the next count.
  - Otherwise play passes to the other player if they have cards and have not
    said go; if they have no cards or have already said go, the active player
    continues.
  - If one player runs out of cards first, the other plays out remaining cards
    alone; the count still resets at 31 or when no further card fits, and the
    last-card rules still apply.
- `Action::Go`:
  - Legal only when the active player has no card that fits under 31.
  - Marks the player as out for the rest of the current count. If the other
    player still has cards and has not said go, the turn passes to them; the
    player who said go is skipped for the rest of that count even if the
    other plays several cards in a row.
  - If the other player has already said go, or has no cards, both cannot
    play: the count ends below 31. The player who laid the last card scores 1
    for last card (crediting that earlier play in `pegging_sequence` and this
    event), the count resets, and that player leads the next count if they
    have cards; otherwise the other player leads. If the last-card point
    reaches the winning score, the hand ends immediately.
  - Both players must explicitly say `Go` to end a stuck count unless the
    other player is out of cards.
- `PlayCard` and `Go` are illegal outside `Pegging` (`ActionNotAllowed`), and
  playing a card that would exceed 31 is rejected with `ExceedsThirtyOne`
  without changing state.
- `PeggingHistory` / `pegging_sequence()` records every play with player,
  card, running count, fifteen/31 flags, pair points, run points, last-card
  flag, and total points. A last-card point awarded on a later `Go` is added
  retroactively to the last play of that count, so each play's `points` is
  its final total.

## Show phase

- When pegging ends, hands are empty; the four-card `kept_hands` are retained
  for scoring. `Phase::Show` begins at `ShowStage::NonDealerHand` with the
  non-dealer as `current_player`.
- `Action::CountNext` is the only legal action. It automatically scores the
  current stage (no muggins, no optional claims):
  1. `NonDealerHand`: non-dealer's four kept cards plus starter.
  2. `DealerHand`: dealer's four kept cards plus starter.
  3. `Crib`: dealer's four crib cards plus starter.
- `current_player` for each stage is the owner of the hand/crib being counted:
  non-dealer for stage 1, dealer for stages 2 and 3. `apply_as` requires that
  seat; `apply` uses the active seat.
- Scoring rules (`score_hand` / `score_crib`, with `cards[0..4]` held cards and
  `cards[4]` the starter):
  - Fifteens: every non-empty subset of the five cards summing to 15 scores 2.
  - Pairs: for each rank with multiplicity `n >= 2`, score `n * (n - 1)`
    (2, 6, or 12).
  - Runs: longest stretch of consecutive ranks present with ace low and no
    wrap-around; if length >= 3, score `length * product(multiplicities)`.
  - Flush: hand scores 4 when all four held cards match, plus 1 when the
    starter matches; crib scores 5 only when all five cards match (a four-card
    crib flush scores 0).
  - Nobs: hand scores 1 if a held card is the jack of the starter's suit; crib
    never scores nobs.
- After the crib stage (or earlier on a match win), the hand moves to
  `Phase::HandComplete`, `current_player = None`, `show_stage = None`, and
  `hand_result` is set.

## Match end and hand result

- `winner()` is the first seat (0 before 1) whose score is `>= winning_score`;
  since play stops immediately on reaching the threshold, only one seat can
  qualify at a time.
- The match ends immediately whenever a score reaches the winning score:
  - on heels after the discard phase;
  - on any pegging play or `Go` last-card award;
  - on any `CountNext` show stage.
- When the match ends early, remaining cards are not played and remaining show
  stages are not counted. `HandResult.stages_counted` is 0, 1, 2, or 3;
  uncounted hand/crib scores are recorded as zero.
- `HandResult` records: dealer, starter, heels, pegging totals and each
  pegging component per seat, hand scores per seat, crib score and owner,
  total points gained this hand per seat, final scores, winner, `game_over`,
  and `stages_counted`.
- With `game_over`/match over, `apply` and `apply_as` return `MatchOver`,
  `legal_moves` is empty, and `start_next_hand` returns `MatchOver`.

## Events and rejection immutability

- Every successful `apply`/`apply_as` returns `Event { actor, action,
  phase_before, phase_after, points: [u8; 2], revealed_starter, counted_stage,
  hand_result, match_over }`.
- `points[seat]` is the points awarded to that seat by the action (`Go` can
  award a last-card point to the seat that laid the last card, not necessarily
  the actor; heels awards the dealer on the dealer's discard; show stages
  award the stage owner).
- All validation happens before mutation; every rejected action returns an
  `IllegalMove` (alias `Reject`) and leaves the game state and hash unchanged.

## Legal action ordering

- `MoveList` alias `LegalActions`, capacity `MAX_LEGAL_MOVES = 15`.
- Discard: `Discard(a, b)` pairs with `a` before `b` in sorted hand order,
  first card outer loop then second card inner loop.
- Pegging: playable `PlayCard(card)` in sorted hand order; if none, `[Go]`.
- Show: `[CountNext]`.
- HandComplete: empty.
- `legal_moves_for(seat)` is empty unless `seat == current_player` or the
  match is over.

## Masked view

`Game::masked_view(seat)` returns `MaskedView` containing only:

- viewer, phase, dealer, current_player, hand number, winning score, scores,
  running count, starter (only once turned up), show stage, hand result,
  winner, match-over flag;
- viewer's own cards (`viewer_hand`: current hand during discard/pegging, kept
  four-card hand during show/hand complete; `viewer_kept_hand`: four kept
  cards once discarded);
- opponent hidden information as counts only: `opponent_hand_count` (current
  hand count, 0 during show) and `opponent_hand: None` until show/hand
  complete, when it becomes `Some(kept_hand(opponent))`;
- crib as count only (`crib_count`) and `crib: None` during discard and
  pegging; `crib: Some(crib)` only at the `ShowStage::Crib` stage and after
  hand complete;
- public pegging history and the viewer's legal moves.

No seed, RNG state, remaining deck order, opponent unplayed card identity, or
hidden crib identity is stored in `MaskedView`.

## State hash

`Game::state_hash()` is FNV-1a 64-bit (`offset basis 0xcbf29ce484222325`,
`prime 0x100000001b3`) over the byte stream tagged `ldlt-cribbage:state:v1`,
with multi-byte integers little-endian. Fields hashed in order:

1. `Config`: seed `u64`, winning score `u16`, first dealer `u8`.
2. Current hand seed `u64`, hand number `u32`.
3. Phase tag `u8` (discard 0, pegging 1, show 2, hand complete 3), show-stage
   tag `u8` (none 0, non-dealer hand 1, dealer hand 2, crib 3).
4. Dealer `u8`, current player (0 none, index+1), raw starter card index `u8`.
5. Running count `u8`, round start index `u8`, round last player (0 none,
   index+1).
6. Go flags (2 bytes), discarded flags (2 bytes).
7. Scores (two `u16`).
8. Current hands (len + card bytes each), kept hands (len + card bytes each),
   crib (len + card bytes).
9. Pegging history: length, then per play player, card index, count, fifteen
   flag, thirty-one flag, pairs, runs, last-card, points.
10. Hand result: presence tag, then all fields (dealer, starter, heels, six
    pegging `u8` pairs, two hand scores of six bytes, crib score, crib owner,
    two `u16` points-this-hand, two `u16` final scores, winner option,
    game-over flag, stages counted).
11. Winner option.

Only live values are hashed; unused fixed-capacity slots, padding, and
pointers are never included.

## Golden vectors

- Seed 0 deal permutation indices `[0..13]`:
  `[46, 36, 8, 40, 14, 24, 44, 9, 15, 0, 10, 6, 34]`.
  Non-dealer sorted hand `[8, 10, 14, 15, 44, 46]`, dealer sorted hand
  `[0, 6, 9, 24, 36, 40]`, starter `34` (revealed after discards).
  Initial state hash `0x7ed0db1886fb0d01`.
- Seed 42: initial state hash `0x77063ed22d065886`.
- 29 hand `5C 5D 5H JS | 5S`: fifteens 16, pairs 12, runs 0, flush 0, nobs 1,
  total 29. Same five cards as a crib: 28 (no nobs).
- 28 hand `5C 5D 5H 5S | JH`: fifteens 16, pairs 12, nobs 0, total 28.
- 24 hand `4C 4D 5H 5S | 6C`: fifteens 8, pairs 4, runs 12, total 24.
- 20 hand `3C 3D 4H 4S | 5C`: fifteens 4, pairs 4, runs 12, total 20.
- Go scenario: dealer `10S 9D 9H 8C`, non-dealer `10C 6D 7H 8S`, starter `2C`.
  Play sequence `10C, 10S, 6D, Go (dealer), Go (non-dealer), 8S, 8C, 7H,
  Go (dealer), 9D, 9H`. Pegging totals: dealer 7, non-dealer 2. Show: dealer
  hand 8, non-dealer hand 7, crib 14 (including a five-card club flush and a
  run of five); final scores `[29, 9]`.
- Default match (seed 7, winning score 121, always choose the first legal
  action, next hands use seeds 8, 9, ...): ends on hand 13 with scores
  `[129, 114]`, winner seat 0, state hash `0x296677bfe52fee79`.

## Limitations

- Two-player standard Cribbage only; no three/four-player variants.
- No muggins, skunks, or multi-game match structure.
- Pegging consumes the eight kept cards (four per player); the four crib
  cards (two discarded by each player) are only used in the show.
- Remaining deck order after the starter is not retained.
- FNV-1a is not collision-resistant; hashes are for deterministic identity,
  replay checking, and golden tests.
