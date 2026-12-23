# ldlt-poker rules, accounting, and state encoding

`ldlt-poker` is a deterministic, `no_std`, allocation-free heads-up
fixed-limit Texas Hold'em engine with its own 5-to-7 card hand evaluator. It
depends only on path crates `ldlt-cards` and `ldlt-rng`.

## Scope and non-goals

In scope:

- Two seats (`Seat::Zero`, `Seat::One`), one hand at a time with stacks and
  button carried between hands.
- 52-card standard deck, deterministic seeded shuffle, standard Hold'em deal
  with burns.
- Four betting streets: preflop, flop, turn, river.
- Fixed-limit betting with small bet preflop/flop and big bet turn/river.
- Fold, check, call, bet, raise; finite stacks; all-in run-outs; split pots.
- Best-five-of-seven evaluation: high card through straight flush, wheel
  `A-2-3-4-5`, kickers, ties.
- Full-state canonical hash and per-seat masked views.

Out of scope:

- More than two players, side pots, multi-way all-ins, or split-pot side chips.
- No-limit or pot-limit betting, straddles, antes, insurance, rabbit hunting,
  run-it-twice, or tournament blind schedules.
- A bankroll, UI, networking, or any I/O. The caller drives actions and maps
  chip stacks to its own presentation.
- Cryptographic randomness or a cryptographic state hash. The shuffle is the
  deterministic SplitMix64 stream from `ldlt-rng`; the hash is FNV-1a 64.

## Configuration and defaults

`Config::new(seed)` sets:

| Field | Default | Notes |
| --- | --- | --- |
| `seed` | argument | Base seed; hand 1 uses it directly |
| `starting_stack` | 200 | Each seat; must be at least `big_blind` |
| `small_blind` | 1 | Posted by the button |
| `big_blind` | 2 | Posted by the non-button |
| `small_bet` | 1 | Fixed-limit unit preflop and flop |
| `big_bet` | 2 | Fixed-limit unit turn and river |
| `max_raises` | 4 | Bet-unit cap per street, including opening unit |

Validation rules (`Config::validate`, called by `Game::new`,
`Game::from_deck`, `Game::from_permutation`):

- `small_blind > 0`, `big_blind > 0`, `small_blind <= big_blind`.
- `small_bet > 0`, `big_bet > 0`, `small_bet <= big_bet`.
- `starting_stack >= big_blind`.
- `max_raises >= 1`.

Builder methods (`with_starting_stack`, `with_blinds`, `with_bets`,
`with_max_raises`) do not validate immediately; call `validate` or construct a
`Game` to receive `ConfigError`.

Note on the defaults: the default big blind (2) is larger than the default
small bet (1). Preflop starts at the posted big blind, and each raise adds the
street bet size (`small_bet` preflop), so default preflop raises move the bet
from 2 to 3, 4, and 5. Flop bets/raises are 1-chip units, and turn/river
bets/raises are 2-chip units. For a traditional structure where the big blind
equals the small bet, configure `with_blinds(small_bet, small_bet)`.

## Seats, button, and blinds

- Seat 0 starts on the button for hand 1. The button alternates every hand.
- The button posts the small blind and acts first preflop.
- The other seat posts the big blind and acts first on the flop, turn, and
  river.
- Blind posts are capped by the seat's remaining stack. Posting a short blind
  can make a seat all-in immediately (handled below).
- If preflop reaches the big blind with matched bets (for example, equal
  blinds), the big blind gets the usual check/raise option.
- Message order for the button for hand 1 with 200-chip stacks and 1/2 blinds:
  seat 0 has 199 behind and 1 committed; seat 1 has 198 behind and 2
  committed; the pot is 3; seat 0 is to act with `to_call == 1`.

## Shuffle, deal order, and burns

Each hand starts from `ldlt_cards::Deck::standard()` in ascending canonical
card order and is shuffled in place by `ldlt_cards::Deck::shuffle` with
`ldlt_rng::SplitMix64::new(seed)` (descending Fisher–Yates). Cards are drawn
from the top/end of `Deck::cards()`.

Draw order for a hand:

1. Button/small blind first hole card.
2. Big blind first hole card.
3. Button/small blind second hole card.
4. Big blind second hole card.
5. Burn one card.
6. Deal three flop cards.
7. Burn one card.
8. Deal one turn card.
9. Burn one card.
10. Deal one river card.

Twelve cards are consumed (4 hole, 3 burns, 5 board), leaving 40 undealt
cards. Burn cards are discarded, hidden, deterministic, and never appear on
the board, in a masked view, or in the remaining deck. If an all-in run-out
happens before later streets, the same burn-and-deal sequence runs out all
remaining streets immediately.

Golden deal, seed 0 (default config):

- Seat 0 (button): `JH 5H` (indices 35, 29).
- Seat 1: `AC 7D` (indices 12, 18).
- Burns: `6S`, `7H`, `8D`.
- Flop: `8H 5C AS`; turn `QS`; river `TS`.
- Shuffle RNG state after the deck shuffle: `0x850d3ff45bd6b82f`.

Golden deal, seed 42:

- Seat 0 (button): `JC TC`.
- Seat 1: `QC KH`.
- Burns: `TH`, `TD`, `7C`.
- Flop: `4C KC QD`; turn `KS`; river `6H`.
- Shuffle RNG state: `0x850d3ff45bd6b859`.

## Hand seeds and explicit decks

- `Game::new(config)` shuffles with `config.seed` and deals hand 1.
- `Game::start_next_hand(seed)` requires a completed, non-over match; rotates
  the button, increments the hand number, carries stacks, and shuffles with
  the supplied `seed`.
- `Action::NextHand` does the same using
  `hand_seed_for(config.seed, next_hand_number)`.
- `hand_seed_for(base_seed, hand_number)` returns `base_seed` for hand 1, and
  for every later hand returns the first `next_u64` output of
  `SplitMix64::new(base_seed ^ hand_number)`.
- `shuffled_deck(seed)` returns the seeded shuffled deck.
- `Game::from_deck(config, deck)` and `Game::from_permutation(config, cards)`
  deal hand 1 from an explicit 52-card bottom-to-top deck/permutation (last
  card is the top/first draw). Both require exactly 52 distinct cards and
  record the canonical seed-shuffle RNG state for `config.seed`. Therefore
  `Game::from_deck(config, shuffled_deck(config.seed))` and
  `Game::from_permutation(config, shuffled_deck(config.seed).cards())` equal
  `Game::new(config)`, including `state_hash()`.

## Betting rules

### Streets, bet sizes, and order

- Preflop: small bet size; board empty; current bet starts at the posted big
  blind (unit 1); button acts first.
- Flop: small bet size; three board cards; non-button acts first.
- Turn: big bet size; four board cards; non-button acts first.
- River: big bet size; five board cards; non-button acts first.

Bet sizes are fixed:

- `Bet` (postflop only) wagers exactly `bet_size` and sets the street bet to
  `bet_size`.
- `Raise` increases the street bet by exactly `bet_size`. The raiser puts in
  `to_call + bet_size`.
- Preflop has no `Bet` action; the big blind is already posted as the opening
  bet. Raising adds `small_bet` to the current bet.

### Legal actions

For the current actor, with `to_call = current_bet - actor_street_committed`:

- `Fold` is always legal on the actor's turn, even when checking is available.
- If `to_call == 0`: `Check` is legal. A bet/raise is also offered when the
  opponent is not all-in, the street cap has room, and the actor's stack
  covers a full unit:
  - postflop with no current bet: `Bet`;
  - preflop (matched blinds option) or with an existing current bet: `Raise`.
- If `to_call > 0`: `Call` is legal. `Raise` is legal only when the opponent
  is not all-in, the cap has room, and the actor's stack is at least
  `to_call + bet_size` (a full call plus a full raise increment).
- Calling when the stack is below `to_call` is a short all-in call for the
  entire remaining stack. Short opening bets and short raises are not allowed.
- If the opponent is all-in, the actor may only fold, check (if nothing is
  owed), or call. No bet/raise is legal against an all-in opponent.

### Raise cap

`Config::max_raises` is the maximum number of bet units on one street,
counting the opening unit:

- Preflop starts with the big blind already using unit 1, so `max_raises = 4`
  permits at most three raises (bet levels e.g. 2, 3, 4, 5 under defaults).
- Postflop starts at 0 units; an opening bet uses unit 1 and `max_raises = 4`
  permits at most three raises (flop levels 1, 2, 3, 4; turn/river levels
  2, 4, 6, 8).
- The unit count resets to 0 on each new street.

### All-in handling

- A seat is all-in when its stack behind reaches 0. Stack values exclude
  committed chips, so the all-in state is visible from `Player::is_all_in`.
- If any seat is all-in and the wager is matched (or a short all-in call is
  made), no further betting occurs. All remaining streets are dealt with
  burns and the hand goes to showdown immediately.
- An all-in bet or raise must still be a full bet/raise increment if the stack
  allows it. The opponent faces only fold or call.
- If a player calls all-in for less than `to_call`, excess chips committed by
  the opponent above the caller's new street commitment are refunded to the
  opponent immediately. The effective street bet becomes the caller's
  commitment and both seats' contributions are matched.

### Fold, uncalled bets, and pot accounting

Chips committed by each seat are tracked in `Player::committed`; the current
pot is their sum. At hand settlement, committed chips are moved to the winner
and both committed counters return to zero, so `Game::pot()` is 0 after a hand
and the awarded pot is recorded in `HandResult::pot`.

- On fold: let `excess = winner.street_committed - folder.street_committed`.
  The excess (the winner's uncalled bet on the current street) is refunded to
  the winner's stack first. Then `pot = committed[0] + committed[1]` (the
  matched chips) is awarded to the winner and recorded in `HandResult`.
- Example (default blinds): seat 0 (button/SB) folds preflop. Seat 0 committed
  1 and seat 1 committed 2. Seat 1's uncalled excess of 1 is returned, the
  matched pot of 2 is awarded to seat 1, and stacks become `[199, 201]`.
- Example (postflop): on the flop, seat 0 bets 1 and seat 1 folds. Seat 0's
  1-chip bet is returned, and seat 0 wins the preflop matched pot (for example
  4 chips); seat 1 loses only its prior matched contribution, not the
  uncalled bet.
- Because prior streets are always matched in heads-up play, the fold refund
  only needs the current-street difference; the implementation uses
  `street_committed`.

### Showdown, ties, and odd chip

- Each seat's best five-card hand is chosen from its two hole cards plus the
  five board cards (21 five-card subsets).
- Higher `HandValue` wins the entire pot. Equal `HandValue` splits the pot.
- Odd chip rule: on an odd split pot, the extra chip goes to the non-button
  seat, i.e. the first seat left of the button in heads-up play. The
  receiving seat is recorded in `HandResult::odd_chip` and `awards`.
- With equal starting stacks and all matched heads-up contributions, every
  showdown pot is `2 * contribution` and therefore even; the odd-chip rule is
  implemented defensively and unit-tested directly, but is not reachable in
  ordinary two-player play from equal starting stacks.
- `HandResult::awards` always sums to `HandResult::pot`. Uncalled bets were
  already refunded to stacks and are not part of the awarded pot.
- At showdown `HandResult::showdown` contains the five-card board, each seat's
  hole cards, `HandValue`, and the exact selected `best_five` cards. A
  fold result has `folded = Some(seat)` and `showdown = None`.

### Match end

A hand settles into `Phase::HandComplete`. `Game::is_match_over` becomes true
when the hand is complete and either seat has stack 0. At that point
`Game::match_winner()` is the other seat, `legal_actions()` is empty, and both
`apply(Action::NextHand)` and `start_next_hand` reject with
`Reject::MatchOver`. Stacks always sum to `2 * starting_stack` at every point
(stacks plus pot during a hand).

## State machine, events, and rejection

- `Game::new` immediately deals hand 1; there is no waiting-for-deal phase.
- `Game::apply(action)` uses the current actor. After settlement only
  `Action::NextHand` is accepted; while a hand is live, `NextHand` returns
  `Reject::HandInProgress`.
- `Game::apply_as(seat, action)` additionally checks that `seat` is the
  current actor and returns `Reject::WrongPlayer { expected, actual }`
  otherwise. `NextHand` is not seat-specific and is forwarded to `apply`
  ignoring `seat`.
- Invalid actions return `Reject::IllegalAction { action }`, and completed
  hands reject betting actions with `Reject::HandComplete`. Rejections never
  mutate state; `state_hash()` is unchanged.
- `legal_actions()` returns a fixed-capacity `LegalActions`: fold, check or
  call, and bet or raise in canonical order. After a settled hand it returns
  `[NextHand]` while the match is live and is empty when the match is over.
- `Event` carries action details: fold includes the `HandResult`; check/call
  include whether the betting round closed; bet/raise include chips put in,
  resulting street bet level, and whether the actor is all-in; `NextHand`
  includes the new hand number, button, and seed. Query the `Game` for full
  resulting state and `hand_result()`.

## Hand evaluator

`evaluate_five`, `evaluate_seven`, `evaluate`, and `best_five` implement
allocation-free evaluation:

- Categories in ascending order: `HighCard`, `OnePair`, `TwoPair`,
  `ThreeOfAKind`, `Straight`, `Flush`, `FullHouse`, `FourOfAKind`,
  `StraightFlush`.
- `A-2-3-4-5` is a five-high straight (and five-high straight flush). No
  wrap-around straights (`Q-K-A-2-3` is not a straight).
- `HandValue` is category plus `[u8; 5]` kickers, most significant first,
  raw rank indices `Two = 0` through `Ace = 12`, trailing zeros unused.
  Comparison is lexicographic category then kickers.
- Kicker layouts:
  - high card: 5 ranks descending;
  - one pair: pair, 3 kickers;
  - two pair: high pair, low pair, kicker;
  - trips: trips, 2 kickers;
  - straight/straight flush: high rank (wheel uses `5` = index 3);
  - flush: 5 ranks descending;
  - full house: trips, pair;
  - quads: quad, kicker.
- `best_five` / `evaluate` accept 5..=7 cards. For 7 cards all 21 five-card
  subsets are scored; ties keep the first subset in ascending bitmask order
  over the input slice, so selection is deterministic. `evaluate_seven`
  returns the value; `best_five` returns `BestFive { value, cards }`.

## Masked views

`Game::masked_view(viewer)` returns a `MaskedView` containing:

- own hole cards (`hole_cards()`, `viewer_hole_cards`),
- live board as `[Option<Card>; 5]` plus `board_len` (unused slots are `None`,
  never placeholder cards),
- stacks, commitments, pot, street/phase, button, blinds, bet sizes, cap,
  current bet, `to_call`, `bet_units`, current player,
- `legal_actions` for the active actor and `viewer_legal_actions()` for the
  viewer,
- completion, match-over, and `match_winner`,
- redacted `MaskedResult` once settled.

Hidden data is not stored in the view at all:

- opponent hole cards appear only as `opponent_hole_count == 2` and
  `HoleCardView::Hidden` sentinels from `opponent_hole_cards()` /
  `seat_hole_cards(seat)`; only the viewer's own seat returns
  `HoleCardView::Visible(card)`;
- no shuffle seed, RNG state, burn cards, or remaining deck order;
- `MaskedResult` has `viewer_hand_value` but never opponent hole cards or the
  opponent's hand value, even at showdown.

The full `Game` exposes everything, including both hole cards, remaining deck,
seed, RNG state, and full `HandResult::showdown` hole cards.

## State hash encoding

`Game::state_hash()` is FNV-1a 64 (offset basis `0xcbf29ce484222325`, prime
`0x100000001b3`) over the following bytes in order. Integers are
little-endian. Card = one byte canonical index `0..=51`. Seat = one byte
(`Zero = 0`, `One = 1`). Boolean = one byte `0` or `1`.

1. ASCII bytes `LDLTPOKER`, then version byte `1` (`STATE_HASH_VERSION`).
2. Config:
   - `seed` u64,
   - `starting_stack` u32,
   - `small_blind` u32,
   - `big_blind` u32,
   - `small_bet` u32,
   - `big_bet` u32,
   - `max_raises` u8.
3. Hand state:
   - `hand_number` u32,
   - `hand_seed` u64,
   - `rng_state` u64,
   - button seat u8,
   - current street index u8,
   - phase: `0` then street index for `Betting(street)`, or `1` then `0` for
     `HandComplete`,
   - current player: `0` for `None`, or `1` then seat u8,
   - live board length u8, then each live board card,
   - for seat 0 then seat 1: each of the two hole cards,
   - remaining deck length u8, then each remaining card bottom-to-top,
   - for seat 0 then seat 1: `stack` u32, `committed` u32,
     `street_committed` u32, folded u8,
   - `current_bet` u32,
   - `bet_units` u8,
   - `needs_to_act[0]` u8, `needs_to_act[1]` u8,
   - hand result tag u8: `0` if `None`; `1` followed by:
     - `hand_number` u32, `pot` u32, `awards[0]` u32, `awards[1]` u32,
     - folded optional seat (tag `0`, or `1` + seat u8),
     - odd-chip optional seat (same encoding),
     - showdown tag u8: `0` if `None`; `1` followed by five board cards,
       then for each showdown hand in seat order:
       - seat u8,
       - two hole cards,
       - category index u8,
       - five kicker bytes,
       - five `best_five` card bytes.

Golden state hashes:

- Seed 0, initial deal: `0x861c3984a147a7d6`.
- Seed 0, after seat 0 `Call`: `0xab67e4fcf0b7b04f`.
- Seed 0, after seat 1 `Check` (flop dealt): `0x3d88a872b7d320c5`.
- Seed 0, after check-down showdown (seat 1 wins): `0xd0704cd2e06099f7`.
- Seed 42, initial deal: `0x4961c6bf5d86011e`.
- Config seed 1, stack 6, blinds 1/2, bets 2/4, after `Raise`, `Raise`,
  `Call` all-in run-out: `0x0e240172e9201c9b`.

The hash covers hidden state (hole cards, remaining deck, RNG state), so it
is an identity/replay fingerprint, not a commitment safe to publish.
