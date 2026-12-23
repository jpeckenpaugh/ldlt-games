# Lean 4 model and proofs for `ldlt-cards`

This directory formalizes the deterministic, allocation-free card primitives
from `crates/ldlt-cards/src/{card,cardset,deck}.rs` and provides an independent
Rust/Lean differential conformance bridge.

See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) ·
[lessons and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltCards/Basic.lean` | `Color`, `Suit` (`CLUBS`..`SPADES`), `Rank` (`TWO`..`ACE`), `Card` wrapping `Fin 52`, canonical encoding `suit * 13 + rank`, totalized `rank`/`suit`/`color`/`display`, and canonical index order |
| `LdltCards/CardSet.lean` | Semantic `CardSet` as `Fin 52 → Bool`, bitwise `union`/`intersection`/`difference`/`complement`, `insert`/`remove` with Rust flags, `len`, `isEmpty`/`isFull`, forward/reverse iteration, `CardSetIter` (`next`/`nextBack`/`sizeHint`), and executable `bits`/`fromBits` |
| `LdltCards/CardSetProofs.lean` | Set algebra, De Morgan/complement laws, cardinality/inclusion-exclusion/complement counts, insertion/removal cardinality, iteration membership/order/length, and bit roundtrip/masking laws |
| `LdltCards/Rng.lean` | SplitMix64 (wrapping `u64` state and finalizer), fueled bounded rejection sampler, permutation predicate, descending-in-place Fisher–Yates loop (`shuffleLoop`), and list permutation application (`applyPerm`) |
| `LdltCards/Deck.lean` | `Deck` over live cards bottom-to-top, `standard`, `euchre`, `fromCards` validation, `draw`, ordered `remove`, `shuffle`, validity/distinctness/capacity, and all operational proofs |
| `LdltCards/Golden.lean` | Kernel-checked full-list and final-state golden shuffle vectors for standard, euchre, and custom decks, plus documented first/last-eight corollaries |
| `LdltCards.lean` | Root library module importing all model and proof modules |
| `Main.lean` | Executable Lean conformance oracle emitting the deterministic report |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`, package `cards_conformance`, driving `ldlt-cards` and `ldlt-rng`) emitting the exact same report |
| `check_conformance.sh` | Builds both sides and byte-diffs their reports |

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core without
Mathlib, without `native_decide`, and without `sorry`/`admit` or added axioms.
Finite golden shuffle vectors use kernel `decide` with a raised recursion depth
for the long literal index lists.

- **Suit / rank / card encoding**
  - `Suit.fromIndex_index`, `Suit.index_fromIndex`,
    `Suit.fromIndex_eq_some_iff`; the analogous rank roundtrips and rejection
    for indices outside `0..3` / `0..12`.
  - Suit color laws (`Suit.color_clubs`, `Suit.color_diamonds`,
    `Suit.color_hearts`, `Suit.color_spades`, `Suit.color_all`) and exact
    red/black characterizations (`Suit.color_red_iff`,
    `Suit.color_black_iff`).
  - `Card.index_lt_52` makes every card index valid by construction;
    `Card.index_new` proves `suit * 13 + rank`; `Card.rank_new`,
    `Card.suit_new`, `Card.color_new` prove component roundtrips;
    `Card.new_rank_suit` proves every one of the 52 cards is reconstructed
    from its rank/suit; `Card.fromIndex_index`, `Card.index_fromIndex`,
    `Card.fromIndex_eq_some_iff`, and `Card.fromIndex_ge_52` prove
    encode/decode roundtrips and out-of-range rejection.
  - `Card.compareIndex_eq_lt_iff`, `Card.le_iff`, `Card.le_total`,
    `Card.le_antisymm` establish canonical index ordering; display fixtures
    are checked in `display_*`.
- **`CardSet` algebra, cardinality, iteration, and bits**
  - Union/intersection commutativity, associativity, idempotence, identity and
    absorbing elements; difference as intersection with complement;
    `union_difference_intersection`, De Morgan laws, complement involution and
    `union_complement` / `intersection_complement`.
  - Cardinality: `len_empty`, `len_full`, `len_le_52`,
    `len_complement_add`, `len_union_add_intersection`,
    `len_difference_add_intersection`, `len_insertCard`, `len_removeCard`,
    insertion/removal flag and length lemmas, `isEmpty`/`isFull`
    characterizations.
  - Iteration: `iterList_nodup`, `iterList_sorted` (strictly ascending
    canonical indices), `iterList_sorted_strict`, `iterList_length`,
    `iterList_mem_iff`; reverse iteration length/membership/nodup and
    descending order (`iterRevList_sorted`).
  - Raw bits: `bits_lt` (`bits < 2^52`), `bits_fromBits`
    (`bits(fromBits n) = n % 2^52`), `fromBits_bits` (roundtrip),
    `fromBits_high_bits_irrel` (bits 52 and above ignored).
- **Deck constructors, validation, draw, and remove**
  - `standardCards_length = 52`, `standardCards_nodup`,
    `standardCards_map_index` (ascending `0..51`), `standardCards_mem`
    (every card present), `standard_valid`, `standard_len = 52`,
    `standard_isFull`, `standard_contains`.
  - `euchreCards_length = 24`, `euchreCards_nodup`, `euchre_valid`,
    `euchre_len = 24`, `euchre_cards_indices` (exact ascending list
    `7..12, 20..25, 33..38, 46..51`), `euchre_ranks_between`,
    `euchre_mem_of_rank_range`, and `euchre_exact_ranks_nine_to_ace`:
    a card is in the euchre deck iff its rank is nine, ten, jack, queen, king,
    or ace, across all four suits.
  - `fromCardsAux_ok_iff` and `fromCards_eq_ok_iff` give exact success
    semantics (length ≤ 52, `Nodup`, input order preserved). Capacity
    rejection is `fromCards_tooMany`; duplicate rejection is
    `fromCards_duplicate_rejected`, naming the repeated card.
    `fromCards_ok_valid` yields the deck invariant.
  - `popLast?_spec`, `draw_none_iff`, `draw_some_spec`, `draw_len`,
    `draw_valid`: `draw` pops the top/end card, leaves the remaining prefix in
    order, decreases length by one, and preserves validity.
  - `removeFirstCard_flag`, `remove_false_cards`,
    `removeFirstCard_spec_true`, `remove_spec_true`, `removeFirstCard_nodup`,
    `remove_valid`: `remove` removes the first matching card preserving the
    order of all others, returns the Rust boolean flag, leaves the deck
    unchanged when absent, and preserves validity.
- **Deterministic shuffle**
  - `nextBoundedFuel_lt` proves every bounded draw is below its positive bound;
    `nextBounded_lt` specializes it to the fixed fuel budget.
  - `isPerm_swapFin`, `shuffleLoop_isPerm`, `fisherYates_isPerm`, and
    `applyPerm_perm` prove the descending Fisher–Yates loop produces a
    permutation of positions/cards; `shuffleCards_perm`,
    `shuffleCards_length`, `shuffleCards_nodup`, `shuffle_valid`, and
    `shuffle_len` lift this to decks. `shuffle_empty` and `shuffle_singleton`
    prove zero-draw boundary behavior.
  - `Golden.lean` checks full shuffled index lists and final SplitMix64 states
    for standard seeds `0, 1, 42`, euchre seeds `0, 42`, and custom-deck seed
    `7`, plus the documented first/last-eight vectors and lengths.

## Conformance coverage

`./check_conformance.sh` builds both oracles and diffs their reports byte for
byte. The current report is **126 lines, 13,231 bytes** and covers:

- **Cards**: all 4 suits (index, name, symbol, color, `from_index` roundtrip),
  all 13 ranks, and all 52 cards (index, compact display, rank/suit index,
  color, encode/decode roundtrip); missing decode fixtures at 4/13/52/255;
  `TD` fixture and canonical sorting of `[AS, 2C, KH]` to `[0, 37, 51]`.
- **`CardSet`**: empty/full and sets `A = {0,1,2}`, `B = {2,3}` with raw bits,
  length, forward/reverse iteration; union/intersection/difference/complement
  results; `from_bits` of `u64::MAX` (high bits masked) and a mixed
  high-bit/bit-51 input; insert/duplicate-insert/remove/repeat-remove return
  flags and lengths; bidirectional iterator interleaving and `size_hint`; 18
  Boolean set-algebra/cardinality law checks.
- **Decks and validation**: full standard 52-card listing (indices and display
  strings, capacity, distinctness, contains-all, top card `AS`) and 24-card
  euchre listing (all ranks nine through ace, distinctness, top `AS`); five
  standard draws and four small-deck draws; seven `from_cards` cases covering
  order preservation/reverse draws, duplicate at head and later position,
  too-many with duplicate precedence, full 52-card success, and empty success;
  standard/small/absent ordered removals.
- **RNG vectors**: SplitMix64 `next_u64` vectors for seeds 0 and 42 and the
  ten-draw `next_bounded(6)` stream with final state.
- **Shuffle vectors (13 runs)**: standard seeds `0, 1, 42, 12345, 51966,
  u64::MAX`; euchre seeds `0, 42, 0x0123456789ABCDEF`; custom 6-card deck seeds
  `7, 99`; empty and singleton decks. Each line reports full shuffled indices,
  final RNG state, length, distinctness, and permutation check against the
  input deck.

## Trust boundaries and non-goals

- **L2 differential conformance, not L3 refinement.** The Lean model and Rust
  crate are compared over the report corpus above; Rust source is not
  mechanically proved equivalent to Lean. No extraction or generated
  refinement bridge is provided.
- **Typed card model boundary.** `Card` stores `Fin 52`, so invalid raw byte
  values are unrepresentable in the model. Rust `from_index` accepts `u8` up to
  255; the Lean decoder is modeled over `Nat` and conformance checks rejection
  beyond 51 (including 52 and 255). Malformed raw bytes are outside the model.
- **`CardSet` bit boundary.** Set algebra and cardinality are proved over the
  semantic predicate `Fin 52 → Bool`; raw `u64` behavior is represented by
  executable `bits`/`fromBits` with proved 52-bit roundtrip and high-bit masking.
  Rust `u64` inputs above 52 bits are checked for `u64::MAX` and mixed bits in
  conformance and covered by the proved modulo-2^52 bit law.
- **Deck storage abstraction.** Rust stores a fixed `[Card; 52]` array plus
  `len` with placeholder slots; the Lean `Deck` stores only the live ordered
  list. Unused slots are always reset to the placeholder, so this matches the
  observable `cards()`/`remaining()` slice and derived equality; raw array
  layout is not modeled.
- **Bounded rejection-loop fuel.** `SplitMix64.nextBoundedFuel` models Rust's
  unbounded rejection-sampling loop with explicit fuel (`boundedFuel = 64`).
  The runtime of the Rust loop is not proved to terminate; instead
  `nextBoundedFuel_lt` proves every returned value is in bounds, and the
  conformance corpus plus golden shuffle theorems check the exact stream on
  tested seeds/bounds. The threshold is modeled as `2^64 mod bound`, matching
  Rust's `bound.wrapping_neg() % bound` for every positive bound used here
  (1..52); this arithmetic equivalence is not separately proved as a general
  theorem.
- **Unbounded shuffle sizes.** Fisher–Yates permutation proofs are generic over
  `n : Nat`, but deck conformance only exercises lengths 0, 1, 6, 24, and 52.
  Search/gameplay rules and other card crates (`ldlt-euchre`, poker, etc.) are
  out of scope for this crate project.

## Commands

From this directory (`${HOME}/.elan/bin` must be on `PATH` for Lean):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build cards_conformance
./check_conformance.sh
cargo fmt --manifest-path rust_conformance/Cargo.toml --check
cargo clippy --manifest-path rust_conformance/Cargo.toml --all-targets -- -D warnings
```

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and Rust
stable for `rust_conformance`. The Rust package has its own `[workspace]`
marker so it stays outside the repository Cargo workspace; `.lake/`,
`rust_conformance/target/`, and `rust_conformance/Cargo.lock` are ignored
build artifacts.

## Source crate

- `crates/ldlt-cards/src/{lib,card,cardset,deck}.rs`
- Docs: `crates/ldlt-cards/README.md`, `crates/ldlt-cards/docs/CARDS.md`
- Dependency: `crates/ldlt-rng`
