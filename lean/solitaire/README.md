# Lean 4 model and proofs for `ldlt-solitaire`

This project formalizes the deterministic Klondike solitaire state machine from
`crates/ldlt-solitaire` in Lean 4, proves its structural invariants and
transition properties, models the exact `ldlt-rng` SplitMix64 and
`ldlt-cards` descending Fisher-Yates shuffle, and checks Rust/Lean conformance
over seeded deals, legal action lists, scripted transcripts, rejects,
draw/recycle behavior, a complete win, and replay determinism.

See the [verification index](../README.md), [trust boundaries](../TRUST.md),
and [lessons and roadmap](../LESSONS.md).

## Scope and model

| File | Contents |
| --- | --- |
| `LdltSolitaire/Types.lean` | `Card` (`Fin 52`), `Suit`, `Color`, `Config`, `DrawMode`, `PileRef`, `Action` (`draw`, `recycle`, `move`), structured `Reject`, `Event`, `TableauCard`, `Game`, getters, `isWon`, `allCards` |
| `LdltSolitaire/Rules.lean` | Exact card/color/build-rank rules, `checkTableauPlace`, `checkFoundationPlace`, `checkMoveBody`, `checkMove`, `checkAction`, `applyUnchecked`, `apply`, `applyWithState`, and deterministic `legalActions` enumeration order |
| `LdltSolitaire/Rng.lean` | SplitMix64 (`nextU64`, unbiased `nextBounded`), exact descending Fisher-Yates swap loop, golden SplitMix/bounded-draw theorems |
| `LdltSolitaire/Deal.lean` | Standard deck, shuffled seeded deal (`newGame`), explicit deck/permutation constructors with `DealError`, golden shuffle slice theorem |
| `LdltSolitaire/Hash.lean` | Exact FNV-1a 64 state hash over seed LE bytes, draw count, tableau length/card/face-up bytes, stock, waste, and suit-ordered foundations |
| `LdltSolitaire/Invariants.lean` | Column hidden-prefix/face-up-run invariant, foundation ascending/suit invariant, card conservation, shuffle/deal conservation proofs, validation specification lemmas, rejection no-mutation theorem, recycling shape proofs |
| `LdltSolitaire/MoveProofs.lean` | Per-move invariant preservation (tableau/tableau, tableau/foundation, waste/tableau, waste/foundation, foundation/tableau), all-action preservation, rejection corollaries, win lockout, recycling round-trip, golden deal/hash vectors |
| `Main.lean` | Executable Lean conformance oracle |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`) producing the byte-identical report from the actual crate |
| `check_conformance.sh` | Builds both sides and byte-diffs their reports |

The model keeps the live pile lists and face-up flags directly, mirroring the
crate's observable state and exact rejection/event/legal-action order. Column
indices and counts are `Nat`s in Lean; the conformance harness feeds `u8`
values from the Rust API.

## Proved guarantees

All proofs are ordinary kernel-checked Lean 4 proofs using Lean core only: no
Mathlib, no `sorry`/`admit`, no added axioms, and no `native_decide`. Concrete
vectors are checked by kernel `decide`.

- **Tableau invariant** (`ColumnInv`, `ColumnWeakInv`): each column is a
  face-down prefix followed by a face-up suffix whose cards form strictly
  descending alternating-color runs; every nonempty column has a face-up top.
  `legal_action_preserves_tableau_columns` and
  `applyWithState_ok_preserves_inv` show every legal action preserves it.
  `ColumnInv.appendRun` proves destination placement (including multi-card
  runs), and `ColumnWeakInv.take` + `columnWeakInv_flipLastFaceUp` prove source
  truncation and automatic face-up expose flipping.
- **Face-up / hidden rules**: `findFaceDown_none_iff` characterizes face-down
  selection; `legal_tableau_tableau_run_face_up`,
  `legal_tableau_foundation_run_face_up`, and `illegal_face_down_checked`
  capture the selection checks; `flipLastFaceUp_exposes` gives the exact
  auto-flip and `Event::Moved.exposed` result.
- **Foundation invariant** (`FoundationPileInv`): each foundation holds only
  cards of its suit with ace-based build ranks `0, 1, ..., len - 1` in index
  order; length is at most 13. `foundation_append_of_check`,
  `FoundationPileInv.dropLast`, and `legal_action_preserves_foundations` prove
  legal moves preserve it.
- **Card conservation and no duplication**: `GameInv` carries
  `g.allCards.Perm (List.finRange 52)`, giving `GameInv.cards_nodup`,
  `GameInv.cards_length` (52), and `GameInv.cards_every_card` (every card is
  present). `dealUnchecked_cards_perm` proves dealing preserves the deck
  multiset; `shuffleFrom_perm`/`shuffleCards_perm` prove Fisher-Yates preserves
  the standard deck permutation; `newGame_inv` and `newGame_cards_conserved`
  establish conservation for seeded games. Per-move tableau/foundation update
  multiset proofs use `flatMap_move_perm_lt`, `flatMap_move_perm_gt`,
  `flatMap_append_at_perm`, and `flatMap_remove_suffix_perm`; every legal
  action preserves conservation (`legal_action_preserves_card_conservation`).
- **Rejection does not mutate state**: `applyWithState_error_unchanged`,
  `applyWithState_error_checkAction`, and `apply_reject_unchanged` prove that an
  error returns the exact `Reject` and leaves the state unchanged. The
  conformance report additionally marks every rejected scripted step
  `unchanged=true`.
- **Stock/waste and recycling**: `drawLoop_perm`/`drawMany_perm` prove drawing
  transfers the same multiset; `recycle_stock_reverse` and
  `recycle_waste_empty` prove recycling reverses waste into stock and empties
  waste; `recycle_drained_stock_restores` and `full_pass_recycle_restores`
  prove a full drawn pass restores the original stock and repeating order.
- **Win condition**: `isWon_eq_true_iff` characterizes a win as four
  foundations of 13 cards; `isWon_remaining_zero`,
  `isWon_foundations_flat_length`, and `isWon_cards_in_foundations` show the
  foundation count is 52 and all other piles are empty;
  `isWon_checkAction_gameOver`, `isWon_legalActions_empty`, and
  `isWon_apply_rejected` prove all actions are rejected as `GameOver` and
  `legalActions` is empty after a win.
- **Golden vectors**: kernel-checked theorems for the seed-0 Draw-1 and
  seed-42 Draw-3 initial hashes, full initial tableau/stock layouts, first draw
  hashes, and `ldlt-cards` shuffle slice vectors (`golden_seed_zero_draw_one_*`,
  `golden_seed_42_draw_three_layout`,
  `golden_draw_one_seed_zero_hash`, `golden_draw_three_seed_42_hash`,
  `deck_shuffle_seed_zero_golden`), plus SplitMix/bounded golden draws in
  `Rng.lean`.

## Conformance coverage

`./check_conformance.sh` builds the Lean oracle and the Rust conformance
package, runs both directly against the modeled engine and the actual crate,
and byte-diffs the reports. The report has **211 lines, 21,227 bytes**:

- **Golden and corpus deals**: 9 full-layout/state-key deals (seeds `0`, `1`,
  `42`, `123`, `4294967295`, `0xDEADBEEF`, `u64::MAX`, both draw modes) plus
  32 corpus hashes/stock-top lines for seeds `0..15` in both draw modes. Each
  full key includes seed, draw count, status, won flag, remaining count, hash,
  stock, waste, all four foundations, and all seven tableau columns with
  face-up flags.
- **Manual shuffle parity**: 9 configurations compare `Game::new` against
  `Deck::standard().shuffle(&mut SplitMix64::new(seed))` + `Game::from_deck`.
- **Initial legal actions**: exact action lists and enumeration order for four
  configurations.
- **Scripted transcripts**:
  - `seed0_draw_and_moves`: draw, recycle rejection, legal tableau run move,
    legal foundation move, and structured rejections.
  - `seed42_three_draw`: draw-three, foundation rejects, second draw, tableau
    mismatch, stock-not-empty recycle reject.
  - `seed42_full_pass_recycle`: 8 draws, recycle, repeat 8 draws, recycle,
    draw; verifies hash and stock restoration across passes.
  - `scripted_validation`: 17 actions covering foundation suit mismatch,
    tableau build mismatch, source empty (tableau/foundation/waste),
    empty-column-needs-king, face-down card selection, foundation not next,
    not-enough-cards, invalid counts, same-pile destination, invalid tableau
    column 7, stock source, and legal foundation moves.
- **Complete win**: 76-action scripted full win with per-step events and hashes,
  winning final state, empty legal actions, replay hash equality, and
  `GameOver` rejections with `unchanged=true`.
- **Drained stock/waste rejects**: an explicit deck drains all 24 stock cards
  into clubs and spades foundations, then checks `StockEmpty`, `WasteEmpty`,
  `SourceEmpty(Waste)`, and a tableau build mismatch, each unchanged.
- **Replay and validation**: same-seed equality/hash, different seed and draw
  mode hash sensitivity, hidden-card hash sensitivity, draw history hash
  match, `from_deck`/`from_permutation` equality, Draw-1 full-pass restoration,
  and `IncompleteDeck`/`DuplicateCard` error formatting.

The Rust package is linted with `cargo fmt --check` and
`cargo clippy --all-targets -- -D warnings`.

## Trust boundaries and non-goals

- **L2 evidence, not L3 refinement.** The Lean model and Rust crate are
  compared over the corpus above; there is no machine-checked extraction or
  refinement bridge from the Rust source to Lean.
- **Bounded `nextBounded` fuel.** The SplitMix64 rejection-sampling loop is
  modeled with a 1000-draw fuel cap over `Nat` with exact 64-bit wrapping.
  For bounds `2..=52` a rejection has probability below `52 / 2^64`; all
  golden and conformance seeds follow the ordinary accepted-draw path, and
  the SplitMix/bounded golden vectors are kernel-checked.
- **Live-state representation.** Lean stores live pile lists and `Nat`
  indices/counts. Rust fixed arrays can contain stale unused slots beyond the
  live length, so raw `Game == Game` comparison after a full recycle can be
  false even when all observable fields and the state hash match; conformance
  therefore checks hash/observable state for that pass. The Lean model covers
  all valid `u8` column/count inputs and rejects wider values by the same
  column-range/count checks; malformed raw struct states not constructible
  through the public API are out of scope.
- **Explicit permutation validation.** `fromPermutation`/`fromDeck?` model the
  duplicate/length error outcomes; the invariant theorem
  `dealUnchecked_inv` is stated for any deck that is already a permutation of
  the 52 cards. `from_deck` length-only validation matches the Rust code.
- **Unreachable run rejection.** `Reject::RunNotDescendingAlternating` is
  modeled with the exact check order and covered by the rule functions and
  invariants, but cannot be constructed through the crate's public API from a
  valid deal (legal moves preserve column validity), so it is not forced in
  the public-API conformance report.
- **No termination/game-tree claims.** No theorem asserts game length bounds,
  solver completeness, or optimal play; the proof boundary is the deterministic
  state machine, its invariants, rejection behavior, win lockout, recycling,
  and golden vectors.

## Commands

From this directory (`$HOME/.elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake build solitaire_conformance
./check_conformance.sh
```

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and Rust
stable for `rust_conformance`. Generated `.lake/` and
`rust_conformance/target/` artifacts are ignored.

## Source crate

- `crates/ldlt-solitaire` (`src/lib.rs`, `tests/golden.rs`, `tests/rules.rs`,
  `README.md`)
- Dependencies modeled: `crates/ldlt-cards` (`src/card.rs`, `src/deck.rs`) and
  `crates/ldlt-rng` (`src/lib.rs`)
