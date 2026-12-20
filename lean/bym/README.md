# Lean 4 model and proofs for `ldlt-bym`

This directory formalizes the deterministic, `no_std`, tick-driven Byte-Y-Mice
engine in `crates/ldlt-bym` (`src/lib.rs`, `src/level.rs`, and its built-in
level/tests). It mirrors the stored state fields, ASCII level construction,
seeded LCG, mouse actions, pickup and timer behavior, every creature kind, the
explicit friendly rules, lives/status transitions, and `Game::step`, and
includes a Rust/Lean differential conformance bridge.

All core proofs are ordinary kernel-checked Lean proofs: no `sorry`, no
`native_decide`, and no added axioms. Lean core is used without Mathlib.


See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).
## Scope and model

| File | Contents |
| --- | --- |
| `LdltBym/Types.lean` | Constants, `Pos`/`Dir`/`Cell`/`Creature`/`Action`/`Status`/`Event`, capped outdoor event push, exact `UInt32` LCG `Rng`, saturating arithmetic helpers |
| `LdltBym/Core.lean` | `Game` state, 15×19 grid helpers and ASCII parser, `DEMO_LEVEL`, all pickups/timers, friendly/contact rules, creature AI (`Cat`, `Dog`, `Squirrel`, `Snake`, `Hawk`, `Owl`), `Game::step` and helpers |
| `LdltBym/Invariant.lean` | `Inv`, `WalkInv`, construction invariants, preservation proofs for every transition helper and full `step`, reachability, exact transition/rejection/friendly-rule/timer/wall/terminal equations |
| `LdltBym.lean` | Library root importing the model and proof modules |
| `Main.lean` | Executable Lean conformance oracle emitting the canonical report |
| `rust_conformance/` | Standalone Rust package (own `[workspace]`) producing the same report directly from `ldlt-bym` |
| `check_conformance.sh` | Builds both sides and diffs their outputs byte for byte |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `lakefile.toml`, `lake-manifest.json` | Library and `bym_conformance` executable |

## Proved guarantees

### State and construction invariants

`Inv g` bounds every stored field and ties the derived grid count to state:

- mouse and mouse-home positions are in bounds (`r < 15`, `c < 19`);
- creature list length equals `creatureCount` and is at most `MAX_CREATURES = 12`;
- every creature has in-bounds `pos` and `home`, `scared ≤ 40`,
  `respawn ≤ 20`, and `timer ≤ 1`;
- `crumbsRemaining = crumbCount g.cells` (a full grid recount of `Crumb` and
  `Cheese` cells);
- `score ≤ 65535`, `lives ≤ 3`, `Playing → 0 < lives`, and
  `Won → crumbsRemaining = 0`;
- `biteBackTicks ≤ 40`, `shieldTicks ≤ 50`, `speedTicks ≤ 35`,
  `bootsCharges ≤ 255`, `bootsCooldown ≤ 10`, and `tick < 2^32`;
- `events.length ≤ 16`.

`WalkInv g` records that the mouse cell and every creature `pos`/`home` cell
are non-wall (`Cell ≠ Wall`).

- `fromAscii_inv` proves `Inv (Game.fromAscii map seed)` for every map and seed
  (the parser is total; its induced mouse/creature bounds and timers satisfy
  `Inv`). The Rust constructor's row/column assertions and panic behavior are
  outside the model shape assumptions.
- `reset_eq_new` and `resetWithSeed_eq` state `g.reset = Game.new` and
  `g.resetWithSeed level seed = Game.fromLevel level seed`.

### Transition preservation and reachability

Every transition component is proved to preserve `Inv` and `WalkInv`:

- pickups (`Crumb`, `Cheese`, `Shield`, `Speed`, `Boots`, including cat scare
  and saturating score/charge updates);
- contact/harm, one-hit shield absorption, cat bite and respawn countdown,
  life loss and position reset;
- mouse `Move`, `Jump` (boots charge/cooldown, wall/landing checks, second speed
  step), and `Wait`;
- cat, dog, squirrel (crumb scavenge/relocation), snake, hawk (swoop and
  patrol), and owl movement, including hidden creature slot/capacity handling;
- event log clearing/truncation, tick wrap `nextTick`, bite-back/shield/speed/
  cooldown decrements, win check, and full `Game.step`.

`reachable_valid` packages `Inv ∧ WalkInv` for the reachable-state relation
(base states are `fromAscii` states carrying `WalkInv`; closed under `step`).
Corollaries give step preservation of crumb/count consistency, mouse/creature
wall freedom, timer bounds, lives bound, creature count/length, and position
bounds. `step_preserves_event_bound` gives the ≤16 event bound.

### Exact transition, rejection, and friendly-rule equations

All helper pieces have exact unfolded equations, including:

- pickup equations for every pickup cell, with exact score, crumb count, timer,
  charge, cooldown, cat-scare, and emitted event;
- `harmBy_shield_absorbs` / `harmBy_no_shield`; life loss branches
  `loseLife_eq_gameover` and `loseLife_eq_reset`;
- friendly characterizations: `isFriendly_dog_iff` (`Dog` friendly iff
  `shieldTicks > 0`), `isFriendly_owl_iff` (`Owl` friendly iff last action is
  `Wait`), others never friendly; `applyContact_dog_friendly` /
  `applyContact_dog_hostile`, `applyContact_owl_friendly` /
  `applyContact_owl_hostile`, `applyContact_cat_scared` / `_hostile`;
  `moveDog_friendly_holds` (friendly dog holds position);
- win check: `winCheck_zero` / `winCheck_nonzero` / `winCheck_zero_status`;
- terminal absorption: `step_terminal_eq`, `step_terminal_status`,
  `step_terminal_absorbing`, `step_terminal_won`, `step_terminal_gameOver`
  (non-`Playing` steps clear events, leave tick and all other fields unchanged);
- exact rejections/blocks: `doMove_none`, `doJump_none`, `doJump_no_boots`,
  `tryStepMouse_blocked_wall`, `tryStepMouse_blocked_outOfBounds`;
- timer decrements: `tickEffects_biteBack`, `tickEffects_shield`,
  `tickEffects_speed`, `tickEffects_cooldown`, and
  `tickEffects_bootsCharges` (charges unchanged by ticking);
- deterministic properties: `step_congr`, `fromAscii_congr`,
  `reset_eq_new`, `resetWithSeed_eq`.

## Conformance coverage

`./check_conformance.sh` compares two independently implemented oracles (Lean
model vs `ldlt-bym` Rust crate) byte-for-byte:

- **Seeded LCG vectors**: seeds `0, 1, 42, 0xC0FFEE, 0xDEADBEEF, 0xFFFFFFFF`
  with `next_u32`, `next_range(7)`, `next_range(0)`, and `next_range(100)`.
- **Initial states**: built-in demo level plus seeds `42`, `0`, and `u32::MAX`
  (full grid, mouse/creatures, timers, events).
- **Scripted traces**: 23 fixtures with complete post-step state on every
  action, covering the built-in demo, an open arena, blocked walls, crumb/win,
  partial crumbs, lives/game-over, cheese/bite-back and respawn, shield/absorb,
  shield/speed/boots timer expiry, speed boost, jumpy boots/cooldown/charges,
  hostile/friendly dog, owl quiet/hostile, snake patrol/danger, hawk swoop,
  squirrel crumb relocation, 16-cat capacity truncation, all pickups, and
  zero-crumb instant win. Traces include `Move`/`Jump` in every direction,
  `Dir::None` variants, `Wait`, terminal actions, and every event payload.
- **Reset probes**: reset to built-in demo after mutation and reset-with-seed
  to a custom ASCII level.
- **Seed-independence traces**: the same custom level/action sequence under
  seeds `0, 1, 42, u32::MAX`, comparing identical observable game state on every
  tick (the stored game RNG is unused by game logic; RNG API vectors are checked
  separately).
- **Bounded exhaustive transitions**: for three compact fixtures
  (`bounded_win`, `bounded_owl`, `bounded_cheese`), all 11 actions
  (`Move`×5, `Jump`×5, `Wait`) are explored to depth 3. Each fixture checks
  1,463 transitions (11 + 121 + 1,331), 4,389 total across all three, with
  full state serialization hashed by FNV-1a 64. The whole report is 666 lines.

The serialization includes all observable public state: tick, status, score,
lives, crumbs, all timers/charges, mouse/home/direction/last action, creature
count, every creature field and `is_friendly` result, all 285 grid cells, and
emitted events. Multi-event ticks occur in traces (up to 11 events in one
ticked state); the 16-entry cap and truncation are modeled by `pushEvent` and
proved to keep `events.length ≤ 16`.

## Trust boundaries and non-goals

- **Differential conformance, not a machine-checked refinement theorem.** The
  Rust and Lean oracles are separate implementations compared over the corpus
  above. This is L2 conformance, not L3 source-level equivalence.
- **Finite field widths.** Rust `u8`/`u16`/`u32` counters are `Nat` in the
  Lean state and bounded by `Inv`; saturating additions and tick wrap are
  modeled explicitly. `rng` uses exact wrapping `UInt32`.
- **ASCII constructor shape and panics.** Rust asserts `rows == 15`,
  `cols == 19`, 15 rows, and 19 bytes per row. The Lean parser is total and
  matches on well-shaped maps; extra/missing rows/bytes and Rust panics are not
  modeled/proved. Conformance only feeds 15×19 ASCII maps.
- **Creative representation choices.** The cell grid is a `Nat → Cell`
  function indexed `r * 19 + c` (positions are invariant-bounded); creatures
  are a packed `List Creature` of length `creatureCount`, observationally equal
  to Rust's contiguous live-prefix `[Option<Creature>; 12]`; events are a
  list capped at 16, equal to Rust's observable `EventLog` prefix (unused
  backing-buffer slots are unobservable). Out-of-bounds indexing is outside the
  invariant; Rust would panic there.
- **Walkability construction.** `WalkInv` is assumed for the base states of
  `Reachable` and is preserved by every `step`; blocked-wall rejection is
  proved exactly. The model does not prove that arbitrary custom ASCII maps
  place the mouse/every creature on non-wall cells (spawn markers parse to
  `Empty`, but no-walkability of arbitrary malformed maps is not formalized).
  Built-in/custom conformance maps exercise actual wall/movement behavior.
- **RNG observability.** The game's stored `Rng` is private in Rust and is not
  stepped by gameplay; Lean stores it and implements the same RNG operations
  (checked via golden vectors), but game-state serialization omits RNG state
  and instead checks seed independence of observable states.
- **Creature AI.** The deterministic movement algorithms are modeled exactly
  and conformance-checked; proofs cover state safety and preservation, not
  pathfinding optimality or strategic game-theoretic outcomes.
- **No `native_decide` or `sorry`.** All proofs above are kernel-checked; there
  are no trusted finite-computation escapes.

## Commands

From this directory (`~/elan/bin` must be on `PATH`):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./check_conformance.sh
```

Expected conformance output:

```text
conformance: Lean and Rust agree
```

The Rust conformance package has its own `[workspace]`, so it stays outside the
repository root Cargo workspace; `.lake/`, `rust_conformance/target/`, and
`rust_conformance/Cargo.lock` are ignored.

## Source crate

- crates/ldlt-bym (`src/lib.rs`, `src/level.rs`); docs: `crates/ldlt-bym/README.md`
