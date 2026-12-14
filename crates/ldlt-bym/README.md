# ldlt-bym

A deterministic, `no_std`, tick-driven **Byte-Y-Mice** maze-chase engine.

The player is a mouse eating crumbs in a maze while cats and other creatures
roam. Clear all crumbs and cheese to win. Power-ups grant temporary abilities,
and some creatures turn friendly under explicit, deterministic conditions.

## Install

```toml
[dependencies]
ldlt-bym = "0.1"
```

The library name is `ldlt_bym`.

## Quick start

```rust
use ldlt_bym::{Action, Dir, Game, Status};

let mut game = Game::new();
game.step(Action::Move(Dir::Right));
game.step(Action::Jump(Dir::Right));
game.step(Action::Wait);

assert_eq!(game.status(), Status::Playing);
assert!(game.crumbs_remaining() > 0);
```

Custom levels use the same fixed 15×19 grid:

```rust
use ldlt_bym::{Game, COLS, ROWS};

let map: [&str; ROWS] = [/* 15 rows × 19 columns of ASCII art */];
let game = Game::from_ascii(ROWS, COLS, &map, 0xC0FFEE);
```

## Mechanics

- Crumbs (`+10`), bite-back cheese (`+50`, scared cats can be bitten for
  `+200`), shield, speed boost, and jumpy boots.
- Cats chase; dogs calm under a shield; squirrels scavenge; snakes patrol;
  hawks swoop on alignment; owls stay friendly only while the mouse waits.
- Three lives. A hit resets positions but keeps map, score, and remaining
  crumbs.
- Fixed-size grid and fixed creature capacity; the engine does not allocate for
  game state.

`Game::step(Action)` is the whole clock: one call advances one tick and returns
the events emitted by that tick.

## Determinism

Same level + same action sequence produces the same state and events. There is
no I/O, no wall clock, and no ambient randomness. A small seeded LCG exists for
optional scheduling, but the built-in level and creature logic do not depend on
random draws.

The crate is `#![no_std]`, uses `alloc` only for its own test harness, and is
`#![forbid(unsafe_code)]`.

## Testing

```sh
cargo test
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo build --target wasm32-unknown-unknown
```

21 unit tests cover movement, blocking, win/loss, power-ups, and each creature
and friendly-condition rule.

## Lineage

Extracted from the `bym-core` crate in
[`jpeckenpaugh/bym-livive-net`](https://github.com/jpeckenpaugh/bym-livive-net).

## License

MIT — see [LICENSE](LICENSE).
