# Dice contract

## Sampling

Every face is sampled with the shared generator:

```rust
let face = (rng.next_bounded(sides as u64) + 1) as u8;
```

`next_bounded` uses unbiased threshold rejection, so each face in `1..=sides`
has probability `1 / sides`. Draws are consumed sequentially from the supplied
`SplitMix64`; a `Dice` pool of `count` dice consumes exactly `count` bounded
draws per `roll`, in die order.

## Limits

- `MIN_SIDES = 2`; a `Die` holds `sides: u8`, so the maximum is 255.
- `MAX_DICE = 16`; `Dice::new(count, sides)` returns `None` for `count == 0`,
  `count > 16`, or `sides < 2`. There is no truncation path.
- `Rolls` stores `[u8; MAX_DICE]` plus a `len: u8`. `sum`/`total` use `u32`;
  the largest possible total is `16 * 255 = 4080`.
- `MAX_SCRIPTED_ROLLS = 256`; `ScriptedRolls::from_slice` returns `None` for
  longer input rather than truncating.

## Error behavior

Constructors use `Option`:

- `Die::new(sides)`: `None` iff `sides < 2`.
- `Dice::new(count, sides)`: `None` iff `count == 0`, `count > 16`, or
  `sides < 2`.
- `ScriptedRolls::from_slice(values)`: `None` iff
  `values.len() > 256`.

`ScriptedRolls::roll(sides)` returns `None` when:

- the script has no unread entry;
- `sides < 2`;
- the next scripted value is `0` or greater than `sides`.

In all three error cases the cursor does not advance. `next()` consumes and
returns the next scripted value without range validation, returning `None`
when exhausted.

## Golden vectors

`Dice::new(5, 6)`, seed `0`:

```text
rolls: 2 1 2 5 2
rng state: 1715609F7C746C69
```

`Dice::new(3, 20)`, seed `42`:

```text
rolls: 14 12 19
rng state: DAA66D2C7DDF7469
```

`Die::d6()`, seed `0`, five consecutive rolls: `2 1 2 5 2`.

`Die::d20()`, seed `42`, three consecutive rolls: `14 12 19`.
