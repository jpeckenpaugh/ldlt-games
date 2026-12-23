# SplitMix64 contract

This note records the exact behaviour other crates may rely on.

## Raw output

Starting from state `s`, one call to `next_u64` performs, in wrapping `u64`
arithmetic:

```text
s = s + 0x9E3779B97F4A7C15
z = s
z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
z = (z ^ (z >> 27)) * 0x94D049BB133111EB
out = z ^ (z >> 31)
```

The generator stores the post-increment state `s`. `state()` returns it;
`from_state(s)` and `set_state(s)` install it directly. `skip(n)` installs
`s + n * 0x9E3779B97F4A7C15` without producing output.

## Bounded output

`next_bounded(bound)`:

1. Asserts `bound > 0`.
2. Returns `0` immediately when `bound == 1`; no draw is consumed and state is
   unchanged.
3. Otherwise computes `threshold = 2^64 mod bound` as
   `bound.wrapping_neg() % bound`.
4. Draws `r = next_u64()` until `r >= threshold`, then returns `r % bound`.

Each rejected draw advances state. The accepted values form a contiguous
range of size `2^64 - threshold`, an exact multiple of `bound`, so the result
is uniform over `0..bound`.

## Golden values

Seed `0`, raw outputs:

```text
E220A8397B1DCDAF
6E789E6AA1B965F4
06C45D188009454F
F88BB8A8724C81EC
1B39896A51A8749B
```

Seed `0`, ten calls to `next_bounded(6)`:

```text
1 0 1 4 1 0 5 2 5 2
```

Seed `42`, eight calls to `next_bounded(52)`:

```text
9 27 10 16 46 46 49 12
```
