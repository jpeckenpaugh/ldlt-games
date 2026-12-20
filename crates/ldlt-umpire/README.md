# ldlt-umpire

A deterministic, `no_std` **UMPIRE RPS-0** authority: rules, AI, replay, and
canonical events for five-round Rock/Paper/Scissors.

The rules own the game; clients only play. There is no I/O, no wall clock, and
no ambient randomness.

## Install

```toml
[dependencies]
ldlt-umpire = "0.1"
```

The library name is `ldlt_umpire`.

## Quick start

```rust
use ldlt_umpire::{Authority, Intent, Move, Phase};

let mut authority = Authority::new();
authority.apply(Intent::NewMatch { seed: 42, rounds: 5 });

for _ in 0..5 {
    authority.apply(Intent::PlayMove { mv: Move::Rock });
}

assert_eq!(authority.state().phase, Phase::MatchOver);
assert_eq!(authority.state().rounds, 5);
```

The authority journals every emitted event, including rejections, without
folding the journal into the match hash. Use `Authority::journal()` when you
need introspection; use `State::hash()` for the commitment.

## Surface

- Fixed-capacity state and event log, no allocation.
- Seeded, coordinate-addressed AI: `splitmix64(seed ^ round ^ purpose) % 3`.
- Canonical JSONL event encoding and a small intent parser.
- Snapshot/restore, replay, and FNV-1a commitment hash.
- Frozen ABI v2 contract with generated manifest, help, and manual text.

See [`docs/ABI.md`](docs/ABI.md) for the frozen interface, and
[`docs/JOURNAL.md`](docs/JOURNAL.md) for journal and snapshot details.

## Design

```text
Intent -> State::apply -> EventLog
                    ├─ game state
                    ├─ canonical events
                    └─ commitment hash
Authority = State + EventJournal
```

The core is `#![cfg_attr(not(test), no_std)]` and
`#![forbid(unsafe_code)]`.

## Formal verification

The repository includes a self-contained Lean 4 model and proof suite for the
RPS-0 authority under `lean/umpire/`, with kernel-checked proofs and no added
axioms:

- authority `State.Inv` and preservation for Idle, Playing, and MatchOver
- exact rejection/transition semantics, event ordering/counts, reset behavior
- seeded SplitMix64 AI in-range/determinism proofs
- bounded journal ring capacity/overwrite/reconstruction and authority
  journalling/observer-only properties
- frozen ABI v2 contract/manifest/help/manual/fingerprint and wire parser parity

Rust/Lean conformance covers a bounded exhaustive walk (174 states, 3,306
transitions), 80 wire parse cases, 11 authority transcripts, journal overflow,
snapshots/restores, AI/FNV/contract vectors, and canonical rendering.

From the repository root:

```sh
make lean-check-umpire
```

See `lean/umpire/README.md` for layout, scope, and trust boundaries. The Lean
project is repository verification tooling and is not part of the published
crate package.

## Testing

```sh
cargo test
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo build --target wasm32-unknown-unknown
```

44 core tests cover rules, AI, journal, wire format, snapshots, and hashes.

## Lineage

Extracted from the `umpire-core` crate in
[`jpeckenpaugh/umpire-livive-net`](https://github.com/jpeckenpaugh/umpire-livive-net).
The ABI, wire format, and contract fingerprint are preserved.

## License

MIT — see [LICENSE](LICENSE).
