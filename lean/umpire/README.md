# Lean 4 model and proofs for `ldlt-umpire`

This directory formalizes the deterministic `no_std` RPS-0 authority in
`crates/ldlt-umpire` (authority state, intents, scoring, phase/round
transitions, rejections, seeded AI, canonical events, commitment hash,
observer journal, and contract), and includes a Rust/Lean conformance bridge.


See also: [verification index](../README.md) · [trust boundaries](../TRUST.md) · [lessons and roadmap](../LESSONS.md).
## Scope and model

| File | Contents |
| --- | --- |
| `Umpire/Types.lean` | `Phase`, `Move`, `Outcome`, `Level`, `RejectReason`, `Intent`, `Event`, `EventLog`; exact `Move.beats` |
| `Umpire/Ai.lean` | Wrapping `splitmix64` and coordinate-addressed `aiMove`; in-range and determinism theorems |
| `Umpire/Wire.lean` | FNV-1a 64 fold, lowercase hex, canonical event/journal JSON rendering, `foldEvent` |
| `Umpire/State.lean` | Stored `State` fields, transactional `apply`, `commitAll`, reachability invariant `Inv`, `Reachable` |
| `Umpire/Journal.lean` | Bounded 32-entry journal, ring overwrite/`dropped`/`nextSeq`, `clear`, `fromEvents`, capacity and ordering lemmas |
| `Umpire/Authority.lean` | `Authority = State + EventJournal`; journalling `apply`, `record`, `fromParts`, `reset`; under-capacity append theorem |
| `Umpire/Proofs.lean` | Kernel-checked invariant preservation, exact rejection/transition lemmas, event counts, journal/authority proofs |
| `Umpire/Contract.lean` | ABI v2 manifest/help/manual bytes and manifest FNV fingerprint |
| `Umpire/Parse.lean` | Hand-rolled JSONL `parseIntent`/`parseEvent` mirroring `wire.rs` policy |
| `Main.lean` | Lean conformance oracle emitting the canonical report |
| `rust_conformance/` | Standalone Rust oracle (own `[workspace]`) driving `ldlt-umpire` directly |
| `check_conformance.sh` | Builds both sides and diffs their reports byte for byte |

## Proved guarantees

All proofs are ordinary kernel-checked Lean proofs (no `native_decide`, no
added axioms).

- **Reachability invariant** (`State.Inv`, `State.reachable_inv`):
  - `Idle`: `round = 0`, `rounds = 5`, all scores and the move latch are 0,
    commitment is the FNV offset basis (seed may be any configured value).
  - `Playing`: `1 ≤ rounds ≤ 9`, `1 ≤ round ≤ rounds`,
    `wins + losses + draws = round - 1`, `moves_this_round = 0`.
  - `MatchOver`: `1 ≤ rounds ≤ 9`, `round = rounds`,
    `wins + losses + draws = rounds`, `moves_this_round = 1`.
  - `State.new_inv` and `State.apply_preserves_inv` establish that every
    reachable state satisfies it.
- **Exact rejection behavior** (state unchanged, exact single rejection
  event): `apply_newMatch_bad` (`bad_rounds`), `apply_playMove_idle`
  (`no_match`), `apply_playMove_matchOver` (`match_over`), and
  `apply_playMove_outOfTurn` (`out_of_turn`, for any latched Playing state).
  `apply_not_invalidMove` proves `invalid_move` is never produced by
  `State.apply`; it belongs to the wire/parser boundary.
- **Valid transitions**:
  - `apply_newMatch_ok` / `apply_newMatch_resets_match` / `terminal_rejects_move`
    cover starting from any phase, configured rounds, score reset, and
    terminal behavior.
  - `apply_playMove_continue` and `apply_playMove_terminal` give the exact
    next state, round event triple, and terminal `match_over` event.
  - `apply_reset`, `apply_reset_fields`, `apply_reset_idempotent`, and
    `newMatch_reset_rounds` cover reset to default five rounds, seed
    preservation, hash reset, and configured-round behavior.
- **Event count and order**: accepted nonterminal moves emit exactly three
  events in `move_accepted`, `ai_moved`, `round_resolved` order; terminal
  moves append `match_over` (four events); rejections emit one; reset emits
  none. Every batch is at most 4 and within the declared `MAX_EVENTS = 16`
  (`apply_events_length_le_four`, `apply_events_length_le_maxEvents`).
- **Journal and authority**:
  - `EventJournal.push_inv`, `push_full`, `push_last`, `fromEvents_len_le`,
    and `fromEvents_entries` cover capacity ≤ 32, oldest-overwrite/`dropped`,
    newest-entry sequence assignment, and validated reconstruction.
  - `pushEvents_under_cap` / `Authority.apply_journal_exact` show in-order
    journalling with consecutive sequence numbers when capacity is not
    exceeded; `Authority.apply_rejected_records_last` proves each rejection
    becomes the newest journal entry with `warn` level.
  - `Authority.apply_wellFormed`, `authorityReachable_state_inv`,
    `authorityReachable_journal_inv`, `Authority.record_state`,
    `Authority.record_hash`, `Authority.hash_depends_only_on_state`,
    `Authority.reset_state`, and `Authority.reset_journal` prove the journal
    is observer-only and reset clears both parts.
- **AI**: `aiMove_in_range` and `aiMove_deterministic`; the exact wrapping
  SplitMix64 derivation is checked against Rust in conformance.

## Conformance coverage

`./check_conformance.sh` diffs a 3,910-line report (about 400 KB) produced
independently by the Lean model and the Rust crate. It covers:

- Contract ABI version, fingerprint, and exact manifest/help/manual bytes.
- AI vectors for seeds `0, 1, 42, 0xdeadbeefcafebabe, u64::MAX` and rounds
  `0..=10`, plus FNV-1a vectors and canonical event/journal wrappers.
- Wire parser behavior over 35 intent lines and 45 event lines: canonical
  lines, whitespace/key-order tolerance, omitted-rounds default, lowercase
  moves, duplicates, unknown keys/intents, malformed values, escapes,
  trailing data, overflow, and boundary ranges.
- 11 scripted intent transcripts exercising full matches, best-of-1,
  configured rounds 1..=9, maximum seed, illegal moves, invalid/out-of-turn
  paths, terminal actions, reset/restart, replay determinism, different
  seeds, and journal ring overflow (`len=32`, `dropped`).
- Direct checks for a latched out-of-turn state, snapshot/restore suffix
  equivalence, `Authority.record`/`fromParts`/`reset`, and
  `EventJournal::from_events` valid/invalid cases.
- A bounded exhaustive state walk from `State.new` over intents with seeds
  `{0, 1, 42}` and new-match rounds `{0, 1, 2, 3, 10}` plus all three moves
  and reset: 174 reachable states, 3,306 transitions, FNV digest
  `0x1faec98d03ef1233` over sorted canonical transition lines. The Rust oracle
  uses the same walk and digest.

## Trust boundaries and non-goals

- Conformance is differential testing, not a machine-checked refinement
  theorem tying Lean definitions to Rust source.
- Bounded `u8` state counters are modeled as `Nat` under `State.Inv`; seed,
  commitment, FNV, and AI arithmetic use exact wrapping `UInt64`.
- `EventJournal.nextSeq`, `seq`, and `dropped` are modeled as unbounded `Nat`
  (capacity 32 is exact). Rust `u32` wrap-around after 2^32 pushes is not
  modeled; conformance covers non-wrapping behavior and a wrapper line with
  `seq = 4294967295`.
- The JSONL parser is modeled on characters; conformance inputs are ASCII.
  Byte-level behavior on non-ASCII/UTF-8 edge cases is outside the checked
  corpus.
- Snapshot JSON serialization in ABI adapters is out of scope; the Lean model
  covers value snapshot/restore, journal reconstruction, and reset. CLI/wasm
  hosts and adapter presentation are also out of scope.
- Contract document bytes are compared in conformance, not proved equal to a
  generated Rust artifact.

## Commands

From this directory:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./check_conformance.sh
```

Set `UMPIRE_CONFORMANCE_VERBOSE=1` on either oracle to prepend the sorted
bounded-walk transition lines for debugging (not used by the diff script).

Requirements: Lean 4 via `elan` pinned to `leanprover/lean4:v4.37.1`, and
Rust stable for `rust_conformance`. The Rust package has its own `[workspace]`
so it stays outside the repository Cargo workspace; `.lake/` and
`rust_conformance/target/` are ignored.

## Source crate

- crates/ldlt-umpire (`src/state.rs`, `src/authority.rs`, `src/ai.rs`, `src/journal.rs`, `src/contract.rs`, `src/wire.rs`); docs: `crates/ldlt-umpire/README.md`, `crates/ldlt-umpire/docs/DESIGN.md`, `crates/ldlt-umpire/docs/ABI.md`
