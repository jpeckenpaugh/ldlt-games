# Lean verification trust boundaries

This registry summarizes what is machine-checked, what is checked by
differential conformance, and what remains assumed or out of scope for each
engine project. It complements the per-engine READMEs under `lean/<engine>/`.

## Shared boundaries

- **L1/L2/L3** are defined in [`README.md`](README.md). All eight engines claim
  L1 + L2; none currently claims L3 (a machine-checked refinement bridge from
  Lean to Rust source).
- Differential conformance compares independently generated Lean and Rust
  reports byte-for-byte. It is strong regression evidence, not a refinement
  proof.
- All projects use Lean core without Mathlib. No engine currently adds custom
  axioms.
- Generated `.lake/`, Rust `target/`, and standalone `Cargo.lock` files are
  ignored build artifacts.
- Core state-machine/rule proofs are kernel-checked except where explicitly
  noted below.

## Per-engine matrix

| Engine | Core proof status | Trusted finite checks / assumptions / abstractions | Conformance limits |
| --- | --- | --- | --- |
| `ldlt-ttt` (`ttt/`) | Kernel-checked Round/Game invariants, transitions, rejections, hash structural laws, game-theory statement | `native_decide` for finite minimax draw computation, contract-fingerprint golden value, and state-hash sensitivity witnesses; small FNV vectors use kernel `decide` | Exhaustive single-round states (both openers, 10,956 states), hashes/contract fingerprint, scripted match/API traces; no exhaustive match enumeration |
| `ldlt-mines` (`mines/`) | Kernel-checked board/transition/cascade/relocation/strike/observation invariants; no `native_decide` | Seeded rejection-sampling termination conditional on reaching target count; Rust constructor dimension assumptions/malformed ASCII shapes outside total parser model; `moveCount` unbounded `Nat` | 456 seeded boards, all 0/1/2-bomb masks, 274,692 one-step transitions, 13 traces; deeper flagged-state graph not enumerated |
| `ldlt-umpire` (`umpire/`) | Kernel-checked authority/state/scoring/rejection/event/journal/AI-determinism/contract/parser proofs; no `native_decide` | `u8`/`u16`/`u32` counters modeled as bounded `Nat`; journal sequence counter unbounded `Nat` rather than `u32` wrap; parser corpus ASCII-focused | Bounded exhaustive walk 174 states / 3,306 transitions, 80 parse cases, 11 transcripts, journal overflow/snapshots/vectors; ABI adapters/hosts out of scope |
| `ldlt-theseus` (`theseus/`) | Kernel-checked maze/memory/mode/timeout/policy/random/observable proofs; no `native_decide` | Small boundary-bit/table facts checked with kernel `decide`; formal model covers the public deterministic engine and configured mazes | Exhaustive one-step families across selected mazes/modes/turns/timeouts, 150 random-policy vectors, SplitMix vectors, 22 traces; not a full state-space enumeration |
| `ldlt-bym` (`bym/`) | Kernel-checked `Inv`/`WalkInv` construction/preservation, contact/friendly/timer/terminal proofs; no `native_decide` | `WalkInv` assumed for reachable spawn bases rather than proved for arbitrary parsed maps; Rust dimension panics/malformed ASCII shapes excluded; packed creature/event lists observably equivalent to Rust storage; private game RNG omitted from state serialization | Seeded RNG vectors, 23 full-state traces, resets/seed checks, bounded depth-3 exhaustive walk (4,389 transitions); creature AI safety not optimality |
| `ldlt-color-cube` (`color-cube/`) | Kernel-checked cubie/facelet validity, colour conservation, inverse/order-four laws, coordinate/notation/scramble proofs; no `native_decide` | Bounded rejection fuels (`NEXT_ACCEPT_FUEL`, retry caps); `fromSeedOpt`/`fromScrambleOpt` proofs conditional on returning `some` and fallback panic paths unproved; raw slice setter validity not generally proved; mirrored corner facelets match Rust re-encode behavior; ASCII notation scope | 18 moves on 8 states, exhaustive sequences lengths 1–3, coordinate/notation/scramble/observation corpora (7,014-line report); opposite-face commutation/sexy-move order and non-ASCII edge cases checked only in conformance/out of scope; no full group-theoretic completeness |
| `ldlt-checkers` (`checkers/`) | Kernel-checked geometry, legal-move soundness/completeness, mandatory captures, multi-jump/crowning/counter/status/hash proofs; no `native_decide` | Legal-move completeness conditional on `playerCount ≤ 12` (reachable invariant); malformed `CheckersMove` values not fed to transition functions; bounded typed domains exclude corrupted raw fields | 10,240 ordered transitions, fixtures, 8 traces, raw lookup probes, perft initial depths 1–5 (`7, 49, 302, 1469, 7361`); search/quiescence/minimax/AI selection omitted |
| `ldlt-chess` (`chess/`) | Kernel-checked `StateInv`, unique kings, legal-move king safety, castling/en-passant/promotion/status/transition proofs; no `native_decide` | Search/evaluation/AI selection omitted; typed state excludes malformed raw `u8`/out-of-range fields; caller-supplied `apply_move` flags are conformance-tested but canonical-move invariants are stated for legal moves; 128-slot buffer bound proved but corpus does not exceed it; castling-rights clearing is conformance-tested rather than a separate theorem; threefold/insufficient-material rules not in crate/out of scope | FEN/default listings, 28 perft lines across 10 fixtures (initial depth 4 = 197,281; Kiwipete depth 3 = 97,862), 7 games, 11 apply cases, 3 exhaustive tree digests |

## Reviewing new changes

When a change adds or alters a model boundary, update both the engine README and
this matrix. New `native_decide`, bounded fuels, unproved assumptions, or
omitted rules must be visible here before merging.
