# Changelog

## 0.1.0 — 2026-12-23

- Initial release of the deterministic `no_std` heads-up fixed-limit Texas
  Hold'em engine.
- Added allocation-free 5-to-7 card hand evaluator (`evaluate_five`,
  `evaluate_seven`, `evaluate`, `best_five`) with categories high card through
  straight flush, wheel handling, kickers, and deterministic best-five
  selection over all 21 seven-card subsets.
- Added `Config` with validated stacks, blinds, small/big fixed-limit bets,
  and per-street bet-unit cap.
- Added seeded shuffle/deal with standard burns, explicit deck/permutation
  constructors, and button rotation with explicit or derived hand seeds.
- Added betting state machine with preflop/postflop heads-up order, blinds,
  fold/check/call/bet/raise, full-raise enforcement, short all-in calls with
  uncalled-excess refunds, all-in board run-outs, split pots, and match-over
  detection.
- Added per-seat `MaskedView` redaction and canonical FNV-1a `state_hash` with
  golden vectors.
