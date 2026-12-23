import LdltCribbage.Basic

/-!
# Five-card Cribbage scoring

Mirrors `crates/ldlt-cribbage/src/scoring.rs`. The held cards are
`cards[0..4]` and the shared starter is `cards[4]`.
-/

namespace LdltCribbage

def subsetSum : List Nat → Nat → Nat
  | [], _ => 0
  | v :: vs, mask =>
      (if mask % 2 = 1 then v else 0) + subsetSum vs (mask / 2)

def fifteenPoints (vals : List Nat) : Nat :=
  (List.range 32).foldl
    (fun acc mask =>
      if mask = 0 then acc
      else if subsetSum vals mask = 15 then acc + 2
      else acc) 0

def countRunRank (r : Nat) : List Card → Nat
  | [] => 0
  | c :: cs =>
      (if runRankIndex c = r then 1 else 0) + countRunRank r cs

def rankCounts (cards : List Card) : List Nat :=
  (List.range 13).map (fun r => countRunRank r cards)

def pairPoints (counts : List Nat) : Nat :=
  counts.foldl (fun acc n => if n ≥ 2 then acc + n * (n - 1) else acc) 0

def updateBest (len mult bestLen bestMult : Nat) : Nat × Nat :=
  if len ≥ 3 && (len > bestLen || (len = bestLen && mult > bestMult)) then
    (len, mult)
  else
    (bestLen, bestMult)

def scanRunsAux : List Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | [], curLen, curMult, bestLen, bestMult =>
      updateBest curLen curMult bestLen bestMult
  | 0 :: rest, curLen, curMult, bestLen, bestMult =>
      let (bl, bm) := updateBest curLen curMult bestLen bestMult
      scanRunsAux rest 0 1 bl bm
  | n :: rest, curLen, curMult, bestLen, bestMult =>
      scanRunsAux rest (curLen + 1) (curMult * n) bestLen bestMult

def runPoints (counts : List Nat) : Nat :=
  let (bl, bm) := scanRunsAux counts 0 1 0 0
  if bl = 0 then 0 else min (bl * bm) 255

def heldFlush (c0 c1 c2 c3 : Card) : Bool :=
  (cardSuit c1 == cardSuit c0) && (cardSuit c2 == cardSuit c0) &&
  (cardSuit c3 == cardSuit c0)

def flushPoints (c0 c1 c2 c3 starter : Card) (crib : Bool) : Nat :=
  let held := heldFlush c0 c1 c2 c3
  let starterMatches := (cardSuit starter == cardSuit c0)
  if crib then
    if held && starterMatches then 5 else 0
  else if held then
    if starterMatches then 5 else 4
  else 0

def nobsPoints (c0 c1 c2 c3 starter : Card) (crib : Bool) : Nat :=
  if !crib &&
      ([c0, c1, c2, c3].any
        (fun c => isJack c && (cardSuit c == cardSuit starter))) then
    1
  else 0

/-- Score an arbitrary five-card list as a hand or crib. The first five cards
are used; valid callers always pass exactly five cards. -/
def scoreFive (cards : List Card) (crib : Bool) : HandScore :=
  match cards with
  | [c0, c1, c2, c3, starter] =>
      let five := [c0, c1, c2, c3, starter]
      let vals := five.map cardValue
      let fifteens := fifteenPoints vals
      let counts := rankCounts five
      let pairs := pairPoints counts
      let runs := runPoints counts
      let flush := flushPoints c0 c1 c2 c3 starter crib
      let nobs := nobsPoints c0 c1 c2 c3 starter crib
      HandScore.fromComponents fifteens pairs runs flush nobs
  | _ => HandScore.zero

def scoreHand (cards : List Card) : HandScore := scoreFive cards false

def scoreCrib (cards : List Card) : HandScore := scoreFive cards true

def scoreHeld (held : List Card) (starter : Card) (crib : Bool) : HandScore :=
  scoreFive (fiveCards held starter) crib

/-- Sum-of-components theorem for every five-card score. -/
theorem scoreFive_total_eq (c0 c1 c2 c3 starter : Card) (crib : Bool) :
    (scoreFive [c0, c1, c2, c3, starter] crib).total =
      min ((scoreFive [c0, c1, c2, c3, starter] crib).fifteens +
           (scoreFive [c0, c1, c2, c3, starter] crib).pairs +
           (scoreFive [c0, c1, c2, c3, starter] crib).runs +
           (scoreFive [c0, c1, c2, c3, starter] crib).flush +
           (scoreFive [c0, c1, c2, c3, starter] crib).nobs) 255 := by
  rfl

/-- The classic 29 hand: 5C 5D 5H JS with 5S starter. -/
def hand29 : List Card :=
  [cardOf 0 3, cardOf 1 3, cardOf 2 3, cardOf 3 9, cardOf 3 3]

/-- The same five cards as a crib score 28 (no nobs). -/
theorem golden_29_hand :
    scoreHand hand29 =
      { fifteens := 16, pairs := 12, runs := 0, flush := 0, nobs := 1, total := 29 } := by
  decide

theorem golden_29_crib :
    scoreCrib hand29 =
      { fifteens := 16, pairs := 12, runs := 0, flush := 0, nobs := 0, total := 28 } := by
  decide

theorem golden_28_hand :
    scoreHand [cardOf 0 3, cardOf 1 3, cardOf 2 3, cardOf 3 3, cardOf 2 9] =
      { fifteens := 16, pairs := 12, runs := 0, flush := 0, nobs := 0, total := 28 } := by
  decide

theorem golden_24_hand :
    scoreHand [cardOf 0 2, cardOf 1 2, cardOf 2 3, cardOf 3 3, cardOf 0 4] =
      { fifteens := 8, pairs := 4, runs := 12, flush := 0, nobs := 0, total := 24 } := by
  decide

theorem golden_20_double_double_hand :
    scoreHand [cardOf 0 1, cardOf 1 1, cardOf 2 2, cardOf 3 2, cardOf 0 3] =
      { fifteens := 4, pairs := 4, runs := 12, flush := 0, nobs := 0, total := 20 } := by
  decide

theorem golden_pegging_go_show_scores :
    scoreHand [cardOf 0 6, cardOf 1 7, cardOf 2 7, cardOf 3 8, cardOf 0 0] =
      { fifteens := 0, pairs := 2, runs := 6, flush := 0, nobs := 0, total := 8 } ∧
    scoreHand [cardOf 0 8, cardOf 1 4, cardOf 2 5, cardOf 3 6, cardOf 0 0] =
      { fifteens := 4, pairs := 0, runs := 3, flush := 0, nobs := 0, total := 7 } ∧
    scoreCrib [cardOf 0 1, cardOf 0 2, cardOf 0 3, cardOf 0 4, cardOf 0 5] =
      { fifteens := 4, pairs := 0, runs := 5, flush := 5, nobs := 0, total := 14 } := by
  decide

end LdltCribbage
