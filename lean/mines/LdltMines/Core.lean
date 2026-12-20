import Init.Omega

/-!
# Formal model of the `ldlt-mines` state machine

This module mirrors the public behavior of `crates/ldlt-mines/src/lib.rs`:
construction from a seed or an explicit mine mask, reveal/flag transitions,
safe-first-click relocation, flood-fill cascades, strikes, terminal/win
conditions, observations, and action masks.

Masks are represented as `Nat` values interpreted in their low 64 bits; the
reachability invariant in `LdltMines.Invariant` bounds them by `2^64`.
`moveCount` is modeled as an unbounded `Nat` (the Rust field is `u16`); valid
play never overflows it in the tests, and the counter has no rule effect.
-/

namespace LdltMines

/-- Number of cells on the 8x8 board. -/
def BOARD_SIZE : Nat := 64

/-- The low 64 bits, i.e. `u64::MAX`. -/
def FULL64 : Nat := 2 ^ 64 - 1

/-- Bit mask with bit `cell` set. -/
def bit (cell : Nat) : Nat := 2 ^ cell

@[simp] theorem testBit_bit (cell j : Nat) :
    (bit cell).testBit j = decide (cell = j) := by
  unfold bit
  rw [Nat.testBit_two_pow]

@[simp] theorem testBit_bit_self (cell : Nat) : (bit cell).testBit cell = true := by
  unfold bit
  rw [Nat.testBit_two_pow]
  simp

@[simp] theorem testBit_bit_of_ne {cell j : Nat} (h : cell ≠ j) :
    (bit cell).testBit j = false := by
  unfold bit
  rw [Nat.testBit_two_pow]
  simp [h]

theorem bit_lt_two_pow_64 {cell : Nat} (h : cell < 64) : bit cell < 2 ^ 64 := by
  unfold bit
  exact Nat.pow_lt_pow_right (by decide) h

theorem full64_lt : FULL64 < 2 ^ 64 := by
  unfold FULL64
  exact Nat.sub_lt (Nat.two_pow_pos 64) (by decide)

theorem testBit_full64 (i : Nat) : FULL64.testBit i = decide (i < 64) := by
  unfold FULL64
  rw [Nat.testBit_two_pow_sub_one]

@[simp] theorem testBit_full64_of_lt {i : Nat} (h : i < 64) :
    FULL64.testBit i = true := by
  simp [testBit_full64, h]

@[simp] theorem testBit_full64_of_ge {i : Nat} (h : ¬ i < 64) :
    FULL64.testBit i = false := by
  simp [testBit_full64, h]

/-! ## Board geometry -/

/-- King-move adjacency on the 8x8 board (no wrap-around). -/
def isNeighbor (a b : Nat) : Bool :=
  a < 64 && b < 64 && decide (a ≠ b) &&
  (a / 8 ≤ b / 8 + 1) && (b / 8 ≤ a / 8 + 1) &&
  (a % 8 ≤ b % 8 + 1) && (b % 8 ≤ a % 8 + 1)

/-- Neighbors in ascending cell order. The Rust implementation enumerates the
same set in row/column offset order; counts and the cascade closure depend only
on the neighbor relation. -/
def neighbors (cell : Nat) : List Nat :=
  (List.range 64).filter (fun n => isNeighbor cell n)

theorem mem_neighbors_iff {cell n : Nat} :
    n ∈ neighbors cell ↔ n < 64 ∧ isNeighbor cell n = true := by
  simp [neighbors, List.mem_filter, List.mem_range]

theorem isNeighbor_irrefl (a : Nat) : isNeighbor a a = false := by
  simp [isNeighbor]

theorem isNeighbor_symm (a b : Nat) : isNeighbor a b = isNeighbor b a := by
  unfold isNeighbor
  by_cases hab : a = b
  · subst b
    simp
  · have hba : b ≠ a := fun h => hab h.symm
    by_cases ha : a < 64 <;> by_cases hb : b < 64 <;>
      simp [hab, hba, ha, hb, Bool.and_left_comm, Bool.and_assoc, Bool.and_comm]

/-- Number of neighboring mines of `cell` under `mask`. -/
def mineAdjCount (mask : Nat) (cell : Nat) : Nat :=
  (neighbors cell).countP (fun n => mask.testBit n)

theorem adjacentMine_pos_of_mem {mask cell n : Nat}
    (hn : n ∈ neighbors cell) (hmine : mask.testBit n = true) :
    0 < mineAdjCount mask cell := by
  unfold mineAdjCount
  rw [List.countP_pos_iff]
  exact ⟨n, hn, hmine⟩

/-! ## Bit counting -/

/-- Count cells `i < n` satisfying `f i`. -/
def countBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => countBits n f + (if f n then 1 else 0)

/-- Number of set bits among cells `0..63`. -/
def popcount64 (m : Nat) : Nat :=
  countBits 64 (fun i => m.testBit i)

theorem countBits_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i < n, f i = g i) : countBits n f = countBits n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : countBits n f = countBits n g :=
      ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hlast : f n = g n := h n (Nat.lt_succ_self n)
    simp [countBits, hprev, hlast]

theorem countBits_le (n : Nat) (f : Nat → Bool) : countBits n f ≤ n := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    simp only [countBits]
    cases f n <;> simp <;> omega

theorem popcount64_le_64 (m : Nat) : popcount64 m ≤ 64 :=
  countBits_le 64 _

theorem countBits_subset_le {n : Nat} {f g : Nat → Bool}
    (hsub : ∀ i < n, f i = true → g i = true) :
    countBits n f ≤ countBits n g := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have ih' := ih (fun i hi => hsub i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hfn : f n = true → g n = true := hsub n (Nat.lt_succ_self n)
    simp only [countBits]
    cases hf : f n <;> cases hg : g n <;> simp [hf, hg] at hfn ⊢ <;> omega

theorem countBits_not_add (n : Nat) (f : Nat → Bool) :
    countBits n (fun i => !(f i)) + countBits n f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countBits]
    by_cases h : f n = true
    · simp [h]; omega
    · have hf : f n = false := by
        cases hb : f n
        · rfl
        · exact (h hb).elim
      simp [hf]; omega

theorem countBits_not (n : Nat) (f : Nat → Bool) :
    countBits n (fun i => !(f i)) = n - countBits n f := by
  have h := countBits_not_add n f
  omega

theorem popcount64_not (m : Nat) : popcount64 (FULL64 ^^^ m) = 64 - popcount64 m := by
  unfold popcount64
  rw [countBits_congr (n := 64) (f := fun i => (FULL64 ^^^ m).testBit i)
        (g := fun i => !(m.testBit i))]
  · exact countBits_not 64 (fun i => m.testBit i)
  · intro i hi
    rw [Nat.testBit_xor, testBit_full64_of_lt hi]
    simp

theorem countBits_zero_of_false {n : Nat} {f : Nat → Bool}
    (h : ∀ i < n, f i = false) : countBits n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : countBits n f = 0 :=
      ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hlast : f n = false := h n (Nat.lt_succ_self n)
    simp [countBits, hprev, hlast]

theorem countBits_all_true {n : Nat} {f : Nat → Bool}
    (h : countBits n f = n) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [countBits] at h
    have hle : countBits n f ≤ n := countBits_le n f
    have hfn : f n = true := by
      cases hf : f n
      · simp [hf] at h; omega
      · rfl
    have hprev : countBits n f = n := by
      cases hf : f n
      · simp [hf] at h; omega
      · simp [hf] at h; omega
    intro i hi
    by_cases hlt : i < n
    · exact ih hprev i hlt
    · have hiEq : i = n := by omega
      subst i
      exact hfn

theorem countBits_set_bit {n c : Nat} (hc : c < n) (f : Nat → Bool) :
    countBits n (fun i => f i || decide (i = c)) =
      countBits n f + (if f c then 0 else 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countBits]
    by_cases hcn : c < n
    · have hprev := ih hcn
      have hnot : n ≠ c := by omega
      have hcne : decide (n = c) = false := by simp [hnot]
      simp only [hcne, Bool.or_false]
      rw [hprev]
      omega
    · have hceq : c = n := by omega
      subst c
      have hprev : countBits n (fun i => f i || decide (i = n)) = countBits n f := by
        apply countBits_congr
        intro i hi
        have hne : i ≠ n := by omega
        simp [hne]
      rw [hprev]
      by_cases h : f n = true
      · simp [h]
      · have hf : f n = false := by
          cases hb : f n
          · rfl
          · exact (h hb).elim
        simp [hf]

theorem countBits_lt_of_subset_of_missing {n : Nat} {f g : Nat → Bool}
    (hsub : ∀ i < n, f i = true → g i = true)
    {j : Nat} (hj : j < n) (hfj : f j = false) (hgj : g j = true) :
    countBits n f < countBits n g := by
  let f' : Nat → Bool := fun i => f i || decide (i = j)
  have hf' : countBits n f' = countBits n f + 1 := by
    have := countBits_set_bit hj f
    simp [f', this, hfj]
  have hsub' : ∀ i < n, f' i = true → g i = true := by
    intro i hi hfi
    simp only [f', Bool.or_eq_true, decide_eq_true_eq] at hfi
    rcases hfi with h | rfl
    · exact hsub i hi h
    · exact hgj
  have hle : countBits n f' ≤ countBits n g := countBits_subset_le hsub'
  omega

theorem countBits_clear_bit_add {n c : Nat} (hc : c < n) (f : Nat → Bool) :
    countBits n (fun i => f i && !decide (i = c)) + (if f c then 1 else 0) =
      countBits n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countBits]
    by_cases hcn : c < n
    · have hprev := ih hcn
      have hnot : n ≠ c := by omega
      have hcne : decide (n = c) = false := by simp [hnot]
      simp only [hcne, Bool.not_false, Bool.and_true]
      omega
    · have hceq : c = n := by omega
      subst c
      have hprev : countBits n (fun i => f i && !decide (i = n)) = countBits n f := by
        apply countBits_congr
        intro i hi
        have hne : i ≠ n := by omega
        simp [hne]
      rw [hprev]
      simp

theorem countBits_clear_bit {n c : Nat} (hc : c < n) (f : Nat → Bool) :
    countBits n (fun i => f i && !decide (i = c)) =
      countBits n f - (if f c then 1 else 0) := by
  have h := countBits_clear_bit_add hc f
  omega

theorem popcount64_clear_set {m c : Nat} (hc : c < 64) (hset : m.testBit c = true) :
    popcount64 (m &&& (FULL64 ^^^ bit c)) = popcount64 m - 1 := by
  unfold popcount64
  rw [countBits_congr (n := 64)
        (f := fun i => (m &&& (FULL64 ^^^ bit c)).testBit i)
        (g := fun i => m.testBit i && !decide (i = c))]
  · rw [countBits_clear_bit hc]
    simp [hset]
  · intro i hi
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_full64_of_lt hi, testBit_bit]
    by_cases hic : i = c
    · subst i
      simp [hset]
    · have hci : c ≠ i := fun h => hic h.symm
      simp [hic, hci]

theorem popcount64_or_unset {m c : Nat} (hc : c < 64) (hunset : m.testBit c = false) :
    popcount64 (m ||| bit c) = popcount64 m + 1 := by
  unfold popcount64
  rw [countBits_congr (n := 64)
        (f := fun i => (m ||| bit c).testBit i)
        (g := fun i => m.testBit i || decide (i = c))]
  · rw [countBits_set_bit hc]
    simp [hunset]
  · intro i hi
    rw [Nat.testBit_or, testBit_bit]
    simp [eq_comm]

theorem popcount64_xor_set {m c : Nat} (hc : c < 64) (hset : m.testBit c = true) :
    popcount64 (m ^^^ bit c) = popcount64 m - 1 := by
  unfold popcount64
  rw [countBits_congr (n := 64)
        (f := fun i => (m ^^^ bit c).testBit i)
        (g := fun i => m.testBit i && !decide (i = c))]
  · rw [countBits_clear_bit hc]
    simp [hset]
  · intro i hi
    rw [Nat.testBit_xor, testBit_bit]
    by_cases hic : i = c
    · subst i
      simp [hset]
    · have hci : c ≠ i := fun h => hic h.symm
      simp [hic, hci]

theorem eq_zero_of_bounded_of_no_bits {m : Nat} (hb : m < 2 ^ 64)
    (h : ∀ i < 64, m.testBit i = false) : m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · rw [h i hi, Nat.zero_testBit]
  · have hlt : m < 2 ^ i :=
      Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt, Nat.zero_testBit]

/-! ## Public state and result types -/

inductive ActionType where
  | Reveal
  | Flag
  deriving DecidableEq, Repr, Inhabited

structure Action where
  actionType : ActionType
  cell : Nat
  deriving DecidableEq, Repr, Inhabited

structure Rules where
  maxStrikes : Nat
  deriving DecidableEq, Repr, Inhabited

structure StepResult where
  validMove : Bool
  newlyRevealed : Nat
  hitBomb : Bool
  terminal : Bool
  won : Bool
  deriving DecidableEq, Repr, Inhabited

structure BoardState where
  seed : Nat
  numBombs : Nat
  moveCount : Nat
  strikes : Nat
  rules : Rules
  mineMask : Nat
  adjCounts : Fin 64 → Nat
  revealedMask : Nat
  flaggedMask : Nat
  detonatedMask : Nat
  isTerminal : Bool
  isWon : Bool

/-- Access `adjCounts` at a natural-number cell, returning 0 outside 0..63. -/
def adjAt (adj : Fin 64 → Nat) (cell : Nat) : Nat :=
  if h : cell < 64 then adj ⟨cell, h⟩ else 0

/-- Recompute all adjacent-mine counts from a mine mask. -/
def recomputeAdj (mask : Nat) : Fin 64 → Nat :=
  fun i => mineAdjCount mask i.val

def emptyAdj : Fin 64 → Nat := fun _ => 0

def BoardState.mkFresh (seed numBombs : Nat) (rules : Rules) (mineMask : Nat) : BoardState :=
  { seed := seed
    numBombs := numBombs
    moveCount := 0
    strikes := 0
    rules := rules
    mineMask := mineMask
    adjCounts := recomputeAdj mineMask
    revealedMask := 0
    flaggedMask := 0
    detonatedMask := 0
    isTerminal := false
    isWon := false }

/-- Build a board from an explicit mine mask. The Lean model masks the input to
64 bits; for all `u64` inputs this is the identity. -/
def BoardState.fromMineMask (mineMask : Nat) (rules : Rules) : BoardState :=
  let m := mineMask &&& FULL64
  BoardState.mkFresh 0 (popcount64 m) rules m

/-! ## Deterministic seeded construction -/

/-- One SplitMix64 step: returns `(newState, output)`. -/
def splitMixNext (state : UInt64) : UInt64 × UInt64 :=
  let s1 := state + 0x9E3779B97F4A7C15
  let z1 := (s1 ^^^ (s1 >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  let z3 := z2 ^^^ (z2 >>> 31)
  (s1, z3)

/-- Bounded-attempt version of the rejection-sampling placement loop. -/
def seedMaskFuelGo (target : Nat) : Nat → UInt64 → UInt64 → Nat → UInt64
  | 0, _, mask, _ => mask
  | n + 1, state, mask, placed =>
      if placed < target then
        let (state', out) := splitMixNext state
        let candidate := (out % 64).toNat
        let b : UInt64 := (1 : UInt64) <<< (UInt64.ofNat candidate)
        if (mask &&& b) = 0 then
          seedMaskFuelGo target n state' (mask ||| b) (placed + 1)
        else
          seedMaskFuelGo target n state' mask placed
      else
        mask

def seedMaskFuel (seed : UInt64) (target fuel : Nat) : Nat :=
  (seedMaskFuelGo target fuel seed 0 0).toNat

/-- Unbounded execution of the seeded placement loop, matching the Rust
`while placed < target_bombs` loop. This is an executable model; termination is
not proved (it is exercised by conformance). -/
partial def seedMaskExec (seed : UInt64) (target : Nat) : Nat :=
  let rec go (state : UInt64) (mask : UInt64) (placed : Nat) : UInt64 :=
    if placed < target then
      let (state', out) := splitMixNext state
      let candidate := (out % 64).toNat
      let b : UInt64 := (1 : UInt64) <<< (UInt64.ofNat candidate)
      if (mask &&& b) = 0 then
        go state' (mask ||| b) (placed + 1)
      else
        go state' mask placed
    else
      mask
  (go seed 0 0).toNat

def clampBombs (numBombs : Nat) : Nat := numBombs.min 63

/-- Deterministically seeded construction, mirroring `BoardState::new`. -/
def BoardState.newSeeded (seed : UInt64) (numBombs : Nat) (rules : Rules) : BoardState :=
  let target := clampBombs numBombs
  BoardState.mkFresh seed.toNat target rules (seedMaskExec seed target)

/-- Fuel-parametrized seeded construction used by the invariant proof. -/
def BoardState.newSeededFuel (seed : UInt64) (numBombs fuel : Nat) (rules : Rules) :
    BoardState :=
  let target := clampBombs numBombs
  BoardState.mkFresh seed.toNat target rules (seedMaskFuel seed target fuel)

/-! ## Transitions -/

/-- Safe-first-click relocation of a detonated bomb to the lowest-index free
cell different from the clicked cell. -/
def BoardState.relocateMine (b : BoardState) (hitCell : Nat) : BoardState :=
  match (List.range 64).find? (fun c => (c != hitCell) && !(b.mineMask.testBit c)) with
  | none => b
  | some repl =>
    let cleared := b.mineMask &&& (FULL64 ^^^ bit hitCell)
    let m' := cleared ||| bit repl
    let b1 := { b with mineMask := m' }
    { b1 with adjCounts := recomputeAdj m' }

/-- Process a list of neighbor cells, revealing unrevealed/unflagged cells and
enqueuing zero-adjacency cells. Returns `(newRevealedMask, newCount, newQueue)`. -/
def processNeighbors (flagged : Nat) (adj : Fin 64 → Nat)
    (queue : List Nat) (rev count : Nat) : List Nat → Nat × Nat × List Nat
  | [] => (rev, count, queue)
  | n :: rest =>
    if rev.testBit n || flagged.testBit n then
      processNeighbors flagged adj queue rev count rest
    else
      let rev' := rev ||| bit n
      let queue' := if adjAt adj n = 0 then queue ++ [n] else queue
      processNeighbors flagged adj queue' rev' (count + 1) rest

/-- BFS flood fill from a revealed zero-adjacency cell. Returns
`(newRevealedMask, newlyRevealedCount)`. Fuel 64 suffices because each cell can
be enqueued at most once on a 64-cell board. -/
def cascadeLoop (flagged : Nat) (adj : Fin 64 → Nat) :
    Nat → List Nat → Nat → Nat → Nat × Nat
  | 0, _, rev, count => (rev, count)
  | fuel + 1, queue, rev, count =>
    match queue with
    | [] => (rev, count)
    | curr :: rest =>
      let (rev', count', queue') :=
        processNeighbors flagged adj rest rev count (neighbors curr)
      cascadeLoop flagged adj fuel queue' rev' count'

def revealWithCascade (b : BoardState) (cell : Nat) : BoardState × Nat :=
  let rev := b.revealedMask ||| bit cell
  let res :=
    if adjAt b.adjCounts cell = 0 then
      cascadeLoop b.flaggedMask b.adjCounts 64 [cell] rev 1
    else
      (rev, 1)
  ({ b with revealedMask := res.1 }, res.2)

def BoardState.toggleFlag (b : BoardState) (cell : Nat) : BoardState :=
  { b with
      flaggedMask := b.flaggedMask ^^^ bit cell
      moveCount := b.moveCount + 1 }

def BoardState.bumpMoveCount (b : BoardState) : BoardState :=
  { b with moveCount := b.moveCount + 1 }

def BoardState.firstRevealBoard (b : BoardState) (cell : Nat) : BoardState :=
  if (decide (b.revealedMask = 0) && b.mineMask.testBit cell) = true then
    b.relocateMine cell
  else
    b

def BoardState.detonateCell (b : BoardState) (cell : Nat) : BoardState :=
  { b with
      strikes := b.strikes + 1
      detonatedMask := b.detonatedMask ||| bit cell
      revealedMask := b.revealedMask ||| bit cell }

def BoardState.markLoss (b : BoardState) : BoardState :=
  { b with isTerminal := true, isWon := false }

def BoardState.markWin (b : BoardState) : BoardState :=
  { b with isTerminal := true, isWon := true }

/-- The only mutator. Mirrors `BoardState::step` in Rust, including check order.
Returns the next board and the step result. -/
def BoardState.step (b : BoardState) (a : Action) : BoardState × StepResult :=
  if b.isTerminal || a.cell >= 64 then
    (b, { validMove := false
          newlyRevealed := 0
          hitBomb := false
          terminal := b.isTerminal
          won := b.isWon })
  else
    let cell := a.cell
    match a.actionType with
    | .Flag =>
      if b.revealedMask.testBit cell then
        (b, { validMove := false
              newlyRevealed := 0
              hitBomb := false
              terminal := false
              won := false })
      else
        (b.toggleFlag cell,
          { validMove := true
            newlyRevealed := 0
            hitBomb := false
            terminal := false
            won := false })
    | .Reveal =>
      if (b.revealedMask ||| b.flaggedMask).testBit cell then
        (b, { validMove := false
              newlyRevealed := 0
              hitBomb := false
              terminal := false
              won := false })
      else
        let b2 := (b.firstRevealBoard cell).bumpMoveCount
        if b2.mineMask.testBit cell then
          let b3 := b2.detonateCell cell
          if b3.strikes >= b3.rules.maxStrikes then
            (b3.markLoss,
              { validMove := true
                newlyRevealed := 1
                hitBomb := true
                terminal := true
                won := false })
          else
            (b3,
              { validMove := true
                newlyRevealed := 1
                hitBomb := true
                terminal := false
                won := false })
        else
          let (b3, newly) := revealWithCascade b2 cell
          let totalSafe := 64 - b3.numBombs
          let safeRevealed := popcount64 (b3.revealedMask &&& (FULL64 ^^^ b3.mineMask))
          if safeRevealed >= totalSafe then
            (b3.markWin,
              { validMove := true
                newlyRevealed := newly
                hitBomb := false
                terminal := true
                won := true })
          else
            (b3,
              { validMove := true
                newlyRevealed := newly
                hitBomb := false
                terminal := b3.isTerminal
                won := b3.isWon })

/-! ## Observations and action masks -/

def observationAt (b : BoardState) (cell : Nat) : Float :=
  if b.detonatedMask.testBit cell then
    -2.0
  else if b.flaggedMask.testBit cell then
    -0.5
  else if !(b.revealedMask.testBit cell) then
    -1.0
  else
    (adjAt b.adjCounts cell).toFloat / 10.0

def BoardState.observation (b : BoardState) : List Float :=
  (List.range 64).map (fun i => observationAt b i)

def actionMaskAt (b : BoardState) (cell : Nat) : Float :=
  if b.isTerminal then
    0.0
  else if cell < 64 && !((b.revealedMask ||| b.flaggedMask).testBit cell) then
    1.0
  else
    0.0

def BoardState.actionMask (b : BoardState) : List Float :=
  (List.range 64).map (fun i => actionMaskAt b i)

end LdltMines
