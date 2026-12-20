import Init.Omega
import LdltMines.Core

/-!
# Reachability invariants and transition proofs for `ldlt-mines`

The central invariant `BoardInvariant` ties each stored field of `BoardState`
to its ground-truth meaning: 64-bit mask bounds, bomb-count/popcount agreement,
adjacency-count recomputation, disjoint revealed/flagged masks, detonated bombs
subset of mines and revealed cells, strike accounting, and terminal/win
consistency.  We prove construction preserves it and every accepted `step`
preserves it, then derive exact rejection/acceptance, action-mask, and
observation theorems.
-/

namespace LdltMines

/-! ## Small mask helpers -/

theorem zero_lt_two_pow64 : (0 : Nat) < 2 ^ 64 := Nat.two_pow_pos 64

theorem testBit_lt_of_bounded {m i : Nat} (hb : m < 2 ^ 64) (hi : 64 ≤ i) :
    m.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))

theorem bounded_zero : (0 : Nat) < 2 ^ 64 := zero_lt_two_pow64

theorem testBit_zero_false (i : Nat) : (0 : Nat).testBit i = false := Nat.zero_testBit i

theorem neq_true_false {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

theorem neighbors_lt {cell n : Nat} (h : n ∈ neighbors cell) : n < 64 :=
  ((mem_neighbors_iff).mp h).1

theorem adjAt_recompute (mask : Nat) (i : Fin 64) :
    adjAt (recomputeAdj mask) i.val = mineAdjCount mask i.val := by
  simp [adjAt, recomputeAdj, i.isLt]

theorem adjAt_recompute_of_lt (mask c : Nat) (hc : c < 64) :
    adjAt (recomputeAdj mask) c = mineAdjCount mask c := by
  simp [adjAt, recomputeAdj, hc]

theorem not_neighbor_mine_of_zero {mine : Nat} {adj : Fin 64 → Nat}
    (hmineAdj : ∀ c < 64, adjAt adj c = mineAdjCount mine c)
    {c n : Nat} (hc : c < 64) (hzero : adjAt adj c = 0)
    (hn : n ∈ neighbors c) : mine.testBit n = false := by
  cases hbit : mine.testBit n
  · rfl
  · have hpos : 0 < mineAdjCount mine c := adjacentMine_pos_of_mem hn hbit
    have hEq := hmineAdj c hc
    omega

/-! ## Invariant -/

/-- Structural invariant of every reachable board state. -/
structure BoardInvariant (b : BoardState) : Prop where
  mineBounded : b.mineMask < 2 ^ 64
  revealedBounded : b.revealedMask < 2 ^ 64
  flaggedBounded : b.flaggedMask < 2 ^ 64
  detonatedBounded : b.detonatedMask < 2 ^ 64
  numBombsEq : b.numBombs = popcount64 b.mineMask
  adjOk : ∀ i : Fin 64, b.adjCounts i = mineAdjCount b.mineMask i.val
  revealedFlaggedDisjoint :
    ∀ i < 64, ¬ (b.revealedMask.testBit i = true ∧ b.flaggedMask.testBit i = true)
  detonatedSubRevealed :
    ∀ i < 64, b.detonatedMask.testBit i = true → b.revealedMask.testBit i = true
  detonatedSubMine :
    ∀ i < 64, b.detonatedMask.testBit i = true → b.mineMask.testBit i = true
  revealedMineSubDetonated :
    ∀ i < 64, b.revealedMask.testBit i = true → b.mineMask.testBit i = true →
      b.detonatedMask.testBit i = true
  strikesEq : b.strikes = popcount64 b.detonatedMask
  strikesLe : b.strikes ≤ 64
  wonTerminal : b.isWon = true → b.isTerminal = true
  wonAllSafeRevealed :
    b.isWon = true → ∀ i < 64, b.mineMask.testBit i = false →
      b.revealedMask.testBit i = true
  terminalReason :
    b.isTerminal = true → b.isWon = true ∨ b.strikes ≥ b.rules.maxStrikes

namespace BoardInvariant

theorem adjAtOk {b : BoardState} (h : BoardInvariant b) {c : Nat} (hc : c < 64) :
    adjAt b.adjCounts c = mineAdjCount b.mineMask c := by
  simpa [adjAt, hc] using h.adjOk ⟨c, hc⟩

theorem numBombsLe {b : BoardState} (h : BoardInvariant b) : b.numBombs ≤ 64 := by
  rw [h.numBombsEq]
  exact popcount64_le_64 b.mineMask

theorem nonterminal_not_won {b : BoardState} (h : BoardInvariant b)
    (ht : b.isTerminal = false) : b.isWon = false := by
  cases hw : b.isWon
  · rfl
  · have := h.wonTerminal hw
    rw [ht] at this
    cases this

theorem testBit_false_of_bounded {m i : Nat} (hb : m < 2 ^ 64) (hi : 64 ≤ i) :
    m.testBit i = false := testBit_lt_of_bounded hb hi

end BoardInvariant

/-! ## Safe-reveal count and win characterization -/

def revealedNonMineCount (b : BoardState) : Nat :=
  countBits 64 (fun i => b.revealedMask.testBit i && !(b.mineMask.testBit i))

def safeRevealedCount (b : BoardState) : Nat :=
  popcount64 (b.revealedMask &&& (FULL64 ^^^ b.mineMask))

theorem safeRevealed_eq (b : BoardState) :
    safeRevealedCount b = revealedNonMineCount b := by
  unfold safeRevealedCount popcount64 revealedNonMineCount
  apply countBits_congr
  intro i hi
  rw [Nat.testBit_and, Nat.testBit_xor, testBit_full64_of_lt hi]
  cases b.revealedMask.testBit i <;> cases b.mineMask.testBit i <;> simp

theorem revealedNonMine_subset_notmine {b : BoardState} :
    ∀ i < 64,
      (b.revealedMask.testBit i && !(b.mineMask.testBit i)) = true →
        (!(b.mineMask.testBit i)) = true := by
  intro i hi h
  exact (Bool.and_eq_true _ _).mp h |>.2

theorem revealedNonMine_eq_notmine_of_ge {b : BoardState} (hinv : BoardInvariant b)
    (hge : safeRevealedCount b ≥ 64 - b.numBombs) :
    revealedNonMineCount b = countBits 64 (fun i => !(b.mineMask.testBit i)) := by
  rw [safeRevealed_eq] at hge
  have hnotEq : countBits 64 (fun i => !(b.mineMask.testBit i)) = 64 - b.numBombs := by
    rw [hinv.numBombsEq]
    unfold popcount64
    exact countBits_not 64 (fun i => b.mineMask.testBit i)
  have hle : revealedNonMineCount b ≤ countBits 64 (fun i => !(b.mineMask.testBit i)) :=
    countBits_subset_le (revealedNonMine_subset_notmine)
  omega

theorem winAllSafe_of_ge {b : BoardState} (hinv : BoardInvariant b)
    (hge : safeRevealedCount b ≥ 64 - b.numBombs) :
    ∀ i < 64, b.mineMask.testBit i = false → b.revealedMask.testBit i = true := by
  have heq := revealedNonMine_eq_notmine_of_ge hinv hge
  intro i hi hmine
  have hnot_i : (!(b.mineMask.testBit i)) = true := by simp [hmine]
  cases hrev : b.revealedMask.testBit i
  · have hmissing :
        (b.revealedMask.testBit i && !(b.mineMask.testBit i)) = false := by
      simp [hrev]
    have hstrict := countBits_lt_of_subset_of_missing
      (n := 64)
      (f := fun i => b.revealedMask.testBit i && !(b.mineMask.testBit i))
      (g := fun i => !(b.mineMask.testBit i))
      revealedNonMine_subset_notmine (j := i) hi hmissing hnot_i
    unfold revealedNonMineCount at heq
    rw [heq] at hstrict
    exact (Nat.lt_irrefl _ hstrict).elim
  · rfl

/-! ## Cascade closure properties -/

theorem processNeighbors_bounded {flagged : Nat} {adj : Fin 64 → Nat}
    {queue : List Nat} {rev count : Nat} {xs : List Nat}
    (hrev : rev < 2 ^ 64) (hxs : ∀ n ∈ xs, n < 64) :
    (processNeighbors flagged adj queue rev count xs).1 < 2 ^ 64 := by
  induction xs generalizing rev count queue with
  | nil => simpa [processNeighbors] using hrev
  | cons n rest ih =>
    simp only [processNeighbors]
    split
    · apply ih hrev
      intro x hx
      exact hxs x (List.mem_cons_of_mem n hx)
    · apply ih
      · exact Nat.or_lt_two_pow hrev
          (bit_lt_two_pow_64 (hxs n (by simp)))
      · intro x hx
        exact hxs x (List.mem_cons_of_mem n hx)

theorem processNeighbors_disjoint {flagged : Nat} {adj : Fin 64 → Nat}
    {queue : List Nat} {rev count : Nat} {xs : List Nat}
    (hdisj : ∀ i < 64,
      ¬ (rev.testBit i = true ∧ flagged.testBit i = true)) :
    ∀ i < 64,
      ¬ ((processNeighbors flagged adj queue rev count xs).1.testBit i = true ∧
          flagged.testBit i = true) := by
  induction xs generalizing rev count queue with
  | nil => simpa [processNeighbors] using hdisj
  | cons n rest ih =>
    simp only [processNeighbors]
    split
    · apply ih hdisj
    · rename_i hcond
      have hfalse : (rev.testBit n || flagged.testBit n) = false := neq_true_false hcond
      have hflag : flagged.testBit n = false := by
        cases hf : flagged.testBit n
        · rfl
        · have : (rev.testBit n || flagged.testBit n) = true := by simp [hf]
          exact absurd this hcond
      have hdisj' : ∀ i < 64,
          ¬ ((rev ||| bit n).testBit i = true ∧ flagged.testBit i = true) := by
        intro i hi hcon
        rw [Nat.testBit_or, testBit_bit] at hcon
        rcases hcon with ⟨hror, hfi⟩
        cases hr : rev.testBit i with
        | true => exact hdisj i hi ⟨hr, hfi⟩
        | false =>
          simp [hr] at hror
          have hni : n = i := hror
          rw [hni] at hflag
          rw [hflag] at hfi
          cases hfi
      apply ih hdisj'

theorem processNeighbors_new_safe {flagged : Nat} {adj : Fin 64 → Nat}
    {queue : List Nat} {rev count : Nat} {xs : List Nat} {mine : Nat}
    (hxs : ∀ n ∈ xs, n < 64 ∧ mine.testBit n = false) :
    ∀ i < 64,
      (processNeighbors flagged adj queue rev count xs).1.testBit i = true →
        rev.testBit i = true ∨ mine.testBit i = false := by
  induction xs generalizing rev count queue with
  | nil =>
    intro i hi hbit
    left
    simpa [processNeighbors] using hbit
  | cons n rest ih =>
    simp only [processNeighbors]
    split
    · apply ih (fun x hx => hxs x (List.mem_cons_of_mem n hx))
    · rename_i hcond
      have hn := hxs n (by simp)
      have hsafe_bits : ∀ i < 64,
          (rev ||| bit n).testBit i = true →
            rev.testBit i = true ∨ mine.testBit i = false := by
        intro i hi hbit
        rw [Nat.testBit_or, testBit_bit] at hbit
        cases hri : rev.testBit i with
        | true => left; rfl
        | false =>
          simp [hri] at hbit
          right
          have hni : n = i := hbit
          rw [← hni]
          exact hn.2
      have hmid := ih (rev := rev ||| bit n) (count := count + 1)
        (queue := if adjAt adj n = 0 then queue ++ [n] else queue)
        (fun x hx => hxs x (List.mem_cons_of_mem n hx))
      intro i hi hfin
      rcases hmid i hi hfin with h | h
      · rcases hsafe_bits i hi h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      · exact Or.inr h

theorem processNeighbors_queue {flagged : Nat} {adj : Fin 64 → Nat}
    {queue : List Nat} {rev count : Nat} {xs : List Nat}
    (hq : ∀ c ∈ queue, c < 64 ∧ adjAt adj c = 0)
    (hxslt : ∀ n ∈ xs, n < 64) :
    ∀ c ∈ (processNeighbors flagged adj queue rev count xs).2.2,
      c < 64 ∧ adjAt adj c = 0 := by
  induction xs generalizing rev count queue with
  | nil => simpa [processNeighbors] using hq
  | cons n rest ih =>
    simp only [processNeighbors]
    split
    · apply ih hq
      intro x hx
      exact hxslt x (List.mem_cons_of_mem n hx)
    · have hq' : ∀ c ∈ (if adjAt adj n = 0 then queue ++ [n] else queue),
          c < 64 ∧ adjAt adj c = 0 := by
        by_cases hz : adjAt adj n = 0
        · simp only [hz, ↓reduceIte]
          intro c hc
          rw [List.mem_append] at hc
          rcases hc with h | h
          · exact hq c h
          · rw [List.mem_singleton] at h
            subst c
            exact ⟨hxslt n (by simp), hz⟩
        · simp only [hz, ↓reduceIte]
          exact hq
      apply ih hq'
      intro x hx
      exact hxslt x (List.mem_cons_of_mem n hx)

theorem processNeighbors_monotonic {flagged : Nat} {adj : Fin 64 → Nat}
    {queue : List Nat} {rev count : Nat} {xs : List Nat} :
    ∀ i < 64, rev.testBit i = true →
      (processNeighbors flagged adj queue rev count xs).1.testBit i = true := by
  induction xs generalizing rev count queue with
  | nil =>
    intro i hi hbit
    simpa [processNeighbors] using hbit
  | cons n rest ih =>
    simp only [processNeighbors]
    split
    · exact ih
    · intro i hi hbit
      apply ih (rev := rev ||| bit n) (count := count + 1) (queue :=
        if adjAt adj n = 0 then queue ++ [n] else queue) i hi
      rw [Nat.testBit_or, hbit]
      rfl

theorem cascadeLoop_spec {flagged mine : Nat} {adj : Fin 64 → Nat}
    (hmineAdj : ∀ c < 64, adjAt adj c = mineAdjCount mine c)
    {fuel : Nat} {queue : List Nat} {rev count : Nat}
    (hrevb : rev < 2 ^ 64)
    (hdisj : ∀ i < 64, ¬ (rev.testBit i = true ∧ flagged.testBit i = true))
    (hqueue : ∀ c ∈ queue, c < 64 ∧ adjAt adj c = 0) :
    (cascadeLoop flagged adj fuel queue rev count).1 < 2 ^ 64 ∧
    (∀ i < 64,
      ¬ ((cascadeLoop flagged adj fuel queue rev count).1.testBit i = true ∧
          flagged.testBit i = true)) ∧
    (∀ i < 64,
      (cascadeLoop flagged adj fuel queue rev count).1.testBit i = true →
        rev.testBit i = true ∨ mine.testBit i = false) ∧
    (∀ i < 64,
      rev.testBit i = true →
        (cascadeLoop flagged adj fuel queue rev count).1.testBit i = true) := by
  induction fuel generalizing queue rev count with
  | zero =>
    simp only [cascadeLoop]
    exact ⟨hrevb, hdisj, fun i hi h => Or.inl h, fun i hi h => h⟩
  | succ fuel ih =>
    cases queue with
    | nil =>
      simp only [cascadeLoop]
      exact ⟨hrevb, hdisj, fun i hi h => Or.inl h, fun i hi h => h⟩
    | cons curr rest =>
      have hcurr := hqueue curr (by simp)
      have hrest_q : ∀ c ∈ rest, c < 64 ∧ adjAt adj c = 0 :=
        fun c hc => hqueue c (List.mem_cons_of_mem curr hc)
      have hneigh_lt : ∀ n ∈ neighbors curr, n < 64 :=
        fun n hn => neighbors_lt hn
      have hneigh_safe : ∀ n ∈ neighbors curr, n < 64 ∧ mine.testBit n = false := by
        intro n hn
        exact ⟨neighbors_lt hn,
          not_neighbor_mine_of_zero hmineAdj hcurr.1 hcurr.2 hn⟩
      let P := processNeighbors flagged adj rest rev count (neighbors curr)
      have hEq : cascadeLoop flagged adj (fuel + 1) (curr :: rest) rev count =
          cascadeLoop flagged adj fuel P.2.2 P.1 P.2.1 := by
        simp only [cascadeLoop, P]
      rw [hEq]
      have hrevP : P.1 < 2 ^ 64 :=
        processNeighbors_bounded (flagged := flagged) (adj := adj)
          (queue := rest) (rev := rev) (count := count) (xs := neighbors curr)
          hrevb hneigh_lt
      have hdisjP : ∀ i < 64,
          ¬ (P.1.testBit i = true ∧ flagged.testBit i = true) :=
        processNeighbors_disjoint (flagged := flagged) (adj := adj)
          (queue := rest) (rev := rev) (count := count) (xs := neighbors curr)
          hdisj
      have hsafeP : ∀ i < 64,
          P.1.testBit i = true →
            rev.testBit i = true ∨ mine.testBit i = false :=
        processNeighbors_new_safe (flagged := flagged) (adj := adj)
          (queue := rest) (rev := rev) (count := count) (xs := neighbors curr)
          (mine := mine) hneigh_safe
      have hqP : ∀ c ∈ P.2.2, c < 64 ∧ adjAt adj c = 0 :=
        processNeighbors_queue (flagged := flagged) (adj := adj)
          (queue := rest) (rev := rev) (count := count) (xs := neighbors curr)
          hrest_q hneigh_lt
      have hih := ih (queue := P.2.2) (rev := P.1) (count := P.2.1)
        hrevP hdisjP hqP
      have hqh := hih.2.2
      refine ⟨hih.1, hih.2.1, ?_, ?_⟩
      · intro i hi hbit
        rcases hqh.1 i hi hbit with hrev' | hmine
        · rcases hsafeP i hi hrev' with hrev | hmine2
          · exact Or.inl hrev
          · exact Or.inr hmine2
        · exact Or.inr hmine
      · intro i hi hbit
        apply hqh.2 i hi
        apply processNeighbors_monotonic (flagged := flagged) (adj := adj)
          (queue := rest) (rev := rev) (count := count) (xs := neighbors curr)
          i hi hbit

/-! ## Reveal-with-cascade specification -/

theorem revealWithCascade_spec {b : BoardState} {cell : Nat}
    (hadj : ∀ c < 64, adjAt b.adjCounts c = mineAdjCount b.mineMask c)
    (hrevb : b.revealedMask < 2 ^ 64)
    (hdisj : ∀ i < 64,
      ¬ (b.revealedMask.testBit i = true ∧ b.flaggedMask.testBit i = true))
    (hcell : cell < 64)
    (hnotflag : b.flaggedMask.testBit cell = false)
    (hnotmine : b.mineMask.testBit cell = false) :
    let r := revealWithCascade b cell
    r.1.revealedMask < 2 ^ 64 ∧
    (∀ i < 64,
      ¬ (r.1.revealedMask.testBit i = true ∧ b.flaggedMask.testBit i = true)) ∧
    (∀ i < 64,
      r.1.revealedMask.testBit i = true →
        b.revealedMask.testBit i = true ∨ b.mineMask.testBit i = false) ∧
    (∀ i < 64,
      b.revealedMask.testBit i = true → r.1.revealedMask.testBit i = true) := by
  let rev0 := b.revealedMask ||| bit cell
  have hrev0b : rev0 < 2 ^ 64 :=
    Nat.or_lt_two_pow hrevb (bit_lt_two_pow_64 hcell)
  have hdisj0 : ∀ i < 64,
      ¬ (rev0.testBit i = true ∧ b.flaggedMask.testBit i = true) := by
    intro i hi hcon
    dsimp [rev0] at hcon
    rw [Nat.testBit_or, testBit_bit] at hcon
    rcases hcon with ⟨hror, hflag⟩
    cases hr : b.revealedMask.testBit i with
    | true => exact hdisj i hi ⟨hr, hflag⟩
    | false =>
      simp [hr] at hror
      have hni : cell = i := hror
      rw [← hni] at hflag
      rw [hnotflag] at hflag
      cases hflag
  have hsafe0 : ∀ i < 64,
      rev0.testBit i = true →
        b.revealedMask.testBit i = true ∨ b.mineMask.testBit i = false := by
    intro i hi hbit
    dsimp [rev0] at hbit
    rw [Nat.testBit_or, testBit_bit] at hbit
    cases hr : b.revealedMask.testBit i with
    | true => left; rfl
    | false =>
      simp [hr] at hbit
      right
      have hci : cell = i := hbit
      rw [← hci]
      exact hnotmine
  have hmono0 : ∀ i < 64,
      b.revealedMask.testBit i = true → rev0.testBit i = true := by
    intro i hi hbit
    dsimp [rev0]
    rw [Nat.testBit_or, hbit]
    rfl
  dsimp only [revealWithCascade]
  by_cases hzero : adjAt b.adjCounts cell = 0
  · simp only [hzero, ↓reduceIte]
    have hcq : ∀ c ∈ [cell], c < 64 ∧ adjAt b.adjCounts c = 0 := by
      intro c hc
      rw [List.mem_singleton] at hc
      subst c
      exact ⟨hcell, hzero⟩
    have hspec := cascadeLoop_spec (flagged := b.flaggedMask) (mine := b.mineMask)
      (adj := b.adjCounts) hadj (fuel := 64) (queue := [cell])
      (rev := rev0) (count := 1) hrev0b hdisj0 hcq
    refine ⟨hspec.1, hspec.2.1, ?_, ?_⟩
    · intro i hi hbit
      rcases hspec.2.2.1 i hi hbit with h0 | hmine
      · rcases hsafe0 i hi h0 with hrev | hmine2
        · exact Or.inl hrev
        · exact Or.inr hmine2
      · exact Or.inr hmine
    · intro i hi hbit
      exact hspec.2.2.2 i hi (hmono0 i hi hbit)
  · simp only [hzero, ↓reduceIte]
    refine ⟨hrev0b, hdisj0, hsafe0, hmono0⟩

/-! ## Construction preserves the invariant -/

theorem popcount64_zero : popcount64 0 = 0 := by
  unfold popcount64
  exact countBits_zero_of_false (fun i _ => Nat.zero_testBit i)

theorem BoardInvariant.fromMineMask (mineMask : Nat) (rules : Rules) :
    BoardInvariant (BoardState.fromMineMask mineMask rules) := by
  let m := mineMask &&& FULL64
  have hmb : m < 2 ^ 64 := Nat.and_lt_two_pow mineMask full64_lt
  refine
    { mineBounded := hmb
      revealedBounded := zero_lt_two_pow64
      flaggedBounded := zero_lt_two_pow64
      detonatedBounded := zero_lt_two_pow64
      numBombsEq := rfl
      adjOk := ?_
      revealedFlaggedDisjoint := ?_
      detonatedSubRevealed := ?_
      detonatedSubMine := ?_
      revealedMineSubDetonated := ?_
      strikesEq := ?_
      strikesLe := ?_
      wonTerminal := ?_
      wonAllSafeRevealed := ?_
      terminalReason := ?_ }
  · intro i
    rfl
  · intro i hi h
    simp [BoardState.fromMineMask, BoardState.mkFresh] at h
  · intro i hi h
    simp [BoardState.fromMineMask, BoardState.mkFresh] at h
  · intro i hi h
    simp [BoardState.fromMineMask, BoardState.mkFresh] at h
  · intro i hi hr hm
    simp [BoardState.fromMineMask, BoardState.mkFresh] at hr
  · simp [BoardState.fromMineMask, BoardState.mkFresh, popcount64_zero]
  · simp [BoardState.fromMineMask, BoardState.mkFresh]
  · intro h
    simp [BoardState.fromMineMask, BoardState.mkFresh] at h
  · intro h
    simp [BoardState.fromMineMask, BoardState.mkFresh] at h
  · intro h
    simp [BoardState.fromMineMask, BoardState.mkFresh] at h

theorem seedMaskFuel_lt (seed : UInt64) (target fuel : Nat) :
    seedMaskFuel seed target fuel < 2 ^ 64 := by
  unfold seedMaskFuel
  have h := UInt64.toNat_lt_size (seedMaskFuelGo target fuel seed 0 0)
  simpa [UInt64.size] using h

theorem BoardInvariant.newSeededFuel (seed : UInt64) (numBombs fuel : Nat)
    (rules : Rules)
    (hpop : popcount64 (seedMaskFuel seed (clampBombs numBombs) fuel) =
      clampBombs numBombs) :
    BoardInvariant (BoardState.newSeededFuel seed numBombs fuel rules) := by
  let m := seedMaskFuel seed (clampBombs numBombs) fuel
  have hmb : m < 2 ^ 64 := seedMaskFuel_lt seed (clampBombs numBombs) fuel
  refine
    { mineBounded := hmb
      revealedBounded := zero_lt_two_pow64
      flaggedBounded := zero_lt_two_pow64
      detonatedBounded := zero_lt_two_pow64
      numBombsEq := ?_
      adjOk := ?_
      revealedFlaggedDisjoint := ?_
      detonatedSubRevealed := ?_
      detonatedSubMine := ?_
      revealedMineSubDetonated := ?_
      strikesEq := ?_
      strikesLe := ?_
      wonTerminal := ?_
      wonAllSafeRevealed := ?_
      terminalReason := ?_ }
  · dsimp [BoardState.newSeededFuel, BoardState.mkFresh]
    exact hpop.symm
  · intro i
    rfl
  · intro i hi h
    simp [BoardState.newSeededFuel, BoardState.mkFresh] at h
  · intro i hi h
    simp [BoardState.newSeededFuel, BoardState.mkFresh] at h
  · intro i hi h
    simp [BoardState.newSeededFuel, BoardState.mkFresh] at h
  · intro i hi hr hm
    simp [BoardState.newSeededFuel, BoardState.mkFresh] at hr
  · simp [BoardState.newSeededFuel, BoardState.mkFresh, popcount64_zero]
  · simp [BoardState.newSeededFuel, BoardState.mkFresh]
  · intro h
    simp [BoardState.newSeededFuel, BoardState.mkFresh] at h
  · intro h
    simp [BoardState.newSeededFuel, BoardState.mkFresh] at h
  · intro h
    simp [BoardState.newSeededFuel, BoardState.mkFresh] at h

/-! ## Relocation -/

theorem countBits_pos_of_true {n : Nat} {f : Nat → Bool} {i : Nat}
    (hi : i < n) (hf : f i = true) : 0 < countBits n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countBits]
    by_cases hin : i < n
    · have hpos := ih hin
      omega
    · have hieq : i = n := by omega
      subst i
      simp [hf]

theorem popcount64_pos_of_testBit {m i : Nat} (hb : m < 2 ^ 64)
    (h : m.testBit i = true) : 0 < popcount64 m := by
  have hi : i < 64 := by
    by_cases hlt : i < 64
    · exact hlt
    · have hge : 64 ≤ i := Nat.le_of_not_lt hlt
      have hfalse := testBit_lt_of_bounded hb hge
      rw [h] at hfalse
      cases hfalse
  exact countBits_pos_of_true hi h


theorem relocateMine_find_some_facts {b : BoardState} {hit repl : Nat}
    (hfind : (List.range 64).find?
      (fun c => (c != hit) && !(b.mineMask.testBit c)) = some repl)
    (hhit : hit < 64) (hbounded : b.mineMask < 2 ^ 64)
    (hset : b.mineMask.testBit hit = true) :
    let cleared := b.mineMask &&& (FULL64 ^^^ bit hit)
    let m' := cleared ||| bit repl
    repl < 64 ∧ repl ≠ hit ∧ b.mineMask.testBit repl = false ∧
    m' < 2 ^ 64 ∧ popcount64 m' = popcount64 b.mineMask ∧
    m'.testBit hit = false ∧ m'.testBit repl = true := by
  have hmem : repl ∈ List.range 64 :=
    List.mem_of_find?_eq_some (p := fun c => (c != hit) && !(b.mineMask.testBit c))
      (l := List.range 64) (a := repl) hfind
  have hpred : ((repl != hit) && !(b.mineMask.testBit repl)) = true :=
    List.find?_some (p := fun c => (c != hit) && !(b.mineMask.testBit c))
      (l := List.range 64) (a := repl) hfind
  have hreplt : repl < 64 := by simpa using hmem
  have hpredParts := (Bool.and_eq_true _ _).mp hpred
  have hneBool : (repl != hit) = true := hpredParts.1
  have hnotBool : (!(b.mineMask.testBit repl)) = true := hpredParts.2
  have hreplne : repl ≠ hit := by
    intro heq
    rw [heq] at hneBool
    simp at hneBool
  have hreplfalse : b.mineMask.testBit repl = false := by
    cases hb : b.mineMask.testBit repl <;> simp [hb] at hnotBool ⊢
  let cleared := b.mineMask &&& (FULL64 ^^^ bit hit)
  let m' := cleared ||| bit repl
  have hcleared_bound : cleared < 2 ^ 64 :=
    Nat.and_lt_two_pow b.mineMask
      (Nat.xor_lt_two_pow full64_lt (bit_lt_two_pow_64 hhit))
  have hm'bound : m' < 2 ^ 64 :=
    Nat.or_lt_two_pow hcleared_bound (bit_lt_two_pow_64 hreplt)
  have hcleared_hit : cleared.testBit hit = false := by
    dsimp [cleared]
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_bit_self, testBit_full64_of_lt hhit]
    cases b.mineMask.testBit hit <;> simp
  have hhit_ne_repl : hit ≠ repl := fun h => hreplne h.symm
  have hcleared_repl : cleared.testBit repl = false := by
    dsimp [cleared]
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_bit_of_ne hhit_ne_repl]
    simp [hreplfalse]
  have hm'hit : m'.testBit hit = false := by
    dsimp [m']
    rw [Nat.testBit_or, hcleared_hit, testBit_bit_of_ne hreplne]
    simp
  have hm'repl : m'.testBit repl = true := by
    dsimp [m']
    rw [Nat.testBit_or, testBit_bit_self]
    simp
  have hcleared_pop := popcount64_clear_set (m := b.mineMask) (c := hit) hhit hset
  have hm'pop := popcount64_or_unset (m := cleared) (c := repl) hreplt hcleared_repl
  have hpos := popcount64_pos_of_testBit hbounded hset
  have hpop : popcount64 m' = popcount64 b.mineMask := by
    change popcount64 (cleared ||| bit repl) = popcount64 b.mineMask
    rw [hm'pop, hcleared_pop]
    omega
  exact ⟨hreplt, hreplne, hreplfalse, hm'bound, hpop, hm'hit, hm'repl⟩

theorem relocateMine_preserves_other_fields (b : BoardState) (hit : Nat) :
    let b' := b.relocateMine hit
    b'.seed = b.seed ∧ b'.numBombs = b.numBombs ∧ b'.moveCount = b.moveCount ∧
    b'.strikes = b.strikes ∧ b'.rules = b.rules ∧
    b'.revealedMask = b.revealedMask ∧ b'.flaggedMask = b.flaggedMask ∧
    b'.detonatedMask = b.detonatedMask ∧ b'.isTerminal = b.isTerminal ∧
    b'.isWon = b.isWon := by
  unfold BoardState.relocateMine
  split <;> simp

theorem relocateMine_none_eq {b : BoardState} {hit : Nat}
    (hfind : (List.range 64).find?
      (fun c => (c != hit) && !(b.mineMask.testBit c)) = none) :
    b.relocateMine hit = b := by
  unfold BoardState.relocateMine
  rw [hfind]

theorem relocateMine_some_eq {b : BoardState} {hit repl : Nat}
    (hfind : (List.range 64).find?
      (fun c => (c != hit) && !(b.mineMask.testBit c)) = some repl) :
    b.relocateMine hit =
      { seed := b.seed
        numBombs := b.numBombs
        moveCount := b.moveCount
        strikes := b.strikes
        rules := b.rules
        mineMask := (b.mineMask &&& (FULL64 ^^^ bit hit)) ||| bit repl
        adjCounts := recomputeAdj ((b.mineMask &&& (FULL64 ^^^ bit hit)) ||| bit repl)
        revealedMask := b.revealedMask
        flaggedMask := b.flaggedMask
        detonatedMask := b.detonatedMask
        isTerminal := b.isTerminal
        isWon := b.isWon } := by
  unfold BoardState.relocateMine
  rw [hfind]

theorem relocateMine_some_hit_false {b : BoardState} {hit repl : Nat}
    (hfind : (List.range 64).find?
      (fun c => (c != hit) && !(b.mineMask.testBit c)) = some repl)
    (hhit : hit < 64) (hbounded : b.mineMask < 2 ^ 64)
    (hset : b.mineMask.testBit hit = true) :
    (b.relocateMine hit).mineMask.testBit hit = false := by
  have hfacts := relocateMine_find_some_facts hfind hhit hbounded hset
  obtain ⟨_, _, _, _, _, hhitfalse, _⟩ := hfacts
  rw [relocateMine_some_eq hfind]
  exact hhitfalse

theorem relocateMine_still_mine_eq {b : BoardState} {hit : Nat}
    (hhit : hit < 64) (hbounded : b.mineMask < 2 ^ 64)
    (hset : b.mineMask.testBit hit = true)
    (hstill : (b.relocateMine hit).mineMask.testBit hit = true) :
    b.relocateMine hit = b := by
  cases hfind : (List.range 64).find?
      (fun c => (c != hit) && !(b.mineMask.testBit c)) with
  | none => exact relocateMine_none_eq hfind
  | some repl =>
    have hfalse := relocateMine_some_hit_false (b := b) (hit := hit) (repl := repl)
      hfind hhit hbounded hset
    rw [hfalse] at hstill
    cases hstill

theorem BoardInvariant.relocateMine {b : BoardState} (hinv : BoardInvariant b)
    {hit : Nat} (hhit : hit < 64) (hset : b.mineMask.testBit hit = true)
    (hrevZero : b.revealedMask = 0) :
    BoardInvariant (b.relocateMine hit) := by
  cases hfind : (List.range 64).find?
      (fun c => (c != hit) && !(b.mineMask.testBit c)) with
  | none =>
    rw [relocateMine_none_eq hfind]
    exact hinv
  | some repl =>
    have hfacts := relocateMine_find_some_facts (b := b) (hit := hit) (repl := repl)
      hfind hhit hinv.mineBounded hset
    obtain ⟨hreplt, hreplne, hreplfalse, hm'bound, hpop, hm'hit, hm'repl⟩ := hfacts
    have hdetZero : b.detonatedMask = 0 := by
      apply eq_zero_of_bounded_of_no_bits hinv.detonatedBounded
      intro i hi
      cases hbit : b.detonatedMask.testBit i
      · rfl
      · exfalso
        have hrev := hinv.detonatedSubRevealed i hi hbit
        rw [hrevZero] at hrev
        have hfalse := Nat.zero_testBit i
        rw [hfalse] at hrev
        cases hrev
    have hnotWon : b.isWon = false := by
      cases hw : b.isWon
      · rfl
      · exfalso
        have hsafe := hinv.wonAllSafeRevealed hw repl hreplt hreplfalse
        rw [hrevZero] at hsafe
        have hfalse := Nat.zero_testBit repl
        rw [hfalse] at hsafe
        cases hsafe
    rw [relocateMine_some_eq hfind]
    refine
      { mineBounded := hm'bound
        revealedBounded := hinv.revealedBounded
        flaggedBounded := hinv.flaggedBounded
        detonatedBounded := hinv.detonatedBounded
        numBombsEq := ?_
        adjOk := ?_
        revealedFlaggedDisjoint := hinv.revealedFlaggedDisjoint
        detonatedSubRevealed := hinv.detonatedSubRevealed
        detonatedSubMine := ?_
        revealedMineSubDetonated := ?_
        strikesEq := hinv.strikesEq
        strikesLe := hinv.strikesLe
        wonTerminal := ?_
        wonAllSafeRevealed := ?_
        terminalReason := ?_ }
    · exact hinv.numBombsEq.trans hpop.symm
    · intro i
      rfl
    · intro i hi hdt
      rw [hdetZero] at hdt
      have hfalse := Nat.zero_testBit i
      rw [hfalse] at hdt
      cases hdt
    · intro i hi hrev hm
      rw [hrevZero] at hrev
      have hfalse := Nat.zero_testBit i
      rw [hfalse] at hrev
      cases hrev
    · intro hwon
      rw [hnotWon] at hwon
      cases hwon
    · intro hwon
      rw [hnotWon] at hwon
      cases hwon
    · intro hterm
      rcases hinv.terminalReason hterm with hw | hs
      · rw [hnotWon] at hw
        cases hw
      · exact Or.inr hs

/-! ## Transition helper preservation lemmas -/

theorem BoardInvariant.bumpMoveCount {b : BoardState} (hinv : BoardInvariant b) :
    BoardInvariant b.bumpMoveCount := by
  unfold BoardState.bumpMoveCount
  rcases hinv with ⟨hm, hr, hf, hd, hn, ha, hdisj, hdsr, hdsm, hrms,
    hse, hsle, hwt, hwar, htr⟩
  exact ⟨hm, hr, hf, hd, hn, ha, hdisj, hdsr, hdsm, hrms,
    hse, hsle, hwt, hwar, htr⟩

theorem BoardInvariant.toggleFlag {b : BoardState} (hinv : BoardInvariant b)
    {cell : Nat} (hcell : cell < 64)
    (hnotrev : b.revealedMask.testBit cell = false) :
    BoardInvariant (b.toggleFlag cell) := by
  unfold BoardState.toggleFlag
  refine
    { mineBounded := hinv.mineBounded
      revealedBounded := hinv.revealedBounded
      flaggedBounded := Nat.xor_lt_two_pow hinv.flaggedBounded
        (bit_lt_two_pow_64 hcell)
      detonatedBounded := hinv.detonatedBounded
      numBombsEq := hinv.numBombsEq
      adjOk := hinv.adjOk
      revealedFlaggedDisjoint := ?_
      detonatedSubRevealed := hinv.detonatedSubRevealed
      detonatedSubMine := hinv.detonatedSubMine
      revealedMineSubDetonated := hinv.revealedMineSubDetonated
      strikesEq := hinv.strikesEq
      strikesLe := hinv.strikesLe
      wonTerminal := hinv.wonTerminal
      wonAllSafeRevealed := hinv.wonAllSafeRevealed
      terminalReason := hinv.terminalReason }
  intro i hi hcon
  rcases hcon with ⟨hrev, hflag⟩
  rw [Nat.testBit_xor, testBit_bit] at hflag
  by_cases hic : i = cell
  · subst i
    rw [hnotrev] at hrev
    cases hrev
  · have hci : cell ≠ i := fun h => hic h.symm
    simp [hci] at hflag
    exact hinv.revealedFlaggedDisjoint i hi ⟨hrev, hflag⟩

theorem BoardInvariant.firstRevealBoard {b : BoardState} (hinv : BoardInvariant b)
    {cell : Nat} (hcell : cell < 64) :
    BoardInvariant (b.firstRevealBoard cell) ∧
    (b.firstRevealBoard cell).revealedMask = b.revealedMask ∧
    (b.firstRevealBoard cell).flaggedMask = b.flaggedMask ∧
    (b.firstRevealBoard cell).detonatedMask = b.detonatedMask ∧
    (b.firstRevealBoard cell).strikes = b.strikes ∧
    (b.firstRevealBoard cell).rules = b.rules ∧
    (b.firstRevealBoard cell).numBombs = b.numBombs ∧
    (b.firstRevealBoard cell).moveCount = b.moveCount ∧
    (b.firstRevealBoard cell).isTerminal = b.isTerminal ∧
    (b.firstRevealBoard cell).isWon = b.isWon := by
  unfold BoardState.firstRevealBoard
  by_cases hcond : (decide (b.revealedMask = 0) && b.mineMask.testBit cell) = true
  · simp only [hcond, ↓reduceIte]
    have hparts := (Bool.and_eq_true _ _).mp hcond
    have hrevZero : b.revealedMask = 0 := of_decide_eq_true hparts.1
    have hset : b.mineMask.testBit cell = true := hparts.2
    have hinv' := hinv.relocateMine hcell hset hrevZero
    obtain ⟨_, hnb, hmc, hstrikes, hrules, hrev, hflag, hdet, hterm, hwon⟩ :=
      relocateMine_preserves_other_fields b cell
    exact ⟨hinv', hrev, hflag, hdet, hstrikes, hrules, hnb, hmc, hterm, hwon⟩
  · simp only [hcond]
    exact ⟨hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem BoardInvariant.detonateCell {b : BoardState} (hinv : BoardInvariant b)
    {cell : Nat} (hcell : cell < 64)
    (hnotrev : b.revealedMask.testBit cell = false)
    (hnotflag : b.flaggedMask.testBit cell = false)
    (hmine : b.mineMask.testBit cell = true) :
    BoardInvariant (b.detonateCell cell) := by
  have hnotdet : b.detonatedMask.testBit cell = false := by
    cases hd : b.detonatedMask.testBit cell
    · rfl
    · exfalso
      have hr := hinv.detonatedSubRevealed cell hcell hd
      rw [hnotrev] at hr
      cases hr
  unfold BoardState.detonateCell
  refine
    { mineBounded := hinv.mineBounded
      revealedBounded := Nat.or_lt_two_pow hinv.revealedBounded (bit_lt_two_pow_64 hcell)
      flaggedBounded := hinv.flaggedBounded
      detonatedBounded := Nat.or_lt_two_pow hinv.detonatedBounded (bit_lt_two_pow_64 hcell)
      numBombsEq := hinv.numBombsEq
      adjOk := hinv.adjOk
      revealedFlaggedDisjoint := ?_
      detonatedSubRevealed := ?_
      detonatedSubMine := ?_
      revealedMineSubDetonated := ?_
      strikesEq := ?_
      strikesLe := ?_
      wonTerminal := ?_
      wonAllSafeRevealed := ?_
      terminalReason := ?_ }
  · intro i hi hcon
    rcases hcon with ⟨hrev, hflag⟩
    rw [Nat.testBit_or, testBit_bit, Bool.or_eq_true] at hrev
    rcases hrev with hold | hnew
    · exact hinv.revealedFlaggedDisjoint i hi ⟨hold, hflag⟩
    · have hci : cell = i := of_decide_eq_true hnew
      rw [← hci] at hflag
      rw [hnotflag] at hflag
      cases hflag
  · intro i hi hdet
    rw [Nat.testBit_or, testBit_bit, Bool.or_eq_true] at hdet ⊢
    rcases hdet with hold | hnew
    · left
      exact hinv.detonatedSubRevealed i hi hold
    · right
      exact hnew
  · intro i hi hdet
    rw [Nat.testBit_or, testBit_bit, Bool.or_eq_true] at hdet
    rcases hdet with hold | hnew
    · exact hinv.detonatedSubMine i hi hold
    · have hci : cell = i := of_decide_eq_true hnew
      rw [← hci]
      exact hmine
  · intro i hi hrev hmineNew
    rw [Nat.testBit_or, testBit_bit, Bool.or_eq_true] at hrev
    rw [Nat.testBit_or, testBit_bit, Bool.or_eq_true]
    rcases hrev with hold | hnew
    · left
      exact hinv.revealedMineSubDetonated i hi hold hmineNew
    · right
      exact hnew
  · dsimp only
    rw [popcount64_or_unset hcell hnotdet, ← hinv.strikesEq]
  · have heq : b.strikes + 1 = popcount64 (b.detonatedMask ||| bit cell) := by
      rw [popcount64_or_unset hcell hnotdet, ← hinv.strikesEq]
    rw [heq]
    exact popcount64_le_64 _
  · intro hwon
    exact hinv.wonTerminal hwon
  · intro hwon i hi hmineNew
    have hrevOld := hinv.wonAllSafeRevealed hwon i hi hmineNew
    rw [Nat.testBit_or]
    simp [hrevOld]
  · intro hterm
    rcases hinv.terminalReason hterm with hw | hs
    · exact Or.inl hw
    · right
      dsimp only
      omega

theorem BoardInvariant.revealCascade {b : BoardState} (hinv : BoardInvariant b)
    {cell : Nat} (hcell : cell < 64)
    (hnotflag : b.flaggedMask.testBit cell = false)
    (hnotmine : b.mineMask.testBit cell = false) :
    BoardInvariant (revealWithCascade b cell).1 := by
  have hspec := revealWithCascade_spec (b := b) (cell := cell)
    (hadj := fun c hc => hinv.adjAtOk hc) (hrevb := hinv.revealedBounded)
    (hdisj := hinv.revealedFlaggedDisjoint) (hcell := hcell)
    (hnotflag := hnotflag) (hnotmine := hnotmine)
  obtain ⟨hrevb3, hdisj3, hsafe3, hmono3⟩ := hspec
  refine
    { mineBounded := hinv.mineBounded
      revealedBounded := hrevb3
      flaggedBounded := hinv.flaggedBounded
      detonatedBounded := hinv.detonatedBounded
      numBombsEq := hinv.numBombsEq
      adjOk := hinv.adjOk
      revealedFlaggedDisjoint := hdisj3
      detonatedSubRevealed := ?_
      detonatedSubMine := hinv.detonatedSubMine
      revealedMineSubDetonated := ?_
      strikesEq := hinv.strikesEq
      strikesLe := hinv.strikesLe
      wonTerminal := hinv.wonTerminal
      wonAllSafeRevealed := ?_
      terminalReason := hinv.terminalReason }
  · intro i hi hdet
    apply hmono3 i hi
    exact hinv.detonatedSubRevealed i hi hdet
  · intro i hi hrev hmine
    rcases hsafe3 i hi hrev with hold | hnot
    · exact hinv.revealedMineSubDetonated i hi hold hmine
    · have hmineB : b.mineMask.testBit i = true := by
        simpa [revealWithCascade] using hmine
      rw [hmineB] at hnot
      cases hnot
  · intro hwon i hi hmine
    apply hmono3 i hi
    exact hinv.wonAllSafeRevealed hwon i hi hmine

theorem BoardInvariant.markLoss {b : BoardState} (hinv : BoardInvariant b)
    (hge : b.strikes ≥ b.rules.maxStrikes) :
    BoardInvariant b.markLoss := by
  unfold BoardState.markLoss
  refine
    { mineBounded := hinv.mineBounded
      revealedBounded := hinv.revealedBounded
      flaggedBounded := hinv.flaggedBounded
      detonatedBounded := hinv.detonatedBounded
      numBombsEq := hinv.numBombsEq
      adjOk := hinv.adjOk
      revealedFlaggedDisjoint := hinv.revealedFlaggedDisjoint
      detonatedSubRevealed := hinv.detonatedSubRevealed
      detonatedSubMine := hinv.detonatedSubMine
      revealedMineSubDetonated := hinv.revealedMineSubDetonated
      strikesEq := hinv.strikesEq
      strikesLe := hinv.strikesLe
      wonTerminal := ?_
      wonAllSafeRevealed := ?_
      terminalReason := ?_ }
  · intro h; cases h
  · intro h; cases h
  · intro _
    exact Or.inr hge

theorem BoardInvariant.markWin {b : BoardState} (hinv : BoardInvariant b)
    (hge : safeRevealedCount b ≥ 64 - b.numBombs) :
    BoardInvariant b.markWin := by
  have hsafe := winAllSafe_of_ge hinv hge
  unfold BoardState.markWin
  refine
    { mineBounded := hinv.mineBounded
      revealedBounded := hinv.revealedBounded
      flaggedBounded := hinv.flaggedBounded
      detonatedBounded := hinv.detonatedBounded
      numBombsEq := hinv.numBombsEq
      adjOk := hinv.adjOk
      revealedFlaggedDisjoint := hinv.revealedFlaggedDisjoint
      detonatedSubRevealed := hinv.detonatedSubRevealed
      detonatedSubMine := hinv.detonatedSubMine
      revealedMineSubDetonated := hinv.revealedMineSubDetonated
      strikesEq := hinv.strikesEq
      strikesLe := hinv.strikesLe
      wonTerminal := ?_
      wonAllSafeRevealed := ?_
      terminalReason := ?_ }
  · intro _; rfl
  · intro _; exact hsafe
  · intro _; exact Or.inl rfl

/-! ## Every accepted step preserves the invariant -/

theorem BoardInvariant.step {b : BoardState} (hinv : BoardInvariant b)
    (a : Action) : BoardInvariant (b.step a).1 := by
  rcases a with ⟨kind, cell⟩
  by_cases hguard : (b.isTerminal || decide (cell ≥ 64)) = true
  · simp only [BoardState.step, hguard, ↓reduceIte]
    exact hinv
  · have hguardF : (b.isTerminal || decide (cell ≥ 64)) = false := neq_true_false hguard
    have hcell : cell < 64 := by
      by_cases hlt : cell < 64
      · exact hlt
      · have hge : cell ≥ 64 := by omega
        have : (b.isTerminal || decide (cell ≥ 64)) = true := by simp [hge]
        rw [hguardF] at this
        cases this
    cases kind with
    | Flag =>
      simp only [BoardState.step, hguardF, Bool.false_eq_true, ↓reduceIte]
      by_cases hrev : b.revealedMask.testBit cell = true
      · simp only [hrev, ↓reduceIte]
        exact hinv
      · have hrevF : b.revealedMask.testBit cell = false := neq_true_false hrev
        simp only [hrev]
        exact hinv.toggleFlag hcell hrevF
    | Reveal =>
      simp only [BoardState.step, hguardF, Bool.false_eq_true, ↓reduceIte]
      by_cases hblocked : (b.revealedMask ||| b.flaggedMask).testBit cell = true
      · simp only [hblocked, ↓reduceIte]
        exact hinv
      · have hblockedF : (b.revealedMask ||| b.flaggedMask).testBit cell = false :=
          neq_true_false hblocked
        have hnotrev : b.revealedMask.testBit cell = false := by
          cases hr : b.revealedMask.testBit cell
          · rfl
          · exfalso
            apply hblocked
            rw [Nat.testBit_or, hr]
            simp
        have hnotflag : b.flaggedMask.testBit cell = false := by
          cases hf : b.flaggedMask.testBit cell
          · rfl
          · exfalso
            apply hblocked
            rw [Nat.testBit_or, hf]
            simp
        simp only [hblockedF, Bool.false_eq_true, ↓reduceIte]
        have h1 := hinv.firstRevealBoard (b := b) (cell := cell) hcell
        generalize hb1def : b.firstRevealBoard cell = b1 at *
        generalize hb2def : b1.bumpMoveCount = b2 at *
        obtain ⟨hinv1, hrev1, hflag1, hdet1, hstr1, hrules1, hnb1, hmc1, hterm1, hwon1⟩ := h1
        have hinv2 : BoardInvariant b2 := by
          rw [← hb2def]
          exact hinv1.bumpMoveCount
        have hrev2 : b2.revealedMask = b.revealedMask := by
          rw [← hb2def]
          simpa [BoardState.bumpMoveCount] using hrev1
        have hflag2 : b2.flaggedMask = b.flaggedMask := by
          rw [← hb2def]
          simpa [BoardState.bumpMoveCount] using hflag1
        have hnotrev2 : b2.revealedMask.testBit cell = false := by
          rw [hrev2]; exact hnotrev
        have hnotflag2 : b2.flaggedMask.testBit cell = false := by
          rw [hflag2]; exact hnotflag
        by_cases hmine2 : b2.mineMask.testBit cell = true
        · simp only [hmine2, ↓reduceIte]
          generalize hb3def : b2.detonateCell cell = b3 at *
          have hinv3 : BoardInvariant b3 := by
            rw [← hb3def]
            exact hinv2.detonateCell hcell hnotrev2 hnotflag2 hmine2
          by_cases hloss : b3.strikes ≥ b3.rules.maxStrikes
          · simp only [hloss, ↓reduceIte]
            exact hinv3.markLoss hloss
          · simp only [hloss, ↓reduceIte]
            exact hinv3
        · have hnotmine2 : b2.mineMask.testBit cell = false := neq_true_false hmine2
          simp only [hmine2]
          generalize hb3def : (revealWithCascade b2 cell).1 = b3 at *
          have hinv3 : BoardInvariant b3 := by
            rw [← hb3def]
            exact hinv2.revealCascade hcell hnotflag2 hnotmine2
          by_cases hwin :
              popcount64 (b3.revealedMask &&& (FULL64 ^^^ b3.mineMask)) ≥
                64 - b3.numBombs
          · simp only [hwin, ↓reduceIte]
            exact hinv3.markWin hwin
          · simp only [hwin, ↓reduceIte]
            exact hinv3

/-! ## Reachable states -/

/-- Every board reachable from a pinned mine-mask fixture or a completed seeded
placement, closed under `step`. -/
inductive BoardReachable : BoardState → Prop where
  | fromMineMask (mineMask : Nat) (rules : Rules) :
      BoardReachable (BoardState.fromMineMask mineMask rules)
  | fromSeededFuel (seed : UInt64) (numBombs fuel : Nat) (rules : Rules)
      (hpop : popcount64 (seedMaskFuel seed (clampBombs numBombs) fuel) =
        clampBombs numBombs) :
      BoardReachable (BoardState.newSeededFuel seed numBombs fuel rules)
  | step {b : BoardState} {a : Action} :
      BoardReachable b → BoardReachable (b.step a).1

theorem boardReachable_invariant {b : BoardState} (h : BoardReachable b) :
    BoardInvariant b := by
  induction h with
  | fromMineMask mineMask rules => exact BoardInvariant.fromMineMask mineMask rules
  | fromSeededFuel seed numBombs fuel rules hpop =>
      exact BoardInvariant.newSeededFuel seed numBombs fuel rules hpop
  | step _ ih => exact ih.step _

/-! ## Exact acceptance and rejection behavior -/

def FlagAccepted (b : BoardState) (cell : Nat) : Prop :=
  b.isTerminal = false ∧ cell < 64 ∧ b.revealedMask.testBit cell = false

def RevealAccepted (b : BoardState) (cell : Nat) : Prop :=
  b.isTerminal = false ∧ cell < 64 ∧
    (b.revealedMask ||| b.flaggedMask).testBit cell = false

theorem step_guard_true {b : BoardState} {kind : ActionType} {cell : Nat}
    (h : (b.isTerminal || decide (cell ≥ 64)) = true) :
    b.step ⟨kind, cell⟩ =
      (b, { validMove := false
            newlyRevealed := 0
            hitBomb := false
            terminal := b.isTerminal
            won := b.isWon }) := by
  simp [BoardState.step, h]

theorem step_terminal {b : BoardState} {kind : ActionType} {cell : Nat}
    (hterm : b.isTerminal = true) :
    b.step ⟨kind, cell⟩ =
      (b, { validMove := false
            newlyRevealed := 0
            hitBomb := false
            terminal := true
            won := b.isWon }) := by
  have h : (b.isTerminal || decide (cell ≥ 64)) = true := by simp [hterm]
  rw [step_guard_true h]
  simp [hterm]

theorem step_out_of_range {b : BoardState} {kind : ActionType} {cell : Nat}
    (hge : cell ≥ 64) :
    b.step ⟨kind, cell⟩ =
      (b, { validMove := false
            newlyRevealed := 0
            hitBomb := false
            terminal := b.isTerminal
            won := b.isWon }) := by
  have h : (b.isTerminal || decide (cell ≥ 64)) = true := by simp [hge]
  exact step_guard_true h

theorem step_out_of_range_nonterminal {b : BoardState} {kind : ActionType} {cell : Nat}
    (hterm : b.isTerminal = false) (hge : cell ≥ 64) :
    b.step ⟨kind, cell⟩ =
      (b, { validMove := false
            newlyRevealed := 0
            hitBomb := false
            terminal := false
            won := b.isWon }) := by
  have h : (b.isTerminal || decide (cell ≥ 64)) = true := by simp [hge]
  rw [step_guard_true h]
  simp [hterm]

theorem step_flag_rejected {b : BoardState} {cell : Nat}
    (hterm : b.isTerminal = false) (hcell : cell < 64)
    (hrev : b.revealedMask.testBit cell = true) :
    b.step ⟨.Flag, cell⟩ =
      (b, { validMove := false
            newlyRevealed := 0
            hitBomb := false
            terminal := false
            won := false }) := by
  have hguard : (b.isTerminal || decide (cell ≥ 64)) = false := by
    simp [hterm, show ¬ cell ≥ 64 by omega]
  simp [BoardState.step, hguard, hrev]

theorem step_flag_accepted {b : BoardState} {cell : Nat}
    (hterm : b.isTerminal = false) (hcell : cell < 64)
    (hrev : b.revealedMask.testBit cell = false) :
    b.step ⟨.Flag, cell⟩ =
      (b.toggleFlag cell,
        { validMove := true
          newlyRevealed := 0
          hitBomb := false
          terminal := false
          won := false }) := by
  have hguard : (b.isTerminal || decide (cell ≥ 64)) = false := by
    simp [hterm, show ¬ cell ≥ 64 by omega]
  simp [BoardState.step, hguard, hrev]

theorem step_reveal_rejected {b : BoardState} {cell : Nat}
    (hterm : b.isTerminal = false) (hcell : cell < 64)
    (hblocked : (b.revealedMask ||| b.flaggedMask).testBit cell = true) :
    b.step ⟨.Reveal, cell⟩ =
      (b, { validMove := false
            newlyRevealed := 0
            hitBomb := false
            terminal := false
            won := false }) := by
  have hguard : (b.isTerminal || decide (cell ≥ 64)) = false := by
    simp [hterm, show ¬ cell ≥ 64 by omega]
  simp [BoardState.step, hguard, hblocked]

theorem step_guard_false {b : BoardState} {cell : Nat}
    (hterm : b.isTerminal = false) (hcell : cell < 64) :
    (b.isTerminal || decide (cell ≥ 64)) = false := by
  simp [hterm, show ¬ cell ≥ 64 by omega]

theorem step_reveal_accepted_eq {b : BoardState} {cell : Nat}
    (hterm : b.isTerminal = false) (hcell : cell < 64)
    (hblocked : (b.revealedMask ||| b.flaggedMask).testBit cell = false) :
    b.step ⟨.Reveal, cell⟩ =
      let b2 := (b.firstRevealBoard cell).bumpMoveCount
      if b2.mineMask.testBit cell = true then
        let b3 := b2.detonateCell cell
        if b3.strikes ≥ b3.rules.maxStrikes then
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
        let b3 := (revealWithCascade b2 cell).1
        let newly := (revealWithCascade b2 cell).2
        if safeRevealedCount b3 ≥ 64 - b3.numBombs then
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
              won := b3.isWon }) := by
  have hguardF := step_guard_false (b := b) (cell := cell) hterm hcell
  simp [BoardState.step, hguardF, hblocked, safeRevealedCount]

theorem step_flag_valid_iff (b : BoardState) (cell : Nat) :
    (b.step ⟨.Flag, cell⟩).2.validMove = true ↔ FlagAccepted b cell := by
  by_cases hterm : b.isTerminal = true
  · rw [step_terminal hterm]
    simp [FlagAccepted, hterm]
  · have htermF : b.isTerminal = false := neq_true_false hterm
    by_cases hcell : cell < 64
    · by_cases hrev : b.revealedMask.testBit cell = true
      · rw [step_flag_rejected htermF hcell hrev]
        simp [FlagAccepted, htermF, hcell, hrev]
      · have hrevF : b.revealedMask.testBit cell = false := neq_true_false hrev
        rw [step_flag_accepted htermF hcell hrevF]
        simp [FlagAccepted, htermF, hcell, hrevF]
    · have hge : cell ≥ 64 := by omega
      rw [step_out_of_range_nonterminal htermF hge]
      simp [FlagAccepted, htermF, hcell]

theorem step_reveal_valid_iff (b : BoardState) (cell : Nat) :
    (b.step ⟨.Reveal, cell⟩).2.validMove = true ↔ RevealAccepted b cell := by
  by_cases hterm : b.isTerminal = true
  · rw [step_terminal hterm]
    simp [RevealAccepted, hterm]
  · have htermF : b.isTerminal = false := neq_true_false hterm
    by_cases hcell : cell < 64
    · by_cases hblocked : (b.revealedMask ||| b.flaggedMask).testBit cell = true
      · rw [step_reveal_rejected htermF hcell hblocked]
        simp [RevealAccepted, htermF, hcell, hblocked]
      · have hblockedF :
            (b.revealedMask ||| b.flaggedMask).testBit cell = false :=
          neq_true_false hblocked
        have hgeFalse : ¬ cell ≥ 64 := by omega
        simp only [BoardState.step, htermF, hgeFalse, decide_false, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, hcell, hblockedF, RevealAccepted, and_self]
        split <;> split <;> simp
    · have hge : cell ≥ 64 := by omega
      rw [step_out_of_range_nonterminal htermF hge]
      simp [RevealAccepted, htermF, hcell]

/-! ## Action mask correctness -/

theorem float_zero_ne_one : (0.0 : Float) ≠ 1.0 := by decide

theorem actionMaskAt_terminal {b : BoardState} {cell : Nat}
    (hterm : b.isTerminal = true) : actionMaskAt b cell = 0.0 := by
  simp [actionMaskAt, hterm]

theorem actionMaskAt_eq_one_iff (b : BoardState) (cell : Nat) :
    actionMaskAt b cell = 1.0 ↔ RevealAccepted b cell := by
  unfold actionMaskAt RevealAccepted
  by_cases hterm : b.isTerminal = true
  · simp [hterm, float_zero_ne_one]
  · have htermF : b.isTerminal = false := neq_true_false hterm
    by_cases hcell : cell < 64
    · by_cases hblocked : (b.revealedMask ||| b.flaggedMask).testBit cell = true
      · simp [htermF, hcell, hblocked, float_zero_ne_one]
      · have hblockedF :
            (b.revealedMask ||| b.flaggedMask).testBit cell = false :=
          neq_true_false hblocked
        simp [htermF, hcell, hblockedF]
    · simp [htermF, hcell, float_zero_ne_one]

theorem actionMaskAt_one_iff_step_valid (b : BoardState) (cell : Nat) :
    actionMaskAt b cell = 1.0 ↔
      (b.step ⟨.Reveal, cell⟩).2.validMove = true := by
  rw [actionMaskAt_eq_one_iff, step_reveal_valid_iff]

theorem actionMaskAt_one_iff_flag_not_applicable (b : BoardState) (cell : Nat) :
    actionMaskAt b cell = 1.0 ↔ RevealAccepted b cell :=
  actionMaskAt_eq_one_iff b cell

/-! ## Observation consistency -/

theorem observationAt_detonated {b : BoardState} {cell : Nat}
    (h : b.detonatedMask.testBit cell = true) :
    observationAt b cell = -2.0 := by
  simp [observationAt, h]

theorem observationAt_flagged {b : BoardState} {cell : Nat}
    (hd : b.detonatedMask.testBit cell = false)
    (hf : b.flaggedMask.testBit cell = true) :
    observationAt b cell = -0.5 := by
  simp [observationAt, hd, hf]

theorem observationAt_hidden {b : BoardState} {cell : Nat}
    (hd : b.detonatedMask.testBit cell = false)
    (hf : b.flaggedMask.testBit cell = false)
    (hr : b.revealedMask.testBit cell = false) :
    observationAt b cell = -1.0 := by
  simp [observationAt, hd, hf, hr]

theorem observationAt_exposed {b : BoardState} {cell : Nat}
    (hd : b.detonatedMask.testBit cell = false)
    (hf : b.flaggedMask.testBit cell = false)
    (hr : b.revealedMask.testBit cell = true) :
    observationAt b cell = (adjAt b.adjCounts cell).toFloat / 10.0 := by
  simp [observationAt, hd, hf, hr]

theorem observationAt_classification (b : BoardState) (cell : Nat) :
    (b.detonatedMask.testBit cell = true ∧ observationAt b cell = -2.0) ∨
    (b.detonatedMask.testBit cell = false ∧ b.flaggedMask.testBit cell = true ∧
      observationAt b cell = -0.5) ∨
    (b.detonatedMask.testBit cell = false ∧ b.flaggedMask.testBit cell = false ∧
      b.revealedMask.testBit cell = false ∧ observationAt b cell = -1.0) ∨
    (b.detonatedMask.testBit cell = false ∧ b.flaggedMask.testBit cell = false ∧
      b.revealedMask.testBit cell = true ∧
      observationAt b cell = (adjAt b.adjCounts cell).toFloat / 10.0) := by
  cases hd : b.detonatedMask.testBit cell
  · cases hf : b.flaggedMask.testBit cell
    · cases hr : b.revealedMask.testBit cell
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
          observationAt_hidden hd hf hr⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl,
          observationAt_exposed hd hf hr⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl, observationAt_flagged hd hf⟩)
  · exact Or.inl ⟨rfl, observationAt_detonated hd⟩

theorem actionMask_one_implies_observation_hidden {b : BoardState}
    (hinv : BoardInvariant b) {cell : Nat}
    (hmask : actionMaskAt b cell = 1.0) :
    observationAt b cell = -1.0 := by
  have hacc := (actionMaskAt_eq_one_iff b cell).mp hmask
  rcases hacc with ⟨hterm, hcell, hblocked⟩
  have hnotrev : b.revealedMask.testBit cell = false := by
    cases hr : b.revealedMask.testBit cell
    · rfl
    · exfalso
      have htrue : (b.revealedMask ||| b.flaggedMask).testBit cell = true := by
        rw [Nat.testBit_or, hr]
        simp
      rw [hblocked] at htrue
      cases htrue
  have hnotflag : b.flaggedMask.testBit cell = false := by
    cases hf : b.flaggedMask.testBit cell
    · rfl
    · exfalso
      have htrue : (b.revealedMask ||| b.flaggedMask).testBit cell = true := by
        rw [Nat.testBit_or, hf]
        simp
      rw [hblocked] at htrue
      cases htrue
  have hnotdet : b.detonatedMask.testBit cell = false := by
    cases hdet : b.detonatedMask.testBit cell
    · rfl
    · exfalso
      have hrev := hinv.detonatedSubRevealed cell hcell hdet
      rw [hnotrev] at hrev
      cases hrev
  exact observationAt_hidden hnotdet hnotflag hnotrev

theorem flagged_observation {b : BoardState} (hinv : BoardInvariant b)
    {cell : Nat} (hcell : cell < 64)
    (hflag : b.flaggedMask.testBit cell = true) :
    observationAt b cell = -0.5 := by
  have hnotrev : b.revealedMask.testBit cell = false := by
    cases hr : b.revealedMask.testBit cell
    · rfl
    · exfalso
      exact hinv.revealedFlaggedDisjoint cell hcell ⟨hr, hflag⟩
  have hnotdet : b.detonatedMask.testBit cell = false := by
    cases hdet : b.detonatedMask.testBit cell
    · rfl
    · exfalso
      have hrev := hinv.detonatedSubRevealed cell hcell hdet
      rw [hnotrev] at hrev
      cases hrev
  exact observationAt_flagged hnotdet hflag

/-! ## Corollaries for reachable states -/

theorem step_terminal_absorbing {b : BoardState} {a : Action}
    (hterm : b.isTerminal = true) :
    (b.step a).1 = b ∧
    (b.step a).2.validMove = false ∧
    (b.step a).2.terminal = true ∧
    (b.step a).2.won = b.isWon := by
  rcases a with ⟨kind, cell⟩
  rw [step_terminal (b := b) (kind := kind) (cell := cell) hterm]
  simp

theorem reachable_masks_bounded {b : BoardState} (h : BoardReachable b) :
    b.mineMask < 2 ^ 64 ∧ b.revealedMask < 2 ^ 64 ∧
    b.flaggedMask < 2 ^ 64 ∧ b.detonatedMask < 2 ^ 64 := by
  have hinv := boardReachable_invariant h
  exact ⟨hinv.mineBounded, hinv.revealedBounded,
    hinv.flaggedBounded, hinv.detonatedBounded⟩

theorem reachable_numBombs_eq {b : BoardState} (h : BoardReachable b) :
    b.numBombs = popcount64 b.mineMask :=
  (boardReachable_invariant h).numBombsEq

theorem reachable_numBombs_le {b : BoardState} (h : BoardReachable b) :
    b.numBombs ≤ 64 :=
  (boardReachable_invariant h).numBombsLe

theorem reachable_strikes_le {b : BoardState} (h : BoardReachable b) :
    b.strikes ≤ 64 :=
  (boardReachable_invariant h).strikesLe

theorem reachable_revealed_flagged_disjoint {b : BoardState} (h : BoardReachable b)
    {i : Nat} (hi : i < 64) :
    ¬ (b.revealedMask.testBit i = true ∧ b.flaggedMask.testBit i = true) :=
  (boardReachable_invariant h).revealedFlaggedDisjoint i hi

theorem reachable_won_all_safe_revealed {b : BoardState} (h : BoardReachable b)
    (hwon : b.isWon = true) {i : Nat} (hi : i < 64)
    (hmine : b.mineMask.testBit i = false) :
    b.revealedMask.testBit i = true :=
  (boardReachable_invariant h).wonAllSafeRevealed hwon i hi hmine

theorem reachable_terminal_reason {b : BoardState} (h : BoardReachable b)
    (hterm : b.isTerminal = true) :
    b.isWon = true ∨ b.strikes ≥ b.rules.maxStrikes :=
  (boardReachable_invariant h).terminalReason hterm

theorem reachable_terminal_step_absorbing {b : BoardState} (h : BoardReachable b)
    {a : Action} (hterm : b.isTerminal = true) :
    BoardReachable (b.step a).1 ∧ (b.step a).1 = b ∧ (b.step a).2.validMove = false := by
  have habs := step_terminal_absorbing (b := b) (a := a) hterm
  refine ⟨?_, habs.1, habs.2.1⟩
  rw [habs.1]
  exact h
