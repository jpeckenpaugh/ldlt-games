import Std

/-!
# SplitMix64 and descending Fisher-Yates shuffle

This module models `ldlt-rng`'s `SplitMix64` and `ldlt-cards`'s
`Deck::shuffle` with exact 64-bit wrapping arithmetic expressed over `Nat`.
`nextBounded` uses a 1000-draw fuel cap for the rejection loop; for bounds
`2..=52` a rejection occurs with probability below `52 / 2^64`, and the
conformance corpus exercises the ordinary one-draw path. Concrete golden
vectors are checked at the end of the module.
-/

namespace LdltSolitaire

def splitMixGamma : Nat := 0x9E3779B97F4A7C15

def splitMixMulA : Nat := 0xBF58476D1CE4E5B9

def splitMixMulB : Nat := 0x94D049BB133111EB

/-- One SplitMix64 step returning `(newState, output)`. -/
def splitMixNext (state : Nat) : Nat × Nat :=
  let s := (state + splitMixGamma) % 2^64
  let z1 := ((s ^^^ (s >>> 30)) * splitMixMulA) % 2^64
  let z2 := ((z1 ^^^ (z1 >>> 27)) * splitMixMulB) % 2^64
  let out := z2 ^^^ (z2 >>> 31)
  (s, out)

/-- Rejection-sampling bounded draw with fuel. Returns `(newState, value < bound)`. -/
def nextBoundedAux (bound : Nat) : Nat → Nat → Nat × Nat
  | 0, state => (state, 0)
  | fuel + 1, state =>
      let next := splitMixNext state
      let value := next.2
      if value >= (2^64) % bound then (next.1, value % bound)
      else nextBoundedAux bound fuel next.1

/-- Bounded sample matching `SplitMix64::next_bounded` for positive bounds. -/
def nextBounded (bound : Nat) (state : Nat) : Nat × Nat :=
  if bound <= 1 then (state, 0)
  else nextBoundedAux bound 1000 state

/-- Swap two positions when both are in bounds; otherwise return the list. -/
def swapAt? {α : Type} (list : List α) (i j : Nat) : List α :=
  match list[i]?, list[j]? with
  | some a, some b => (list.set i b).set j a
  | _, _ => list

/-- Descending Fisher-Yates loop: swap index `i+1` with a bounded partner. -/
def shuffleFrom : Nat → List Card → Nat → List Card × Nat
  | 0, cards, state => (cards, state)
  | i + 1, cards, state =>
      let drawn := nextBounded (i + 2) state
      let partner := drawn.2
      shuffleFrom i (swapAt? cards (i + 1) partner) drawn.1

/-- Shuffle a list of cards using the exact `ldlt-cards` loop. -/
def shuffleCards (cards : List Card) (seed : Nat) : List Card × Nat :=
  shuffleFrom (cards.length - 1) cards seed

theorem nextBoundedAux_value_lt (bound : Nat) (hbound : 0 < bound) :
    ∀ (fuel state : Nat), (nextBoundedAux bound fuel state).2 < bound
  | 0, _ => by
      simp [nextBoundedAux]
      exact hbound
  | fuel + 1, state => by
      unfold nextBoundedAux
      dsimp only
      split
      · exact Nat.mod_lt _ hbound
      · exact nextBoundedAux_value_lt bound hbound fuel _

theorem nextBounded_value_lt (bound : Nat) (hbound : 0 < bound) (state : Nat) :
    (nextBounded bound state).2 < bound := by
  unfold nextBounded
  split
  · rename_i h
    have : bound = 1 := by omega
    subst this
    simp
  · exact nextBoundedAux_value_lt bound hbound 1000 state

/-- Golden SplitMix64 outputs from the `ldlt-rng` tests. -/
theorem splitMix_seed_zero_golden :
    (splitMixNext 0).2 = 0xE220A8397B1DCDAF ∧
    (splitMixNext (splitMixNext 0).1).2 = 0x6E789E6AA1B965F4 := by
  decide

theorem splitMix_seed_zero_five_golden :
    let s0 := 0
    let s1 := (splitMixNext s0).1
    let s2 := (splitMixNext s1).1
    let s3 := (splitMixNext s2).1
    let s4 := (splitMixNext s3).1
    let s5 := (splitMixNext s4).1
    (splitMixNext s0).2 = 0xE220A8397B1DCDAF ∧
    (splitMixNext s1).2 = 0x6E789E6AA1B965F4 ∧
    (splitMixNext s2).2 = 0x06C45D188009454F ∧
    (splitMixNext s3).2 = 0xF88BB8A8724C81EC ∧
    (splitMixNext s4).2 = 0x1B39896A51A8749B ∧
    s5 = 0x1715609F7C746C69 := by
  decide

theorem nextBounded_seed_zero_six_golden :
    let r0 := nextBounded 6 0
    let r1 := nextBounded 6 r0.1
    let r2 := nextBounded 6 r1.1
    let r3 := nextBounded 6 r2.1
    let r4 := nextBounded 6 r3.1
    let r5 := nextBounded 6 r4.1
    let r6 := nextBounded 6 r5.1
    let r7 := nextBounded 6 r6.1
    let r8 := nextBounded 6 r7.1
    let r9 := nextBounded 6 r8.1
    r0.2 = 1 ∧ r1.2 = 0 ∧ r2.2 = 1 ∧ r3.2 = 4 ∧ r4.2 = 1 ∧
    r5.2 = 0 ∧ r6.2 = 5 ∧ r7.2 = 2 ∧ r8.2 = 5 ∧ r9.2 = 2 ∧
    r9.1 = 0x2E2AC13EF8E8D8D2 := by
  decide

theorem nextBounded_seed_42_fiftytwo_golden :
    let r0 := nextBounded 52 42
    let r1 := nextBounded 52 r0.1
    let r2 := nextBounded 52 r1.1
    let r3 := nextBounded 52 r2.1
    let r4 := nextBounded 52 r3.1
    let r5 := nextBounded 52 r4.1
    let r6 := nextBounded 52 r5.1
    let r7 := nextBounded 52 r6.1
    r0.2 = 9 ∧ r1.2 = 27 ∧ r2.2 = 10 ∧ r3.2 = 16 ∧
    r4.2 = 46 ∧ r5.2 = 46 ∧ r6.2 = 49 ∧ r7.2 = 12 ∧
    r7.1 = 0xF1BBCDCBFA53E0D2 := by
  decide

end LdltSolitaire
