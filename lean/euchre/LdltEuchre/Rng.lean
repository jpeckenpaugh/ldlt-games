import LdltEuchre.Types

/-!
# SplitMix64 and descending Fisher-Yates shuffle

Mirrors `crates/ldlt-rng/src/lib.rs` and `crates/ldlt-cards/src/deck.rs`.
`nextBounded` uses the same rejection sampling on the raw 64-bit draw; its
rejection loop is modeled as a `partial` definition because termination is
probabilistic rather than structural. Golden seeds and permutation outputs are
checked in conformance and in `LdltEuchre.Invariants`.
-/

namespace LdltEuchre

structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace SplitMix64

def gamma : UInt64 := 0x9E3779B97F4A7C15
def mulA : UInt64 := 0xBF58476D1CE4E5B9
def mulB : UInt64 := 0x94D049BB133111EB

def new (seed : UInt64) : SplitMix64 := { state := seed }

def fromState (state : UInt64) : SplitMix64 := { state := state }

def nextU64 (s : SplitMix64) : UInt64 × SplitMix64 :=
  let state := s.state + gamma
  let z0 := state
  let z1 := (z0 ^^^ (z0 >>> 30)) * mulA
  let z2 := (z1 ^^^ (z1 >>> 27)) * mulB
  (z2 ^^^ (z2 >>> 31), { state := state })

partial def nextBoundedLoop (s : SplitMix64) (bound threshold : Nat) :
    Nat × SplitMix64 :=
  let (value, s') := s.nextU64
  if value.toNat >= threshold then
    (value.toNat % bound, s')
  else
    nextBoundedLoop s' bound threshold

/-- Unbiased bounded draw matching Rust `SplitMix64::next_bounded`.
`bound = 0` is outside the model (Rust panics); `bound = 1` consumes no draw. -/
def nextBounded (s : SplitMix64) (bound : Nat) : Nat × SplitMix64 :=
  if bound ≤ 1 then
    (0, s)
  else
    let threshold := (2 ^ 64) % bound
    nextBoundedLoop s bound threshold

end SplitMix64

/-- Swap positions `i` and `j` in a list, leaving all other slots unchanged. -/
def swapList (xs : List Card) (i j : Nat) : List Card :=
  (List.range xs.length).map (fun k =>
    if k = i then xs.getD j defaultCard
    else if k = j then xs.getD i defaultCard
    else xs.getD k defaultCard)

theorem swapList_length (xs : List Card) (i j : Nat) :
    (swapList xs i j).length = xs.length := by
  simp [swapList]

/-- Descending Fisher-Yates on a 24-card list: indices `23` down to `1`. -/
def shuffleDesc : Nat → List Card → SplitMix64 → List Card × SplitMix64
  | 0, xs, rng => (xs, rng)
  | i + 1, xs, rng =>
      let bound := i + 2
      let (draw, rng') := rng.nextBounded bound
      let j := draw % bound
      shuffleDesc i (swapList xs (i + 1) j) rng'

/-- The exact 24-card permutation for `seed` (`Deck::euchre` shuffled in place). -/
def shuffledPermutationList (seed : UInt64) : List Card :=
  (shuffleDesc 23 euchreDeck (SplitMix64.new seed)).1

def shuffledPermutation (seed : UInt64) : Permutation :=
  permutationFromList (shuffledPermutationList seed)

end LdltEuchre
