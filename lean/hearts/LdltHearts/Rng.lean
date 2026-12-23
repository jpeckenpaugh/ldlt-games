import Std
import LdltHearts.Basic

/-!
# SplitMix64 and descending Fisher-Yates shuffle

Mirrors `ldlt-rng::SplitMix64` and `ldlt_cards::Deck::shuffle` with exact
64-bit wrapping arithmetic. `nextBounded` uses a 1000-draw fuel cap for the
rejection loop; every bound used by Hearts (2..=52) accepts almost
immediately, and the conformance corpus exercises seeds 0, 9, 11, and 42.
-/

namespace LdltHearts

def SPLITMIX_GAMMA : UInt64 := 0x9E3779B97F4A7C15
def SPLITMIX_MUL_A : UInt64 := 0xBF58476D1CE4E5B9
def SPLITMIX_MUL_B : UInt64 := 0x94D049BB133111EB

structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, BEq, Repr, Inhabited

namespace SplitMix64

def new (seed : UInt64) : SplitMix64 := { state := seed }

def nextU64 (rng : SplitMix64) : UInt64 × SplitMix64 :=
  let s1 := rng.state + SPLITMIX_GAMMA
  let z := s1
  let z := (z ^^^ (z >>> 30)) * SPLITMIX_MUL_A
  let z := (z ^^^ (z >>> 27)) * SPLITMIX_MUL_B
  let out := z ^^^ (z >>> 31)
  (out, { state := s1 })

def nextBoundedAux (bound threshold : UInt64) : Nat → SplitMix64 → UInt64 × SplitMix64
  | 0, rng => (0, rng)
  | fuel + 1, rng =>
      let (value, rng') := rng.nextU64
      if value ≥ threshold then (value % bound, rng')
      else nextBoundedAux bound threshold fuel rng'

/-- Fueled mirror of `SplitMix64::next_bounded` for `bound > 1`. -/
def nextBounded (bound : UInt64) (rng : SplitMix64) : UInt64 × SplitMix64 :=
  if bound = 0 then (0, rng)
  else if bound = 1 then (0, rng)
  else
    let threshold := (0 - bound) % bound
    nextBoundedAux bound threshold 1000 rng

end SplitMix64

def standardDeck : List Card := List.finRange 52

def shuffleAux (i : Nat) (arr : Array Card) (rng : SplitMix64) : Array Card × SplitMix64 :=
  match i with
  | 0 => (arr, rng)
  | i' + 1 =>
      let (drawn, rng') := rng.nextBounded (UInt64.ofNat (i' + 2))
      let j := drawn.toNat
      let arr' := arr.swapIfInBounds (i' + 1) j
      shuffleAux i' arr' rng'

/-- Deterministic 52-card deal order for `seed`, matching `shuffled_permutation`. -/
def shuffledPermutation (seed : Nat) : List Card :=
  let rng := SplitMix64.new (UInt64.ofNat seed)
  let arr := (standardDeck).toArray
  (shuffleAux 51 arr rng).1.toList

/-- Compatibility alias used by conformance code. -/
def shuffled_permutation (seed : Nat) : List Card := shuffledPermutation seed

end LdltHearts
