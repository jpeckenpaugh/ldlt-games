import Std
import LdltRng

/-!
# Rust/Lean conformance oracle for `ldlt-rng`

Emits a deterministic line-oriented report covering golden `next_u64` streams,
seed/state round-trips, skip semantics, bounded golden sequences (including
bound 1, powers of two, odd/composite bounds, large bounds, and rejection
cases), threshold/no-bias invariants, and a bounded sweep.  The standalone
Rust program in `rust_conformance/` drives the actual `ldlt-rng` crate and
emits the exact same report; `check_conformance.sh` diffs them byte for byte.
-/

open LdltRng

namespace RngConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Fixed-width 16-digit lowercase hexadecimal rendering of a `UInt64`. -/
def hexU64 (x : UInt64) : String :=
  let rec go (n : Nat) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => go (n / 16) k (hexDigitLower (n % 16) :: acc)
  String.ofList (go x.toNat 16 [])

def boundedFuel : Nat := 256

def nextU64Seeds : List UInt64 :=
  [0, 1, 42, 0xDEADBEEFCAFEBABE, 0xFFFFFFFFFFFFFFFF]

def nextU64LinesForSeed (seed : UInt64) : List String :=
  let rec go (rng : SplitMix64) (i : Nat) (remaining : Nat) : List String :=
    match remaining with
    | 0 => []
    | r + 1 =>
        let (rng', out) := rng.nextU64
        let line :=
          s!"next_u64 seed={hexU64 seed} i={i} out={hexU64 out} state={hexU64 rng'.state}"
        line :: go rng' (i + 1) r
  go (SplitMix64.new seed) 0 5

def stateRoundtripSeeds : List UInt64 :=
  [0, 42, 0xDEADBEEFCAFEBABE]

def stateRoundtripLinesForSeed (seed : UInt64) : List String :=
  let rec draw (rng : SplitMix64) (remaining : Nat) : SplitMix64 :=
    match remaining with
    | 0 => rng
    | r + 1 => draw (rng.nextU64.1) r
  let drawn := draw (SplitMix64.new seed) 3
  let saved := drawn.state
  let restored := SplitMix64.fromState saved
  let directNext := drawn.nextU64
  let restoredNext := restored.nextU64
  let fresh := SplitMix64.new seed
  let fromRng := SplitMix64.fromState seed
  let resetBase := restored.setState 0
  let resetNext := resetBase.nextU64
  [s!"state_roundtrip seed={hexU64 seed} new={hexU64 fresh.state} from_state={hexU64 fromRng.state} eq={boolStr (fresh.state == fromRng.state)} saved={hexU64 saved} restored={hexU64 restored.state} next_direct={hexU64 directNext.2} next_restored={hexU64 restoredNext.2} next_eq={boolStr ((directNext.1.state == restoredNext.1.state) && (directNext.2 == restoredNext.2))} reset_next={hexU64 resetNext.2} reset_state={hexU64 resetNext.1.state} original_state={hexU64 drawn.state}"]

def drawSteps (rng : SplitMix64) : Nat → SplitMix64
  | 0 => rng
  | n + 1 => drawSteps (rng.nextU64.1) n

def skipSteps : List UInt64 :=
  [0, 1, 2, 3, 5, 17]

def skipLinesForSeed (seed : UInt64) : List String :=
  skipSteps.map (fun steps =>
    let base := SplitMix64.new seed
    let skipped := base.skip steps
    let skipNext := skipped.nextU64
    let directNext := (drawSteps base steps.toNat).nextU64
    let equal := (skipNext.1.state == directNext.1.state) && (skipNext.2 == directNext.2)
    s!"skip seed={hexU64 seed} steps={hexU64 steps} state={hexU64 skipped.state} out={hexU64 skipNext.2} next_state={hexU64 skipNext.1.state} match={boolStr equal}")

def skipComposeCases : List (UInt64 × UInt64) :=
  [(0, 0), (0, 3), (1, 2), (3, 5), (17, 1),
   (0xFFFFFFFFFFFFFFFF, 1), (0xFFFFFFFFFFFFFFFE, 3)]

def skipComposeLinesForSeed (seed : UInt64) : List String :=
  skipComposeCases.map (fun (a, b) =>
    let base := SplitMix64.new seed
    let progressed := (base.skip a).skip b
    let summed := base.skip (a + b)
    s!"skip_compose seed={hexU64 seed} a={hexU64 a} b={hexU64 b} state={hexU64 progressed.state} equal={boolStr (progressed.state == summed.state)}")

def boundedSeeds : List UInt64 :=
  [0, 42, 0xDEADBEEF, 0x123456789ABCDEF0, 0xFFFFFFFFFFFFFFFF]

def reproLine : String :=
  let seed : UInt64 := 0xDEADBEEF
  let bound : UInt64 := 37
  let rec go (a b : SplitMix64) (remaining : Nat) (ok : Bool) : Bool × SplitMix64 :=
    match remaining with
    | 0 => (ok, a)
    | n + 1 =>
        match a.nextBounded bound boundedFuel, b.nextBounded bound boundedFuel with
        | some (a', va), some (b', vb) =>
            let stepOk := (a'.state == b'.state) && (va == vb)
            go a' b' n (ok && stepOk)
        | _, _ => (false, a)
  let (ok, final) := go (SplitMix64.new seed) (SplitMix64.new seed) 8 true
  s!"repro seed={hexU64 seed} bound={hexU64 bound} calls=8 equal={boolStr ok} state={hexU64 final.state}"

def boundedSpecs : List (UInt64 × UInt64 × Nat) :=
  [(0, 6, 10),
   (42, 52, 8),
   (7, 2, 10),
   (1, 1, 5),
   (0, 3, 8),
   (0, 4, 8),
   (0, 5, 8),
   (0, 7, 8),
   (0, 8, 8),
   (0, 9, 8),
   (0, 16, 8),
   (0, 37, 8),
   (0, 64, 8),
   (0, 1000, 8),
   (0, 4294967296, 8),
   (0, 9223372036854775808, 8),
   (0, 18446744073709551615, 8),
   (0x123456789ABCDEF0, 6, 8),
   (3, 9223372036854775809, 4),
   (14, 9223372036854775809, 2),
   (47, 9223372036854775809, 2)]

def boundedLinesForSpec (spec : UInt64 × UInt64 × Nat) : List String :=
  let (seed, bound, count) := spec
  let rec go (i : Nat) (rng : SplitMix64) (remaining : Nat) : List String :=
    match remaining with
    | 0 => []
    | n + 1 =>
        match rng.nextBounded bound boundedFuel with
        | none =>
            [s!"bounded seed={hexU64 seed} bound={hexU64 bound} i={i} error=exhausted"]
        | some (rng', out) =>
            let line :=
              s!"bounded seed={hexU64 seed} bound={hexU64 bound} i={i} out={hexU64 out} state={hexU64 rng'.state}"
            line :: go (i + 1) rng' n
  go 0 (SplitMix64.new seed) count

def boundZeroLine : String :=
  let result := (SplitMix64.new 0).nextBounded 0 16
  let label :=
    match result with
    | none => "panic"
    | some _ => "unexpected"
  s!"bound_zero result={label}"

def biasBounds : List UInt64 :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 37, 52, 64, 1000,
   4294967296, 9223372036854775808, 9223372036854775809,
   18446744073709551615]

def biasLinesForBound (bound : UInt64) : List String :=
  let th := SplitMix64.threshold bound
  let accepted := 2 ^ 64 - th.toNat
  let divisible := accepted % bound.toNat == 0
  [s!"bias bound={hexU64 bound} threshold={hexU64 th} threshold_lt_bound={boolStr (th < bound)} accepted_mod_zero={boolStr divisible}"]

def drawsUntilState (seed target : UInt64) (maxDraws : Nat) : Nat :=
  let rec go (rng : SplitMix64) (n : Nat) (remaining : Nat) : Nat :=
    match remaining with
    | 0 => 0
    | r + 1 =>
        let (rng', _) := rng.nextU64
        if rng'.state == target then n + 1 else go rng' (n + 1) r
  go (SplitMix64.new seed) 0 maxDraws

def rejectionCases : List (UInt64 × UInt64) :=
  [(3, 9223372036854775809),
   (14, 9223372036854775809),
   (47, 9223372036854775809),
   (20, 9223372036854775809)]

def rejectionLinesForCase (case : UInt64 × UInt64) : List String :=
  let (seed, bound) := case
  let base := SplitMix64.new seed
  let firstDraw := base.nextU64.2
  let th := SplitMix64.threshold bound
  match base.nextBounded bound boundedFuel with
  | none =>
      [s!"reject seed={hexU64 seed} bound={hexU64 bound} error=exhausted"]
  | some (rng', out) =>
      let draws := drawsUntilState seed rng'.state 64
      [s!"reject seed={hexU64 seed} bound={hexU64 bound} threshold={hexU64 th} first_draw={hexU64 firstDraw} first_rejected={boolStr (firstDraw < th)} out={hexU64 out} state={hexU64 rng'.state} draws={draws}"]

def fnvMix (h x : UInt64) : UInt64 :=
  (h ^^^ x) * 0x100000001B3

def sweepDraws (bound : UInt64) (fuel count : Nat) (rng : SplitMix64)
    (inRange seenZero seenMax : Bool) (digest : UInt64) :
    SplitMix64 × Bool × Bool × Bool × UInt64 :=
  match count with
  | 0 => (rng, inRange, seenZero, seenMax, digest)
  | n + 1 =>
      match rng.nextBounded bound fuel with
      | none => (rng, false, seenZero, seenMax, digest)
      | some (rng', out) =>
          let ok := out < bound
          let z := seenZero || (out == 0)
          let m := seenMax || (out == bound - 1)
          sweepDraws bound fuel n rng' (inRange && ok) z m (fnvMix digest out)

def sweepBounds (bounds : List UInt64) (rng : SplitMix64)
    (inRange seenZero seenMax : Bool) (digest : UInt64) :
    SplitMix64 × Bool × Bool × Bool × UInt64 :=
  match bounds with
  | [] => (rng, inRange, seenZero, seenMax, digest)
  | b :: rest =>
      let (rng', ir, sz, sm, dg) := sweepDraws b boundedFuel 32 rng inRange seenZero seenMax digest
      sweepBounds rest rng' ir sz sm dg

def sweepLine : String :=
  let seed : UInt64 := 0x123456789ABCDEF0
  let bounds : List UInt64 := (List.range 63).map (fun i => UInt64.ofNat (i + 2))
  let (final, inRange, seenZero, seenMax, digest) :=
    sweepBounds bounds (SplitMix64.new seed) true false false 0xCBF29CE484222325
  s!"sweep seed={hexU64 seed} bounds=2..64 calls=2016 in_range={boolStr inRange} seen_zero={boolStr seenZero} seen_max={boolStr seenMax} digest={hexU64 digest} state={hexU64 final.state}"

def buildReport : List String :=
  let header := ["ldlt-rng conformance report v1"]
  let constants :=
    [s!"constants gamma={hexU64 GAMMA} mul_a={hexU64 MUL_A} mul_b={hexU64 MUL_B}"]
  let nextLines := nextU64Seeds.flatMap nextU64LinesForSeed
  let roundtripLines := stateRoundtripSeeds.flatMap stateRoundtripLinesForSeed
  let skipLines := boundedSeeds.flatMap skipLinesForSeed
  let composeLines := [0, 42, 0xDEADBEEFCAFEBABE].flatMap skipComposeLinesForSeed
  let boundedLines := boundedSpecs.flatMap boundedLinesForSpec
  let biasLines := biasBounds.flatMap biasLinesForBound
  let rejectLines := rejectionCases.flatMap rejectionLinesForCase
  header ++ constants ++ nextLines ++ roundtripLines ++ [reproLine] ++
    skipLines ++ composeLines ++ boundedLines ++ [boundZeroLine] ++
    biasLines ++ rejectLines ++ [sweepLine]

end RngConformance

def main : IO Unit := do
  for line in RngConformance.buildReport do
    IO.println line
