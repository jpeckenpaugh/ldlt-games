import LdltColorCube.Notation

/-!
# Deterministic SplitMix64, seeded states, scrambles, observations, and masks

Mirrors `crates/ldlt-color-cube/src/{rng,scramble,lib}.rs` (D006/D014/D015).
The 36-draw `from_seed` contract, pruned random-walk `from_scramble`, canonical
action mask, default action mask, and 324-slot one-hot observation are modeled
as pure functions.  The crate's unbounded rejection loops are represented with
explicit fuel; conformance covers the exact stream behavior on the tested
seed/turn corpus, and the proofs state properties conditional on the bounded
search returning a result.
-/

namespace LdltColorCube

def MAX_SCRAMBLE_LEN : Nat := 32
def MAX_WALK_ATTEMPTS : Nat := 1024
def MAX_FINAL_REDRAWS : Nat := 64
def NEXT_ACCEPT_FUEL : Nat := 1000000

structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

def SplitMix64.new (seed : UInt64) : SplitMix64 := { state := seed }

def SplitMix64.nextU64 (s : SplitMix64) : UInt64 × SplitMix64 :=
  let state := s.state + 0x9E3779B97F4A7C15
  let z0 := state
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  (z2 ^^^ (z2 >>> 31), { state := state })

def SplitMix64.nextBoundedNat (s : SplitMix64) (bound : Nat) (hb : 0 < bound) :
    { n : Nat // n < bound } × SplitMix64 :=
  let (v, s') := s.nextU64
  have h : v.toNat % bound < bound := Nat.mod_lt _ hb
  (⟨v.toNat % bound, h⟩, s')

theorem SplitMix64.nextU64_deterministic (s : SplitMix64) :
    (s.nextU64).1 = (s.nextU64).1 ∧ (s.nextU64).2 = (s.nextU64).2 :=
  ⟨rfl, rfl⟩

/-- Swap the outputs of `f` at positions `i` and `j`. -/
def swapFin {n : Nat} (f : Fin n → Fin n) (i j : Fin n) : Fin n → Fin n :=
  fun k => if k = i then f j else if k = j then f i else f k

def swapIdx {n : Nat} (i j : Fin n) (k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

theorem swapIdx_involutive {n : Nat} (i j : Fin n) (k : Fin n) :
    swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases hki : k = i
  · subst k
    by_cases hij : i = j
    · subst j; simp
    · simp
  · by_cases hkj : k = j
    · subst k
      simp [hki]
    · simp [hki, hkj]

theorem swapFin_eq_comp {n : Nat} (f : Fin n → Fin n) (i j : Fin n) :
    swapFin f i j = fun k => f (swapIdx i j k) := by
  funext k
  unfold swapFin swapIdx
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

theorem injective_of_isPerm {n : Nat} {f : Fin n → Fin n} (h : IsPerm f) :
    Function.Injective f := by
  intro a b hab
  have hnd : ((List.finRange n).map f).Nodup := nodup_finRange_map_of_isPerm h
  have ha : a.val < ((List.finRange n).map f).length := by simp [a.isLt]
  have hb : b.val < ((List.finRange n).map f).length := by simp [b.isLt]
  have heq : ((List.finRange n).map f)[a.val] = ((List.finRange n).map f)[b.val] := by
    simp only [List.getElem_map, List.getElem_finRange]
    exact hab
  have hidx := hnd.eq_of_getElem_eq ha hb heq
  exact Fin.ext (by simpa using hidx)

theorem isPerm_swapFin {n : Nat} {f : Fin n → Fin n} (hf : IsPerm f) (i j : Fin n) :
    IsPerm (swapFin f i j) := by
  have hfInj := injective_of_isPerm hf
  have hnd : ((List.finRange n).map f).Nodup := nodup_finRange_map_of_isPerm hf
  have htauInj : Function.Injective (swapIdx i j) := by
    intro a b hab
    have h1 := congrArg (swapIdx i j) hab
    simpa [swapIdx_involutive] using h1
  have hswapInj : Function.Injective (swapFin f i j) := by
    rw [swapFin_eq_comp]
    intro a b hab
    exact htauInj (hfInj hab)
  have hndMap : ((List.finRange n).map (swapFin f i j)).Nodup := by
    exact List.Pairwise.map (swapFin f i j)
      (fun a b hne heq => hne (hswapInj heq)) (List.nodup_finRange n)
  have hndOld : ((List.finRange n).map f).Nodup := hnd
  have hmem : ∀ a : Fin n,
      a ∈ (List.finRange n).map (swapFin f i j) ↔ a ∈ (List.finRange n).map f := by
    intro a
    constructor
    · intro ha
      simp only [List.mem_map] at ha
      rcases ha with ⟨k, _, hk⟩
      rw [swapFin_eq_comp] at hk
      simp only [List.mem_map]
      exact ⟨swapIdx i j k, List.mem_finRange _, hk⟩
    · intro ha
      simp only [List.mem_map] at ha
      rcases ha with ⟨k, _, hk⟩
      simp only [List.mem_map]
      refine ⟨swapIdx i j k, List.mem_finRange _, ?_⟩
      rw [swapFin_eq_comp]
      simp [swapIdx_involutive]
      exact hk
  have hmemRange : ∀ a : Fin n,
      a ∈ (List.finRange n).map f ↔ a ∈ List.finRange n :=
    (List.perm_ext_iff_of_nodup hndOld (List.nodup_finRange n)).1 hf
  unfold IsPerm
  apply (List.perm_ext_iff_of_nodup hndMap (List.nodup_finRange n)).2
  intro a
  constructor
  · intro ha
    exact (hmemRange a).1 ((hmem a).1 ha)
  · intro ha
    exact (hmem a).2 ((hmemRange a).2 ha)

/-- Ascending Fisher–Yates shuffle driven by SplitMix64. -/
def shuffleLoop (n : Nat) : Nat → Nat → (Fin n → Fin n) → SplitMix64 →
    (Fin n → Fin n) × SplitMix64
  | 0, _, f, s => (f, s)
  | fuel + 1, i, f, s =>
      if h : i < n - 1 then
        let res := s.nextBoundedNat (n - i) (by omega)
        let draw := res.1.val
        let j : Fin n := ⟨i + draw, by have := res.1.property; omega⟩
        let iFin : Fin n := ⟨i, by omega⟩
        shuffleLoop n fuel (i + 1) (swapFin f iFin j) res.2
      else (f, s)

def fisherYates {n : Nat} (rng : SplitMix64) : (Fin n → Fin n) × SplitMix64 :=
  shuffleLoop n (n - 1) 0 (fun i => i) rng

theorem isPerm_identity {n : Nat} : IsPerm (fun i : Fin n => i) := by
  unfold IsPerm
  simp

theorem fisherYates_isPerm (n : Nat) (rng : SplitMix64) :
    IsPerm (fisherYates (n := n) rng).1 := by
  unfold fisherYates
  -- prove shuffleLoop preserves IsPerm by induction on fuel
  have hloop : ∀ (fuel i : Nat) (f : Fin n → Fin n) (s : SplitMix64),
      IsPerm f → IsPerm (shuffleLoop n fuel i f s).1 := by
    intro fuel
    induction fuel with
    | zero => intro i f s hf; simpa [shuffleLoop] using hf
    | succ fuel ih =>
      intro i f s hf
      unfold shuffleLoop
      split
      · rename_i h
        exact ih (i + 1) (swapFin f ⟨i, by omega⟩
          ⟨i + (s.nextBoundedNat (n - i) (by omega)).1.val,
            by have := (s.nextBoundedNat (n - i) (by omega)).1.property; omega⟩)
          (s.nextBoundedNat (n - i) (by omega)).2
          (isPerm_swapFin hf _ _)
      · exact hf
  exact hloop (n - 1) 0 (fun i => i) rng isPerm_identity

/-- Sequential base-3 orientation draws for `from_seed`. -/
def drawCoList (rng : SplitMix64) : Nat → List (Fin 3) × SplitMix64
  | 0 => ([], rng)
  | n + 1 =>
      let res := rng.nextBoundedNat 3 (by decide)
      let d : Fin 3 := ⟨res.1.val, res.1.property⟩
      let (ds, rng') := drawCoList res.2 n
      (d :: ds, rng')

/-- Sequential base-2 orientation draws for `from_seed`. -/
def drawEoList (rng : SplitMix64) : Nat → List (Fin 2) × SplitMix64
  | 0 => ([], rng)
  | n + 1 =>
      let res := rng.nextBoundedNat 2 (by decide)
      let d : Fin 2 := ⟨res.1.val, res.1.property⟩
      let (ds, rng') := drawEoList res.2 n
      (d :: ds, rng')

def coOfDigits (digits : List (Fin 3)) : Fin 8 → Fin 3 :=
  let twist := (digits.map Fin.val).sum
  fun k =>
    if h : k.val < 7 then
      digits.getD k.val 0
    else
      ⟨(3 - twist % 3) % 3, Nat.mod_lt _ (by decide)⟩

def eoOfDigits (digits : List (Fin 2)) : Fin 12 → Fin 2 :=
  let flip := (digits.map Fin.val).sum
  fun k =>
    if h : k.val < 11 then
      digits.getD k.val 0
    else
      ⟨flip % 2, Nat.mod_lt _ (by decide)⟩

/-- One full draw from the frozen 36-draw `from_seed` contract. -/
def uniformState (seed : UInt64) : Cube :=
  let rng0 := SplitMix64.new seed
  let (cp, rng1) := fisherYates (n := 8) rng0
  let (coDigits, rng2) := drawCoList rng1 7
  let co := coOfDigits coDigits
  let (ep, rng3) := fisherYates (n := 12) rng2
  let (eoDigits, _rng4) := drawEoList rng3 11
  let eo := eoOfDigits eoDigits
  let epFixed : Fin 12 → Fin 12 :=
    if cpParity cp != epParity ep then
      swapFin ep (10 : Fin 12) (11 : Fin 12)
    else ep
  { cp := cp, co := co, ep := epFixed, eo := eo }

/-- Bounded retry loop matching `from_seed` (offset `0..1023`). -/
def fromSeedFuel (seed : UInt64) : Nat → UInt64 → Option Cube
  | 0, _ => none
  | fuel + 1, offset =>
      let c := uniformState (seed + offset)
      if !isSolved c then some c else fromSeedFuel seed fuel (offset + 1)

def fromSeedOpt (seed : UInt64) : Option Cube := fromSeedFuel seed MAX_WALK_ATTEMPTS 0

def fromSeed (seed : UInt64) : Cube := (fromSeedOpt seed).getD Cube.solved

theorem fromSeed_deterministic (seed : UInt64) : fromSeed seed = fromSeed seed := rfl

/-- Canonical pruning rule (D014): never repeat a face; keep the higher face of
an opposite pair. -/
def isAcceptable (last : Option Move) (candidate : Move) : Bool :=
  match last with
  | none => true
  | some prev =>
      if prev.face == candidate.face then false
      else
        let pf := prev.face.val
        let cf := candidate.face.val
        if ((pf > cf && pf - cf == 3) || (cf > pf && cf - pf == 3)) && cf < pf then
          false
        else true

def moveFromIndex (i : Nat) : Move :=
  (Move.fromIndex i).getD .U

def nextAcceptedFuel (fuel : Nat) (rng : SplitMix64) (last : Option Move) :
    Option (Move × SplitMix64) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let res := rng.nextBoundedNat 18 (by decide)
      let candidate := moveFromIndex res.1.val
      if isAcceptable last candidate then some (candidate, res.2)
      else nextAcceptedFuel fuel res.2 last

def replaceLast : List Move → Move → List Move
  | [], _ => []
  | [_], c => [c]
  | a :: rest, c => a :: replaceLast rest c

def walkLoop (fuel : Nat) (rng : SplitMix64) (remaining : Nat)
    (last : Option Move) (cube : Cube) (moves : List Move)
    (prevCube : Cube) (prevLast : Option Move) :
    Option (SplitMix64 × Cube × List Move × Cube × Option Move) :=
  match remaining with
  | 0 => some (rng, cube, moves, prevCube, prevLast)
  | n + 1 =>
      match nextAcceptedFuel fuel rng last with
      | none => none
      | some (cand, rng1) =>
          walkLoop fuel rng1 n (some cand) (apply cube cand) (moves ++ [cand])
            cube last

def redrawLoop (fuel : Nat) (rng : SplitMix64) (redrawsLeft : Nat)
    (prevLast : Option Move) (prevCube : Cube) (moves : List Move) :
    Option (Cube × List Move) :=
  match redrawsLeft with
  | 0 => none
  | n + 1 =>
      match nextAcceptedFuel fuel rng prevLast with
      | none => none
      | some (cand, rng1) =>
          let trial := apply prevCube cand
          if !isSolved trial then
            some (trial, replaceLast moves cand)
          else redrawLoop fuel rng1 n prevLast prevCube moves

def scrambleAttempts (seed : UInt64) (turns : Nat) : Nat → Nat → Option (Cube × List Move)
  | 0, _ => none
  | fuel + 1, offset =>
      let rng0 := SplitMix64.new (seed + UInt64.ofNat offset)
      match walkLoop NEXT_ACCEPT_FUEL rng0 turns none Cube.solved [] Cube.solved none with
      | none => none
      | some (rng, cube, moves, prevCube, prevLast) =>
          if turns == 0 || !isSolved cube then
            some (cube, moves)
          else
            match redrawLoop NEXT_ACCEPT_FUEL rng MAX_FINAL_REDRAWS prevLast prevCube moves with
            | some res => some res
            | none => scrambleAttempts seed turns fuel (offset + 1)

def fromScrambleOpt (seed : UInt64) (turns : Nat) : Option (Cube × List Move) :=
  let t := Nat.min turns MAX_SCRAMBLE_LEN
  scrambleAttempts seed t MAX_WALK_ATTEMPTS 0

def fromScramble (seed : UInt64) (turns : Nat) : Cube × List Move :=
  (fromScrambleOpt seed turns).getD (Cube.solved, [])

/-- Default all-ones action mask (18 slots). -/
def actionMask : List Nat := (List.finRange 18).map (fun _ => 1)

/-- Canonical mask (`None` prunes nothing). -/
def canonicalMask (last : Option Move) : List Nat :=
  (List.finRange 18).map (fun i =>
    if isAcceptable last (moveFromIndex i.val) then 1 else 0)

/-- 324-slot one-hot observation, index `facelet * 6 + color`. -/
def observationAt (c : Cube) (idx : Fin 324) : Nat :=
  let facelet : Fin 54 := ⟨idx.val / 6, by have := idx.isLt; omega⟩
  let col : Color := ⟨idx.val % 6, by have := idx.isLt; omega⟩
  if facelets c facelet == col then 1 else 0

def observation (c : Cube) : List Nat :=
  (List.finRange 324).map (observationAt c)

theorem observation_length (c : Cube) : (observation c).length = 324 := by
  unfold observation
  simp

theorem observationAt_range (c : Cube) (idx : Fin 324) :
    observationAt c idx = 0 ∨ observationAt c idx = 1 := by
  unfold observationAt
  dsimp only
  split <;> simp

theorem canonicalMask_length (last : Option Move) : (canonicalMask last).length = 18 := by
  unfold canonicalMask
  simp

theorem actionMask_length : actionMask.length = 18 := by
  unfold actionMask
  simp

end LdltColorCube
