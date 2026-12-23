import LdltEuchre.Hash
import LdltEuchre.GameProofs

/-!
# Hash determinism, rejection neutrality, and golden vectors

The three finite golden checks below use Lean's `native_decide` (compiled
evaluator) as a documented finite-check boundary, matching the convention in
`lean/ttt`.  Structural FNV and rejection-neutrality proofs are ordinary kernel
proofs.
-/

namespace LdltEuchre

theorem fnvBytes_nil : fnvBytes [] = fnvOffsetBasis := rfl

theorem stateHash_deterministic (g : Game) : stateHash g = stateHash g := rfl

theorem applyOrKeep_hash_error (g : Game) (a : Action) (e : IllegalMove)
    (h : g.apply a = .error e) :
    stateHash (applyOrKeep g a) = stateHash g := by
  simp [applyOrKeep, h]

theorem applyAsOrKeep_hash_error (g : Game) (seat : Seat) (a : Action)
    (e : IllegalMove) (h : g.applyAs seat a = .error e) :
    stateHash (applyAsOrKeep g seat a) = stateHash g := by
  simp [applyAsOrKeep, h]

theorem apply_error_state_unchanged_hash (g : Game) (a : Action) :
    (match g.apply a with
     | .error _ => stateHash (applyOrKeep g a) = stateHash g
     | .ok _ => True) := by
  cases h : g.apply a with
  | error e => exact applyOrKeep_hash_error g a e h
  | ok p => trivial

theorem applyAs_error_state_unchanged_hash (g : Game) (seat : Seat) (a : Action) :
    (match g.applyAs seat a with
     | .error _ => stateHash (applyAsOrKeep g seat a) = stateHash g
     | .ok _ => True) := by
  cases h : g.applyAs seat a with
  | error e => exact applyAsOrKeep_hash_error g seat a e h
  | ok p => trivial

theorem matchOver_apply_rejection_hash (g : Game) (a : Action)
    (h : g.isMatchOver = true) :
    g.apply a = .error .matchOver ∧
      stateHash (applyOrKeep g a) = stateHash g := by
  have herr := apply_matchOver_error g a h
  exact ⟨herr, applyOrKeep_hash_error g a .matchOver herr⟩

theorem handComplete_apply_rejection_hash (g : Game) (a : Action)
    (hm : g.isMatchOver = false) (hp : g.phase = .handComplete) :
    g.apply a = .error .handComplete ∧
      stateHash (applyOrKeep g a) = stateHash g := by
  have herr := apply_handComplete_error g a hm hp
  exact ⟨herr, applyOrKeep_hash_error g a .handComplete herr⟩

def goldenExplicitConfig : Config :=
  { winningScore := 10, stickTheDealer := true, seed := 0x1234, dealer := .zero }

def goldenExplicitGame : Game :=
  match Game.newWithPermutation goldenExplicitConfig canonicalDeckPermutation with
  | .ok g => g
  | .error _ => Game.new goldenExplicitConfig

/-- Golden hash for the explicit canonical 24-card deal from the crate tests. -/
theorem golden_explicit_canonical_hash :
    stateHash goldenExplicitGame = 0xa283439af9942951 := by
  native_decide

/-- Golden hash for the seeded seed-42 game from the crate tests. -/
theorem golden_seeded_42_hash :
    stateHash (Game.new (Config.new 42)) = 0x210d3ecf74643c81 := by
  native_decide

/-- Golden `ldlt-cards` seed-42 Euchre shuffle order. -/
theorem golden_permutation_seed_42 :
    permutationIndices (shuffledPermutation 42) =
      [48, 22, 38, 7, 21, 46, 37, 51, 25, 20, 11, 33, 49, 36, 35, 12,
       47, 8, 10, 24, 23, 50, 9, 34] := by
  native_decide

end LdltEuchre
