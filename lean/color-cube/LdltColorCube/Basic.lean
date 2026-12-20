import Std

/-!
# Core types and move transitions for the `ldlt-color-cube` model

This module mirrors the public `Color`, `Move`, `Cube`, and the 18 face-turn
transitions from `crates/ldlt-color-cube/src/{lib,geometry}.rs`.  The
transitions are the cubie-level tables derived by the Rust crate from the
facelet net (cross-checked against Kociemba's published quarter-turn tables in
the crate tests).  Here they are transcribed once as bounded `Fin` vectors;
`LdltColorCube.Proofs` proves their structural properties by kernel-decidable
finite checks over the 18 entries.
-/

namespace LdltColorCube

abbrev Color := Fin 6

namespace Color

def U : Color := 0
def D : Color := 1
def F : Color := 2
def B : Color := 3
def R : Color := 4
def L : Color := 5

def index (c : Color) : Nat := c.val

def all : List Color := (List.finRange 6).map id

end Color

inductive Move
  | U | U2 | Up
  | R | R2 | Rp
  | F | F2 | Fp
  | D | D2 | Dp
  | L | L2 | Lp
  | B | B2 | Bp
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Move

def all : List Move :=
  [.U, .U2, .Up, .R, .R2, .Rp, .F, .F2, .Fp,
   .D, .D2, .Dp, .L, .L2, .Lp, .B, .B2, .Bp]

def index : Move → Nat
  | .U => 0 | .U2 => 1 | .Up => 2
  | .R => 3 | .R2 => 4 | .Rp => 5
  | .F => 6 | .F2 => 7 | .Fp => 8
  | .D => 9 | .D2 => 10 | .Dp => 11
  | .L => 12 | .L2 => 13 | .Lp => 14
  | .B => 15 | .B2 => 16 | .Bp => 17

def fromIndex : Nat → Option Move
  | 0 => some .U | 1 => some .U2 | 2 => some .Up
  | 3 => some .R | 4 => some .R2 | 5 => some .Rp
  | 6 => some .F | 7 => some .F2 | 8 => some .Fp
  | 9 => some .D | 10 => some .D2 | 11 => some .Dp
  | 12 => some .L | 13 => some .L2 | 14 => some .Lp
  | 15 => some .B | 16 => some .B2 | 17 => some .Bp
  | _ => none

def face : Move → Fin 6
  | .U => 0 | .U2 => 0 | .Up => 0
  | .R => 1 | .R2 => 1 | .Rp => 1
  | .F => 2 | .F2 => 2 | .Fp => 2
  | .D => 3 | .D2 => 3 | .Dp => 3
  | .L => 4 | .L2 => 4 | .Lp => 4
  | .B => 5 | .B2 => 5 | .Bp => 5

/-- Turn power: 1 clockwise, 2 half turn, 3 counter-clockwise. -/
def power : Move → Nat
  | .U | .R | .F | .D | .L | .B => 1
  | .U2 | .R2 | .F2 | .D2 | .L2 | .B2 => 2
  | .Up | .Rp | .Fp | .Dp | .Lp | .Bp => 3

def quarterTurns : Move → Nat
  | .U2 | .R2 | .F2 | .D2 | .L2 | .B2 => 2
  | _ => 1

def inverse : Move → Move
  | .U => .Up | .U2 => .U2 | .Up => .U
  | .R => .Rp | .R2 => .R2 | .Rp => .R
  | .F => .Fp | .F2 => .F2 | .Fp => .F
  | .D => .Dp | .D2 => .D2 | .Dp => .D
  | .L => .Lp | .L2 => .L2 | .Lp => .L
  | .B => .Bp | .B2 => .B2 | .Bp => .B

def toSingmaster : Move → String
  | .U => "U" | .U2 => "U2" | .Up => "U'"
  | .R => "R" | .R2 => "R2" | .Rp => "R'"
  | .F => "F" | .F2 => "F2" | .Fp => "F'"
  | .D => "D" | .D2 => "D2" | .Dp => "D'"
  | .L => "L" | .L2 => "L2" | .Lp => "L'"
  | .B => "B" | .B2 => "B2" | .Bp => "B'"

theorem all_length : all.length = 18 := rfl

theorem inverse_involutive (m : Move) : inverse (inverse m) = m := by
  cases m <;> rfl

theorem inverse_index (m : Move) :
    (inverse m).index = (m.index / 3) * 3 + (2 - m.index % 3) := by
  cases m <;> rfl

end Move

/-- A cubie-level face-turn transition, stored as destination-indexed tables.

`cp[i]` / `ep[i]` are source positions for pieces arriving at position `i`;
`co[i]` / `eo[i]` are orientation deltas added modulo 3 / 2. -/
structure Transition where
  cp : Vector (Fin 8) 8
  co : Vector (Fin 3) 8
  ep : Vector (Fin 12) 12
  eo : Vector (Fin 2) 12
  deriving DecidableEq, Repr, Inhabited


def moveTransition : Move → Transition
  | .U =>
      { cp := #v[3,0,1,2,4,5,6,7]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[3,0,1,2,4,5,6,7,8,9,10,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .U2 =>
      { cp := #v[2,3,0,1,4,5,6,7]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[2,3,0,1,4,5,6,7,8,9,10,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .Up =>
      { cp := #v[1,2,3,0,4,5,6,7]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[1,2,3,0,4,5,6,7,8,9,10,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .R =>
      { cp := #v[4,1,2,0,7,5,6,3]
        co := #v[2,0,0,1,1,0,0,2]
        ep := #v[8,1,2,3,11,5,6,7,4,9,10,0]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .R2 =>
      { cp := #v[7,1,2,4,3,5,6,0]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[4,1,2,3,0,5,6,7,11,9,10,8]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .Rp =>
      { cp := #v[3,1,2,7,0,5,6,4]
        co := #v[2,0,0,1,1,0,0,2]
        ep := #v[11,1,2,3,8,5,6,7,0,9,10,4]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .F =>
      { cp := #v[1,5,2,3,0,4,6,7]
        co := #v[1,2,0,0,2,1,0,0]
        ep := #v[0,9,2,3,4,8,6,7,1,5,10,11]
        eo := #v[0,1,0,0,0,1,0,0,1,1,0,0] }
  | .F2 =>
      { cp := #v[5,4,2,3,1,0,6,7]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[0,5,2,3,4,1,6,7,9,8,10,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .Fp =>
      { cp := #v[4,0,2,3,5,1,6,7]
        co := #v[1,2,0,0,2,1,0,0]
        ep := #v[0,8,2,3,4,9,6,7,5,1,10,11]
        eo := #v[0,1,0,0,0,1,0,0,1,1,0,0] }
  | .D =>
      { cp := #v[0,1,2,3,5,6,7,4]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[0,1,2,3,5,6,7,4,8,9,10,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .D2 =>
      { cp := #v[0,1,2,3,6,7,4,5]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[0,1,2,3,6,7,4,5,8,9,10,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .Dp =>
      { cp := #v[0,1,2,3,7,4,5,6]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[0,1,2,3,7,4,5,6,8,9,10,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .L =>
      { cp := #v[0,2,6,3,4,1,5,7]
        co := #v[0,1,2,0,0,2,1,0]
        ep := #v[0,1,10,3,4,5,9,7,8,2,6,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .L2 =>
      { cp := #v[0,6,5,3,4,2,1,7]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[0,1,6,3,4,5,2,7,8,10,9,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .Lp =>
      { cp := #v[0,5,1,3,4,6,2,7]
        co := #v[0,1,2,0,0,2,1,0]
        ep := #v[0,1,9,3,4,5,10,7,8,6,2,11]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .B =>
      { cp := #v[0,1,3,7,4,5,2,6]
        co := #v[0,0,1,2,0,0,2,1]
        ep := #v[0,1,2,11,4,5,6,10,8,9,3,7]
        eo := #v[0,0,0,1,0,0,0,1,0,0,1,1] }
  | .B2 =>
      { cp := #v[0,1,7,6,4,5,3,2]
        co := #v[0,0,0,0,0,0,0,0]
        ep := #v[0,1,2,7,4,5,6,3,8,9,11,10]
        eo := #v[0,0,0,0,0,0,0,0,0,0,0,0] }
  | .Bp =>
      { cp := #v[0,1,6,2,4,5,7,3]
        co := #v[0,0,1,2,0,0,2,1]
        ep := #v[0,1,2,10,4,5,6,11,8,9,7,3]
        eo := #v[0,0,0,1,0,0,0,1,0,0,1,1] }

def transCpFun (m : Move) : Fin 8 → Fin 8 := fun i => (moveTransition m).cp[i]
def transCoFun (m : Move) : Fin 8 → Fin 3 := fun i => (moveTransition m).co[i]
def transEpFun (m : Move) : Fin 12 → Fin 12 := fun i => (moveTransition m).ep[i]
def transEoFun (m : Move) : Fin 12 → Fin 2 := fun i => (moveTransition m).eo[i]

/-- A bounded cubie state.  Range constraints on entries are enforced by the
`Fin` types; permutation/orientation/parity invariants are checked by
`LdltColorCube.isValid` in `Invariant.lean`. -/
structure Cube where
  cp : Fin 8 → Fin 8
  co : Fin 8 → Fin 3
  ep : Fin 12 → Fin 12
  eo : Fin 12 → Fin 2

namespace Cube

/-- The unique solved state. -/
def solved : Cube :=
  { cp := fun i => i
    co := fun _ => 0
    ep := fun i => i
    eo := fun _ => 0 }

end Cube

def addMod3 (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

def addMod2 (a b : Fin 2) : Fin 2 :=
  ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩

def subMod3 (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + 3 - b.val) % 3, Nat.mod_lt _ (by decide)⟩

def subMod2 (a b : Fin 2) : Fin 2 :=
  ⟨(a.val + 2 - b.val) % 2, Nat.mod_lt _ (by decide)⟩

@[simp] theorem addMod3_val (a b : Fin 3) : (addMod3 a b).val = (a.val + b.val) % 3 := rfl
@[simp] theorem addMod2_val (a b : Fin 2) : (addMod2 a b).val = (a.val + b.val) % 2 := rfl
@[simp] theorem subMod3_val (a b : Fin 3) : (subMod3 a b).val = (a.val + 3 - b.val) % 3 := rfl
@[simp] theorem subMod2_val (a b : Fin 2) : (subMod2 a b).val = (a.val + 2 - b.val) % 2 := rfl

def apply (c : Cube) (m : Move) : Cube :=
  { cp := fun i => c.cp (transCpFun m i)
    co := fun i => addMod3 (c.co (transCpFun m i)) (transCoFun m i)
    ep := fun i => c.ep (transEpFun m i)
    eo := fun i => addMod2 (c.eo (transEpFun m i)) (transEoFun m i) }

@[simp] theorem apply_cp (c : Cube) (m : Move) (i : Fin 8) :
    (apply c m).cp i = c.cp (transCpFun m i) := rfl

@[simp] theorem apply_co (c : Cube) (m : Move) (i : Fin 8) :
    (apply c m).co i = addMod3 (c.co (transCpFun m i)) (transCoFun m i) := rfl

@[simp] theorem apply_ep (c : Cube) (m : Move) (i : Fin 12) :
    (apply c m).ep i = c.ep (transEpFun m i) := rfl

@[simp] theorem apply_eo (c : Cube) (m : Move) (i : Fin 12) :
    (apply c m).eo i = addMod2 (c.eo (transEpFun m i)) (transEoFun m i) := rfl

def applyAll (c : Cube) : List Move → Cube
  | [] => c
  | m :: ms => applyAll (apply c m) ms

def applyInverse (c : Cube) (m : Move) : Cube :=
  apply c (Move.inverse m)

def isSolved (c : Cube) : Bool :=
  (List.finRange 8).all (fun i => decide (c.cp i = i) && decide (c.co i = 0)) &&
  (List.finRange 12).all (fun i => decide (c.ep i = i) && decide (c.eo i = 0))

theorem isSolved_eq_true_iff (c : Cube) :
    isSolved c = true ↔
      (∀ i : Fin 8, c.cp i = i ∧ c.co i = 0) ∧
      (∀ i : Fin 12, c.ep i = i ∧ c.eo i = 0) := by
  unfold isSolved
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun i => h.1 i (List.mem_finRange i), fun i => h.2 i (List.mem_finRange i)⟩
  · intro h
    exact ⟨fun i _ => h.1 i, fun i _ => h.2 i⟩

theorem isSolved_solved : isSolved Cube.solved = true := by
  rw [isSolved_eq_true_iff]
  constructor <;> intro i <;> simp [Cube.solved]

theorem eq_solved_of_isSolved {c : Cube} (h : isSolved c = true) : c = Cube.solved := by
  rw [isSolved_eq_true_iff] at h
  rcases h with ⟨h8, h12⟩
  have hcp : c.cp = Cube.solved.cp := by funext i; exact (h8 i).1
  have hco : c.co = Cube.solved.co := by funext i; exact (h8 i).2
  have hep : c.ep = Cube.solved.ep := by funext i; exact (h12 i).1
  have heo : c.eo = Cube.solved.eo := by funext i; exact (h12 i).2
  cases c with
  | mk cp co ep eo =>
    simp only [Cube.solved] at hcp hco hep heo
    simp only [Cube.solved]
    rw [hcp, hco, hep, heo]

/-- A function `Fin n → Fin n` is a permutation (its image list is a permutation
of the full range). -/
def IsPerm {n : Nat} (f : Fin n → Fin n) : Prop :=
  List.Perm ((List.finRange n).map f) (List.finRange n)

instance {n : Nat} (f : Fin n → Fin n) : Decidable (IsPerm f) := by
  unfold IsPerm
  infer_instance

theorem isPerm_nil {f : Fin 0 → Fin 0} : IsPerm f := by
  unfold IsPerm; simp

theorem Perm.map_apply {n : Nat} {p q : Fin n → Fin n}
    (hp : IsPerm p) (hq : IsPerm q) : IsPerm (fun i => p (q i)) := by
  unfold IsPerm at hp hq ⊢
  have h1 := List.Perm.map p hq
  -- h1 : (finRange.map q).map p ~ finRange.map p
  have h2 : ((List.finRange n).map q).map p = (List.finRange n).map (fun i => p (q i)) := by
    simp [List.map_map, Function.comp_def]
  rw [h2] at h1
  exact h1.trans hp
