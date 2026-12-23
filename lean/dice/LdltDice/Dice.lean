import LdltDice.Rng

/-!
# Dice, pools, and fixed-capacity roll results

This file mirrors `Die`, `Dice`, and `Rolls` from
`crates/ldlt-dice/src/{die,dice,rolls}.rs`.

`Die` stores a side count (`sides >= 2` for constructed values), `Dice` stores
a validated count (`1..=16`) and side count, and `Rolls` stores a bounded list
of faces.  Rolling uses `SplitMix64::next_bounded(sides) + 1` in die order and
is represented with the fuel-bounded bounded-sampling model from `Rng.lean`.
-/

namespace LdltDice

/-- Minimum number of sides of a die (`MIN_SIDES` in the crate). -/
def MIN_SIDES : Nat := 2

/-- Maximum number of dice in a pool (`MAX_DICE` in the crate). -/
def MAX_DICE : Nat := 16

/-- Maximum possible sum of a full pool: `16 * 255`. -/
def MAX_ROLL_SUM : Nat := 4080

/-- A single die with a fixed number of faces. -/
structure Die where
  sides : UInt8
  deriving DecidableEq, Repr, Inhabited

namespace Die

/-- Validity predicate for constructed dice: at least two sides. -/
def Valid (d : Die) : Prop := (2 : UInt8) ≤ d.sides

/-- Creates a die with `sides` faces, rejecting `sides < 2`. -/
def new (sides : UInt8) : Option Die :=
  if (2 : UInt8) ≤ sides then some ⟨sides⟩ else none

/-- Standard six-sided die. -/
def d6 : Die := ⟨6⟩

/-- Standard twenty-sided die. -/
def d20 : Die := ⟨20⟩

/-- Any die constructed by `new` is valid. -/
theorem new_valid {sides : UInt8} {d : Die} (h : new sides = some d) : Valid d := by
  unfold new at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    assumption
  · simp at h

/-- `Die.new` rejects exactly side counts below two. -/
theorem new_none_iff (sides : UInt8) : new sides = none ↔ sides < (2 : UInt8) := by
  unfold new
  by_cases h : (2 : UInt8) ≤ sides
  · simp [h]
  · have hlt : sides < (2 : UInt8) := by
      rw [UInt8.lt_iff_toNat_lt]
      have hnat : ¬ (2 : UInt8).toNat ≤ sides.toNat := by
        intro hn
        exact h (UInt8.le_iff_toNat_le.mpr hn)
      have h2 : (2 : UInt8).toNat = 2 := by decide
      rw [h2] at hnat
      omega
    simp [h, hlt]

end Die

/-- Converts a bounded draw value to the die face `v + 1` in `UInt8`. -/
def faceOf (v : UInt64) : UInt8 := UInt8.ofNat (v.toNat + 1)

/-- Lemma: `UInt8.ofNat n` has value `n` when `n < 256`. -/
theorem uint8_ofNat_toNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  have h' : UInt8.ofNat n = (OfNat.ofNat n : UInt8) := rfl
  rw [h']
  exact UInt8.toNat_ofNat_of_lt h

/-- A successful bounded draw for a valid die yields a legal face. -/
theorem faceOf_bounds {v : UInt64} {sides : UInt8}
    (hv : v.toNat < sides.toNat) :
    1 ≤ (faceOf v).toNat ∧ (faceOf v).toNat ≤ sides.toNat := by
  have hsize : sides.toNat < 256 := by
    have := UInt8.toNat_lt_size sides
    simpa using this
  have hn : v.toNat + 1 < 256 := by omega
  have hface : (faceOf v).toNat = v.toNat + 1 := uint8_ofNat_toNat hn
  constructor <;> omega

/-- `sides.toUInt64` is nonzero whenever a die has at least two sides. -/
theorem sides_toUInt64_ne_zero {sides : UInt8} (hs : (2 : UInt8) ≤ sides) :
    sides.toUInt64 ≠ 0 := by
  intro hz
  have hnat : (sides.toUInt64).toNat = sides.toNat := rfl
  have hz' : (sides.toUInt64).toNat = 0 := by simp [hz]
  have hsNat : 2 ≤ sides.toNat := UInt8.le_iff_toNat_le.mp hs
  omega

/-- A single die roll: draw uniformly from `0..sides` and add one. -/
def Die.roll? (d : Die) (rng : SplitMix64) : Option (UInt8 × SplitMix64) :=
  match rng.nextBounded d.sides.toUInt64 with
  | none => none
  | some (v, rng') => some (faceOf v, rng')

/-- Every successful die roll lies in `1..=sides`. -/
theorem Die.roll?_bounds {d : Die} (hd : d.Valid) {rng rng' : SplitMix64} {face : UInt8}
    (h : d.roll? rng = some (face, rng')) :
    1 ≤ face.toNat ∧ face.toNat ≤ d.sides.toNat := by
  unfold Die.roll? at h
  split at h
  · simp at h
  · rename_i v rng1 hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hf, _⟩ := h
    subst hf
    have hspec := SplitMix64.nextBounded_spec (sides_toUInt64_ne_zero hd) hb
    have hvNat : v.toNat < d.sides.toNat := by
      have := (UInt64.lt_iff_toNat_lt.mp hspec)
      simpa using this
    exact faceOf_bounds hvNat

/-- A `Rolls` result buffer: an ordered list of at most `MAX_DICE` faces. -/
structure Rolls where
  values : List UInt8
  deriving DecidableEq, Repr, Inhabited

namespace Rolls

/-- Empty result. -/
def new : Rolls := ⟨[]⟩

/-- Number of rolled dice. -/
def len (r : Rolls) : Nat := r.values.length

/-- Whether no dice were rolled. -/
def isEmpty (r : Rolls) : Bool := r.values.isEmpty

/-- Returns the face at `index` when in bounds. -/
def get (r : Rolls) (index : Nat) : Option UInt8 := r.values[index]?

/-- Totalized indexing used for valid indices; out-of-bounds falls back to `0`
(Rust's `Index` panics instead). -/
def idx (r : Rolls) (index : Nat) : UInt8 := r.values.getD index 0

/-- Iterator-order view of the rolled faces. -/
def iter (r : Rolls) : List UInt8 := r.values

/-- Sum of a list of faces as a `Nat`. -/
def sumFaces : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + sumFaces xs

/-- Sum of all rolled faces (`sum` in Rust). -/
def sum (r : Rolls) : Nat := sumFaces r.values

/-- Alias for `sum` (`total` in Rust). -/
def total (r : Rolls) : Nat := r.sum

/-- Validity invariant: at most `MAX_DICE` stored faces. -/
def Valid (r : Rolls) : Prop := r.values.length ≤ MAX_DICE

/-- Sum of a list is bounded by length times the maximum face. -/
theorem sumFaces_le_length_mul (l : List UInt8) (m : Nat)
    (h : ∀ x ∈ l, x.toNat ≤ m) : sumFaces l ≤ l.length * m := by
  induction l with
  | nil => simp [sumFaces]
  | cons x xs ih =>
      simp only [sumFaces, List.length_cons]
      have hx : x.toNat ≤ m := h x (by simp)
      have hxs : ∀ y ∈ xs, y.toNat ≤ m := by
        intro y hy
        exact h y (by simp [hy])
      have hrec := ih hxs
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Sum is invariant under permutation of the face list. -/
theorem sumFaces_perm {l l' : List UInt8} (h : l.Perm l') :
    sumFaces l = sumFaces l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumFaces, ih]
  | swap x y xs =>
      simp only [sumFaces]
      omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Equal up to reordering gives equal sums. -/
theorem sum_eq_of_perm {r r' : Rolls} (h : r.values.Perm r'.values) :
    r.sum = r'.sum :=
  sumFaces_perm h

end Rolls

/-- A pool of identical dice. -/
structure Dice where
  count : UInt8
  sides : UInt8
  deriving DecidableEq, Repr, Inhabited

namespace Dice

/-- Validity invariant: `1 <= count <= 16` and `sides >= 2`. -/
def Valid (d : Dice) : Prop :=
  1 ≤ d.count.toNat ∧ d.count.toNat ≤ MAX_DICE ∧ (2 : UInt8) ≤ d.sides

/-- Creates `count` dice with `sides` faces, matching `Dice::new`. -/
def new (count sides : UInt8) : Option Dice :=
  if _ : count = 0 ∨ (16 : UInt8) < count ∨ sides < (2 : UInt8) then none
  else some ⟨count, sides⟩

/-- Standard `1d6` pool. -/
def d6 : Dice := ⟨1, 6⟩

/-- Standard `1d20` pool. -/
def d20 : Dice := ⟨1, 20⟩

/-- Any pool constructed by `new` is valid. -/
theorem new_valid {count sides : UInt8} {d : Dice}
    (h : new count sides = some d) : Valid d := by
  unfold new at h
  by_cases hc : count = 0 ∨ (16 : UInt8) < count ∨ sides < (2 : UInt8)
  · simp [hc] at h
  · simp only [hc, ↓reduceDIte, Option.some.injEq] at h
    subst h
    unfold Valid
    have hc0 : count ≠ 0 := fun h0 => hc (Or.inl h0)
    have hc16 : ¬ (16 : UInt8) < count := fun h16 => hc (Or.inr (Or.inl h16))
    have hcs : ¬ sides < (2 : UInt8) := fun hs => hc (Or.inr (Or.inr hs))
    have hle16nat : count.toNat ≤ 16 := by
      have hnot : ¬ (16 : Nat) < count.toNat := by
        intro hlt
        exact hc16 (UInt8.lt_iff_toNat_lt.mpr hlt)
      omega
    have hs2nat : (2 : Nat) ≤ sides.toNat := by
      have hnot : ¬ sides.toNat < 2 := by
        intro hlt
        exact hcs (UInt8.lt_iff_toNat_lt.mpr hlt)
      omega
    refine ⟨?_, ?_, ?_⟩
    · have hne : count.toNat ≠ 0 := by
        intro hz
        apply hc0
        exact UInt8.toNat_inj.mp (by simpa using hz)
      exact Nat.pos_of_ne_zero hne
    · exact hle16nat
    · exact UInt8.le_iff_toNat_le.mpr hs2nat

/-- `Dice.new` rejects exactly count zero, count above 16, or sides below 2. -/
theorem new_none_iff (count sides : UInt8) :
    new count sides = none ↔
      count = 0 ∨ (16 : UInt8) < count ∨ sides < (2 : UInt8) := by
  unfold new
  by_cases h : count = 0 ∨ (16 : UInt8) < count ∨ sides < (2 : UInt8)
  · simp [h]
  · simp [h]

/-- The single `Die` shape reported by a pool. -/
def die (d : Dice) : Die := ⟨d.sides⟩

/-- Rolls `count` dice from `sides` faces, appending faces in order. -/
def rollLoop (sides : UInt8) : Nat → SplitMix64 → List UInt8 →
    Option (List UInt8 × SplitMix64)
  | 0, rng, acc => some (acc.reverse, rng)
  | n + 1, rng, acc =>
      match rng.nextBounded sides.toUInt64 with
      | none => none
      | some (v, rng') => rollLoop sides n rng' (faceOf v :: acc)

/-- Rolls every die in the pool once, consuming one bounded draw per die. -/
def roll? (d : Dice) (rng : SplitMix64) : Option (Rolls × SplitMix64) :=
  match rollLoop d.sides d.count.toNat rng [] with
  | none => none
  | some (values, rng') => some (⟨values⟩, rng')

/-- Every successful `rollLoop` returns exactly `acc.length + n` faces. -/
theorem rollLoop_length (sides : UInt8) :
    ∀ (n : Nat) (rng : SplitMix64) (acc values : List UInt8) (rng' : SplitMix64),
      rollLoop sides n rng acc = some (values, rng') →
      values.length = acc.length + n := by
  intro n
  induction n with
  | zero =>
      intro rng acc values rng' h
      simp only [rollLoop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hv, _⟩ := h
      subst hv
      simp
  | succ n ih =>
      intro rng acc values rng' h
      cases hb : rng.nextBounded sides.toUInt64 with
      | none =>
          simp only [rollLoop, hb] at h
          simp at h
      | some p =>
          rcases p with ⟨v, rng1⟩
          simp only [rollLoop, hb] at h
          have hrec := ih rng1 (faceOf v :: acc) values rng' h
          simp only [List.length_cons] at hrec
          omega

/-- Every face produced by a successful pool roll lies in `1..=sides`. -/
theorem rollLoop_bounds (sides : UInt8) (hs : (2 : UInt8) ≤ sides) :
    ∀ (n : Nat) (rng : SplitMix64) (acc values : List UInt8) (rng' : SplitMix64),
      (∀ x ∈ acc, 1 ≤ x.toNat ∧ x.toNat ≤ sides.toNat) →
      rollLoop sides n rng acc = some (values, rng') →
      ∀ x ∈ values, 1 ≤ x.toNat ∧ x.toNat ≤ sides.toNat := by
  intro n
  induction n with
  | zero =>
      intro rng acc values rng' hacc h x hx
      simp only [rollLoop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hv, _⟩ := h
      subst hv
      have hx' : x ∈ acc := List.mem_reverse.mp hx
      exact hacc x hx'
  | succ n ih =>
      intro rng acc values rng' hacc h x hx
      cases hb : rng.nextBounded sides.toUInt64 with
      | none =>
          simp only [rollLoop, hb] at h
          simp at h
      | some p =>
          rcases p with ⟨v, rng1⟩
          simp only [rollLoop, hb] at h
          have hspec := SplitMix64.nextBounded_spec (sides_toUInt64_ne_zero hs) hb
          have hvNat : v.toNat < sides.toNat := by
            have := (UInt64.lt_iff_toNat_lt.mp hspec)
            simpa using this
          have hface := faceOf_bounds hvNat
          have hacc' : ∀ y ∈ faceOf v :: acc,
              1 ≤ y.toNat ∧ y.toNat ≤ sides.toNat := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hface
            · exact hacc y hy
          exact ih rng1 (faceOf v :: acc) values rng' hacc' h x hx

/-- A successful pool roll has exactly `count` faces. -/
theorem roll?_length {d : Dice} (_hd : d.Valid) {rng rng' : SplitMix64} {rolls : Rolls}
    (h : d.roll? rng = some (rolls, rng')) :
    rolls.values.length = d.count.toNat := by
  unfold roll? at h
  cases hl : rollLoop d.sides d.count.toNat rng [] with
  | none =>
      simp only [hl] at h
      simp at h
  | some p =>
      rcases p with ⟨values, rng1⟩
      simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, _⟩ := h
      subst hr
      have hlen := rollLoop_length d.sides d.count.toNat rng [] values rng1 hl
      simpa using hlen

/-- A successful pool roll stays within `MAX_DICE` entries. -/
theorem roll?_valid {d : Dice} (hd : d.Valid) {rng rng' : SplitMix64} {rolls : Rolls}
    (h : d.roll? rng = some (rolls, rng')) : rolls.Valid := by
  have hlen := roll?_length hd h
  unfold Rolls.Valid
  rw [hlen]
  exact hd.2.1

/-- Every face in a successful pool roll lies in `1..=sides`. -/
theorem roll?_faces {d : Dice} (hd : d.Valid) {rng rng' : SplitMix64} {rolls : Rolls}
    (h : d.roll? rng = some (rolls, rng')) :
    ∀ face ∈ rolls.values, 1 ≤ face.toNat ∧ face.toNat ≤ d.sides.toNat := by
  unfold roll? at h
  cases hl : rollLoop d.sides d.count.toNat rng [] with
  | none =>
      simp only [hl] at h
      simp at h
  | some p =>
      rcases p with ⟨values, rng1⟩
      simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, _⟩ := h
      subst hr
      have hbounds := rollLoop_bounds d.sides hd.2.2 d.count.toNat rng [] values rng1
        (by intro x hx; simp at hx) hl
      intro face hf
      exact hbounds face hf

/-- Any successful pool roll has sum at most `count * sides`. -/
theorem roll?_sum_bound {d : Dice} (hd : d.Valid) {rng rng' : SplitMix64} {rolls : Rolls}
    (h : d.roll? rng = some (rolls, rng')) :
    rolls.sum ≤ d.count.toNat * d.sides.toNat := by
  have hfaces := roll?_faces hd h
  have hlen := roll?_length hd h
  have hsum := Rolls.sumFaces_le_length_mul rolls.values d.sides.toNat
    (fun x hx => (hfaces x hx).2)
  unfold Rolls.sum
  rw [hlen] at hsum
  exact hsum

/-- Any successful pool roll has sum at most the global maximum `16 * 255 = 4080`. -/
theorem roll?_sum_le_4080 {d : Dice} (hd : d.Valid) {rng rng' : SplitMix64} {rolls : Rolls}
    (h : d.roll? rng = some (rolls, rng')) : rolls.sum ≤ MAX_ROLL_SUM := by
  have hbound := roll?_sum_bound hd h
  have hcount : d.count.toNat ≤ 16 := hd.2.1
  have hsides : d.sides.toNat ≤ 255 := by
    have hlt := UInt8.toNat_lt_size d.sides
    have hsize : UInt8.size = 256 := rfl
    omega
  unfold MAX_ROLL_SUM
  have hmul : d.count.toNat * d.sides.toNat ≤ 16 * 255 := by
    exact Nat.mul_le_mul hcount hsides
  omega

end Dice

end LdltDice
