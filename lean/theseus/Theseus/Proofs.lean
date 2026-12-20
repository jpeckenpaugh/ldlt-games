import Theseus.Core

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-!
# Kernel-checked invariants and transition proofs for `ldlt-theseus`

All proofs here are ordinary kernel-checked Lean proofs (no `native_decide`,
no extra axioms).  They cover the maze/wall representation, action-driven
`apply`, the historical `autopilotStep`, timeout/mode behavior, run summaries,
and the deterministic random policy.
-/

namespace LdltTheseus

/-! ## Direction and turn algebra -/

namespace Direction

@[simp] theorem opposite_opposite (d : Direction) : d.opposite.opposite = d := by
  cases d <;> rfl

theorem opposite_ne (d : Direction) : d.opposite ≠ d := by
  cases d <;> decide

@[simp] theorem opposite_north : (Direction.north).opposite = Direction.south := rfl
@[simp] theorem opposite_south : (Direction.south).opposite = Direction.north := rfl
@[simp] theorem opposite_east : (Direction.east).opposite = Direction.west := rfl
@[simp] theorem opposite_west : (Direction.west).opposite = Direction.east := rfl

@[simp] theorem turn_turn (d : Direction) (t : TurnDirection) :
    (d.turn t).turn t = d.opposite := by
  cases d <;> cases t <;> rfl

theorem turn_clockwise_ccw (d : Direction) :
    (d.turn .clockwise).turn .counterClockwise = d := by
  cases d <;> rfl

theorem turn_ccw_clockwise (d : Direction) :
    (d.turn .counterClockwise).turn .clockwise = d := by
  cases d <;> rfl

theorem turn_turn_clockwise_four (d : Direction) :
    (((d.turn .clockwise).turn .clockwise).turn .clockwise).turn .clockwise = d := by
  cases d <;> rfl

theorem opposite_turn (d : Direction) (t : TurnDirection) :
    d.opposite.turn t = (d.turn t).opposite := by
  cases d <;> cases t <;> rfl

theorem turn_direction_cases (d : Direction) :
    d.turn .clockwise ≠ d ∧ d.turn .counterClockwise ≠ d ∧
      d.turn .clockwise ≠ d.turn .counterClockwise := by
  cases d <;> decide

@[simp] theorem index_lt_four (d : Direction) : d.index < 4 := by
  cases d <;> decide

theorem index_injective {a b : Direction} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> simp [index] at h ⊢

@[simp] theorem all_length : Direction.all.length = 4 := rfl

theorem mem_all (d : Direction) : d ∈ Direction.all := by
  cases d <;> simp [all]

theorem all_get (d : Direction) : Direction.all.getD d.index .north = d := by
  cases d <;> rfl

end Direction

/-! ## Cell geometry -/

namespace Cell

theorem val_eq_row_mul_add_col (c : Cell) :
    c.val = c.row * GRID + c.col := by
  unfold row col
  have h := Nat.div_add_mod c.val GRID
  simp only [GRID] at h ⊢
  omega

@[simp] theorem row_lt (c : Cell) : c.row < GRID := by
  unfold row
  have h := Nat.div_add_mod c.val GRID
  have hc : c.val < N_CELLS := c.isLt
  simp only [GRID, N_CELLS] at h hc ⊢
  omega

@[simp] theorem col_lt (c : Cell) : c.col < GRID := by
  unfold col
  have h := Nat.mod_lt c.val (by unfold GRID; decide : 0 < GRID)
  simpa [GRID] using h

theorem val_eq_5 (c : Cell) : c.val = c.row * 5 + c.col := by
  have h := c.val_eq_row_mul_add_col
  simpa [GRID] using h

theorem div_five_mul_add (q r : Nat) (hr : r < 5) : (q * 5 + r) / 5 = q := by
  have h1 := Nat.div_add_mod (q * 5 + r) 5
  have h2 := Nat.mod_lt (q * 5 + r) (by decide : 0 < 5)
  omega

theorem mod_five_mul_add (q r : Nat) (hr : r < 5) : (q * 5 + r) % 5 = r := by
  have h1 := Nat.div_add_mod (q * 5 + r) 5
  have h2 := Nat.mod_lt (q * 5 + r) (by decide : 0 < 5)
  have h3 := div_five_mul_add q r hr
  omega

theorem row_zero_iff (c : Cell) : c.row = 0 ↔ c.val < GRID := by
  have hv := c.val_eq_row_mul_add_col
  have hc := c.col_lt
  constructor
  · intro h
    rw [h] at hv
    simp only [GRID] at hv hc ⊢
    omega
  · intro h
    have hr := c.row_lt
    simp only [GRID] at h hr hv ⊢
    omega

theorem row_four_iff (c : Cell) : c.row = 4 ↔ 20 ≤ c.val := by
  have hv := c.val_eq_row_mul_add_col
  have hc := c.col_lt
  have hr := c.row_lt
  constructor
  · intro h
    simp only [GRID] at hv hc h
    omega
  · intro h
    simp only [GRID] at hv hc hr h ⊢
    omega

theorem col_zero_iff (c : Cell) : c.col = 0 ↔ c.val % GRID = 0 := by
  rfl

theorem col_four_iff (c : Cell) : c.col = 4 ↔ (c.val + 1) % GRID = 0 := by
  have hv := c.val_eq_5
  have hc : c.col < 5 := by have h := c.col_lt; simpa [GRID] using h
  have hrewrite : c.val + 1 = 5 * c.row + (c.col + 1) := by omega
  rw [hrewrite]
  rw [show GRID = 5 by rfl]
  rw [Nat.mul_add_mod_self_left]
  have hcol : c.col = 0 ∨ c.col = 1 ∨ c.col = 2 ∨ c.col = 3 ∨ c.col = 4 := by omega
  rcases hcol with h0 | h1 | h2 | h3 | h4
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide

theorem neighbor_north_none_iff (c : Cell) :
    c.neighbor .north = none ↔ c.val < GRID := by
  by_cases h : c.val < GRID <;> simp [neighbor, h]

theorem neighbor_south_none_iff (c : Cell) :
    c.neighbor .south = none ↔ 20 ≤ c.val := by
  by_cases h : 20 ≤ c.val <;> simp [neighbor, h]

theorem neighbor_west_none_iff (c : Cell) :
    c.neighbor .west = none ↔ c.val % GRID = 0 := by
  by_cases h : c.val % GRID = 0 <;> simp [neighbor, h]

theorem neighbor_east_none_iff (c : Cell) :
    c.neighbor .east = none ↔ (c.val + 1) % GRID = 0 := by
  by_cases h : (c.val + 1) % GRID = 0 <;> simp [neighbor, h]

theorem neighbor_none_iff_boundary (c : Cell) (d : Direction) :
    c.neighbor d = none ↔ c.isBoundarySide d = true := by
  cases d with
  | north =>
      rw [neighbor_north_none_iff]
      simp only [isBoundarySide, decide_eq_true_iff]
      exact (row_zero_iff c).symm
  | east =>
      rw [neighbor_east_none_iff]
      simp only [isBoundarySide, decide_eq_true_iff]
      exact (col_four_iff c).symm
  | south =>
      rw [neighbor_south_none_iff]
      simp only [isBoundarySide, decide_eq_true_iff]
      exact (row_four_iff c).symm
  | west =>
      rw [neighbor_west_none_iff]
      simp only [isBoundarySide, decide_eq_true_iff]
      exact (col_zero_iff c).symm

theorem neighbor_some_of_not_boundary (c : Cell) (d : Direction)
    (h : c.isBoundarySide d = false) :
    ∃ c', c.neighbor d = some c' := by
  cases hc : c.neighbor d with
  | none =>
      have hb := (neighbor_none_iff_boundary c d).mp hc
      rw [h] at hb
      simp at hb
  | some c' => exact ⟨c', rfl⟩

theorem neighbor_north_some (c c' : Cell) (h : c.neighbor .north = some c') :
    c'.val = c.val - GRID ∧ c'.row = c.row - 1 ∧ c'.col = c.col := by
  by_cases hlt : c.val < GRID
  · simp [neighbor, hlt] at h
  · have hx : (⟨c.val - GRID, by dsimp only [GRID, N_CELLS] at *; omega⟩ : Cell) = c' := by
      simpa [neighbor, hlt] using h
    have hval : c'.val = c.val - GRID := congrArg Fin.val hx.symm
    have hv := c.val_eq_5
    have hc : c.col < 5 := by have h := c.col_lt; simpa [GRID] using h
    have hrow : 0 < c.row := by
      have hr := c.row_lt
      simp only [GRID] at hr hlt ⊢
      omega
    have hsplit : c.val - 5 = (c.row - 1) * 5 + c.col := by omega
    refine ⟨hval, ?_, ?_⟩
    · unfold row
      rw [hval]
      change (c.val - 5) / 5 = c.row - 1
      rw [hsplit, div_five_mul_add (c.row - 1) c.col hc]
    · unfold col
      rw [hval]
      change (c.val - 5) % 5 = c.col
      rw [hsplit, mod_five_mul_add (c.row - 1) c.col hc]

theorem neighbor_south_some (c c' : Cell) (h : c.neighbor .south = some c') :
    c'.val = c.val + GRID ∧ c'.row = c.row + 1 ∧ c'.col = c.col := by
  by_cases hge : 20 ≤ c.val
  · simp [neighbor, hge] at h
  · have hx : (⟨(c.val + GRID) % N_CELLS, Nat.mod_lt _ (by decide)⟩ : Cell) = c' := by
      simpa [neighbor, hge] using h
    have hxval : c'.val = (c.val + GRID) % N_CELLS := congrArg Fin.val hx.symm
    have hlt : c.val + GRID < N_CELLS := by
      have hcval := c.isLt
      simp only [GRID, N_CELLS] at hge hcval ⊢
      omega
    have hval : c'.val = c.val + GRID := by
      rw [hxval, Nat.mod_eq_of_lt hlt]
    have hv := c.val_eq_5
    have hc : c.col < 5 := by have h := c.col_lt; simpa [GRID] using h
    have hsplit : c.val + 5 = (c.row + 1) * 5 + c.col := by omega
    refine ⟨hval, ?_, ?_⟩
    · unfold row
      rw [hval]
      change (c.val + GRID) / GRID = c.row + 1
      rw [show GRID = 5 by rfl]
      rw [hsplit, div_five_mul_add (c.row + 1) c.col hc]
    · unfold col
      rw [hval]
      change (c.val + GRID) % GRID = c.col
      rw [show GRID = 5 by rfl]
      rw [hsplit, mod_five_mul_add (c.row + 1) c.col hc]

theorem neighbor_west_some (c c' : Cell) (h : c.neighbor .west = some c') :
    c'.val = c.val - 1 ∧ c'.row = c.row ∧ c'.col + 1 = c.col := by
  by_cases hmod : c.val % GRID = 0
  · simp [neighbor, hmod] at h
  · have hx : (⟨c.val - 1, by dsimp only [GRID, N_CELLS] at *; omega⟩ : Cell) = c' := by
      simpa [neighbor, hmod] using h
    have hval : c'.val = c.val - 1 := congrArg Fin.val hx.symm
    have hv := c.val_eq_5
    have hc : c.col < 5 := by have h := c.col_lt; simpa [GRID] using h
    have hcolne : c.col ≠ 0 := by
      simpa [col, GRID] using hmod
    have hcolpos : 1 ≤ c.col := by omega
    have hsplit : c.val - 1 = c.row * 5 + (c.col - 1) := by omega
    have hcol1 : c.col - 1 < 5 := by omega
    refine ⟨hval, ?_, ?_⟩
    · unfold row
      rw [hval]
      change (c.val - 1) / 5 = c.row
      rw [hsplit, div_five_mul_add c.row (c.col - 1) hcol1]
    · unfold col
      rw [hval]
      change (c.val - 1) % 5 + 1 = c.col
      rw [hsplit, mod_five_mul_add c.row (c.col - 1) hcol1]
      omega

theorem neighbor_east_some (c c' : Cell) (h : c.neighbor .east = some c') :
    c'.val = c.val + 1 ∧ c'.row = c.row ∧ c'.col = c.col + 1 := by
  by_cases hmod : (c.val + 1) % GRID = 0
  · simp [neighbor, hmod] at h
  · have hx : (⟨(c.val + 1) % N_CELLS, Nat.mod_lt _ (by decide)⟩ : Cell) = c' := by
      simpa [neighbor, hmod] using h
    have hxval : c'.val = (c.val + 1) % N_CELLS := congrArg Fin.val hx.symm
    have hcolne : c.col ≠ 4 := by
      intro h4
      exact hmod ((col_four_iff c).mp h4)
    have hv := c.val_eq_5
    have hc : c.col < 5 := by have h := c.col_lt; simpa [GRID] using h
    have hlt : c.val + 1 < N_CELLS := by
      have hcval := c.isLt
      simp only [GRID, N_CELLS] at hc hcval hv hcolne ⊢
      omega
    have hval : c'.val = c.val + 1 := by
      rw [hxval, Nat.mod_eq_of_lt hlt]
    have hcolle : c.col + 1 < 5 := by omega
    have hsplit : c.val + 1 = c.row * 5 + (c.col + 1) := by omega
    refine ⟨hval, ?_, ?_⟩
    · unfold row
      rw [hval]
      change (c.val + 1) / 5 = c.row
      rw [hsplit, div_five_mul_add c.row (c.col + 1) hcolle]
    · unfold col
      rw [hval]
      change (c.val + 1) % 5 = c.col + 1
      rw [hsplit, mod_five_mul_add c.row (c.col + 1) hcolle]

theorem neighbor_opposite_of_some (c c' : Cell) (d : Direction)
    (h : c.neighbor d = some c') : c'.neighbor d.opposite = some c := by
  cases d with
  | north =>
      change c'.neighbor .south = some c
      obtain ⟨hval, hrow, hcol⟩ := neighbor_north_some c c' h
      have hne : c.neighbor .north ≠ none := by rw [h]; simp
      have hge : ¬ c.val < GRID := by
        intro hlt
        exact hne ((neighbor_north_none_iff c).mpr hlt)
      have hcval := c.isLt
      dsimp only [GRID, N_CELLS] at hval hcval hge
      have hlt20 : ¬ 20 ≤ c'.val := by omega
      have hlt25 : c'.val + 5 < 25 := by omega
      simp only [neighbor, if_neg hlt20, Option.some.injEq]
      apply Fin.ext
      dsimp only [N_CELLS] at hlt25 ⊢
      rw [Nat.mod_eq_of_lt hlt25]
      omega
  | south =>
      change c'.neighbor .north = some c
      obtain ⟨hval, hrow, hcol⟩ := neighbor_south_some c c' h
      have hne : c.neighbor .south ≠ none := by rw [h]; simp
      have hlt20 : ¬ 20 ≤ c.val := by
        intro hge
        exact hne ((neighbor_south_none_iff c).mpr hge)
      have hcval := c.isLt
      dsimp only [GRID, N_CELLS] at hval hcval hlt20
      have hnotlt : ¬ c'.val < 5 := by omega
      simp only [neighbor, if_neg hnotlt, Option.some.injEq]
      apply Fin.ext
      dsimp only [GRID] at hval ⊢
      omega
  | west =>
      change c'.neighbor .east = some c
      obtain ⟨hval, hrow, hcol⟩ := neighbor_west_some c c' h
      have hne : c.neighbor .west ≠ none := by rw [h]; simp
      have hmodc : c.val % GRID ≠ 0 := by
        intro hz
        exact hne ((neighbor_west_none_iff c).mpr hz)
      have hvalpos : 0 < c.val := by
        by_cases hz : c.val = 0
        · exfalso; rw [hz] at hmodc; simp at hmodc
        · omega
      have heq : c'.val + 1 = c.val := by omega
      have hmod_ne : (c'.val + 1) % GRID ≠ 0 := by
        rw [heq]
        exact hmodc
      have hlt25 : c'.val + 1 < N_CELLS := by
        rw [heq]
        exact c.isLt
      simp only [neighbor, if_neg hmod_ne, Option.some.injEq]
      apply Fin.ext
      dsimp only [GRID, N_CELLS] at hlt25 ⊢
      rw [Nat.mod_eq_of_lt hlt25]
      exact heq
  | east =>
      change c'.neighbor .west = some c
      obtain ⟨hval, hrow, hcol⟩ := neighbor_east_some c c' h
      have hne : c.neighbor .east ≠ none := by rw [h]; simp
      have hmode : (c.val + 1) % GRID ≠ 0 := by
        intro hz
        exact hne ((neighbor_east_none_iff c).mpr hz)
      have heq : c'.val = c.val + 1 := hval
      have hmod_ne : c'.val % GRID ≠ 0 := by
        rw [heq]
        exact hmode
      simp only [neighbor, if_neg hmod_ne, Option.some.injEq]
      apply Fin.ext
      dsimp only [GRID] at hval ⊢
      omega

end Cell

/-! ## 30-bit masks and boundary bits -/

namespace Maze

theorem mod30_lt : MASK30 < 2 ^ 30 := by
  unfold MASK30
  exact Nat.sub_lt (Nat.two_pow_pos 30) (by decide)

theorem boundaryH_lt : BOUNDARY_H < 2 ^ 30 := by
  unfold BOUNDARY_H
  decide

theorem boundaryV_lt : BOUNDARY_V < 2 ^ 30 := by
  unfold BOUNDARY_V
  decide

theorem testBit_MASK30 (j : Nat) : MASK30.testBit j = decide (j < 30) := by
  unfold MASK30
  rw [Nat.testBit_two_pow_sub_one]

theorem bit_lt_two_pow30 {i : Nat} (h : i < 30) : bit i < 2 ^ 30 := by
  unfold bit
  exact Nat.pow_lt_pow_right (by decide) h

theorem testBit_false_of_ge30 {m : Nat} (hm : m < 2 ^ 30) {j : Nat} (hj : 30 ≤ j) :
    m.testBit j = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj)

theorem setBit30_lt (mask idx : Nat) (hm : mask < 2 ^ 30) (hi : idx < 30)
    (present : Bool) : setBit30 mask idx present < 2 ^ 30 := by
  unfold setBit30
  cases present
  · simp only [Bool.false_eq_true, if_false]
    apply Nat.and_lt_two_pow
    exact Nat.xor_lt_two_pow mod30_lt (bit_lt_two_pow30 hi)
  · simp only [if_true]
    exact Nat.or_lt_two_pow hm (bit_lt_two_pow30 hi)

theorem testBit_setBit30 (mask idx j : Nat) (hm : mask < 2 ^ 30)
    (hi : idx < 30) (present : Bool) :
    (setBit30 mask idx present).testBit j =
      if j = idx then present else mask.testBit j := by
  unfold setBit30
  simp only [bit]
  cases present with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [Nat.testBit_and, Nat.testBit_xor, testBit_MASK30, Nat.testBit_two_pow]
      by_cases hje : j = idx
      · subst j
        simp [hi]
      · have hidx : idx ≠ j := fun h => hje h.symm
        simp only [if_neg hje]
        by_cases hj : j < 30
        · simp [hj, hje, hidx]
        · have hmj : mask.testBit j = false := testBit_false_of_ge30 hm (by omega)
          have hnot : ¬ j < 30 := hj
          simp [hj, hnot, hje, hidx, hmj]
  | true =>
      simp only [if_true]
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hje : j = idx
      · subst j
        simp [hi]
      · have hidx : idx ≠ j := fun h => hje h.symm
        simp [hje, hidx]

theorem testBit_setBit30_ne (mask idx j : Nat) (hm : mask < 2 ^ 30)
    (hi : idx < 30) (present : Bool) (hne : j ≠ idx) :
    (setBit30 mask idx present).testBit j = mask.testBit j := by
  rw [testBit_setBit30 mask idx j hm hi present, if_neg hne]

theorem boundaryH_top (col : Nat) (h : col < 5) :
    BOUNDARY_H.testBit col = true := by
  have hcases : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 ∨ col = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

theorem boundaryH_bottom (col : Nat) (h : col < 5) :
    BOUNDARY_H.testBit (25 + col) = true := by
  have hcases : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 ∨ col = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

theorem boundaryV_left (row : Nat) (h : row < 5) :
    BOUNDARY_V.testBit (row * 6) = true := by
  have hcases : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

theorem boundaryV_right (row : Nat) (h : row < 5) :
    BOUNDARY_V.testBit (row * 6 + 5) = true := by
  have hcases : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

theorem testBit_or_of_right_true {a b j : Nat} (hb : b.testBit j = true) :
    (a ||| b).testBit j = true := by
  rw [Nat.testBit_or, hb]
  simp

theorem openMaze_inv : openMaze.Inv := by
  refine ⟨boundaryH_lt, boundaryV_lt, ?_⟩
  intro c d hb
  have hrow5 : c.row < 5 := by have h := c.row_lt; simpa [GRID] using h
  have hcol5 : c.col < 5 := by have h := c.col_lt; simpa [GRID] using h
  cases d with
  | north =>
      have hrow : c.row = 0 := by
        simpa [Cell.isBoundarySide] using hb
      simpa [openMaze, hasWall, GRID, hrow] using boundaryH_top c.col hcol5
  | south =>
      have hrow : c.row = 4 := by
        simpa [Cell.isBoundarySide] using hb
      have hidx : (c.row + 1) * GRID + c.col = 25 + c.col := by
        simp only [GRID, hrow]
      rw [show (openMaze.hasWall c .south) = BOUNDARY_H.testBit ((c.row + 1) * GRID + c.col) by rfl]
      rw [hidx]
      exact boundaryH_bottom c.col hcol5
  | west =>
      have hcol : c.col = 0 := by
        simpa [Cell.isBoundarySide] using hb
      have hidx : c.row * (GRID + 1) + c.col = c.row * 6 := by
        simp only [GRID, hcol]; omega
      rw [show (openMaze.hasWall c .west) = BOUNDARY_V.testBit (c.row * (GRID + 1) + c.col) by rfl]
      rw [hidx]
      exact boundaryV_left c.row hrow5
  | east =>
      have hcol : c.col = 4 := by
        simpa [Cell.isBoundarySide] using hb
      have hidx : c.row * (GRID + 1) + c.col + 1 = c.row * 6 + 5 := by
        simp only [GRID, hcol]
      rw [show (openMaze.hasWall c .east) = BOUNDARY_V.testBit (c.row * (GRID + 1) + c.col + 1) by rfl]
      rw [hidx]
      exact boundaryV_right c.row hrow5

theorem fromMasks_inv (h v : Nat) : (Maze.fromMasks h v).Inv := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.or_lt_two_pow (Nat.and_lt_two_pow h mod30_lt) boundaryH_lt
  · exact Nat.or_lt_two_pow (Nat.and_lt_two_pow v mod30_lt) boundaryV_lt
  · intro c d hb
    have hrow5 : c.row < 5 := by have h := c.row_lt; simpa [GRID] using h
    have hcol5 : c.col < 5 := by have h := c.col_lt; simpa [GRID] using h
    cases d with
    | north =>
        have hrow : c.row = 0 := by
          simpa [Cell.isBoundarySide] using hb
        have hidx : c.row * GRID + c.col = c.col := by
          simp only [GRID, hrow]; omega
        change (((h &&& H_MASK) ||| BOUNDARY_H).testBit (c.row * GRID + c.col)) = true
        rw [hidx]
        exact testBit_or_of_right_true (boundaryH_top c.col hcol5)
    | south =>
        have hrow : c.row = 4 := by
          simpa [Cell.isBoundarySide] using hb
        have hidx : (c.row + 1) * GRID + c.col = 25 + c.col := by
          simp only [GRID, hrow]
        change (((h &&& H_MASK) ||| BOUNDARY_H).testBit ((c.row + 1) * GRID + c.col)) = true
        rw [hidx]
        exact testBit_or_of_right_true (boundaryH_bottom c.col hcol5)
    | west =>
        have hcol : c.col = 0 := by
          simpa [Cell.isBoundarySide] using hb
        have hidx : c.row * (GRID + 1) + c.col = c.row * 6 := by
          simp only [GRID, hcol]; omega
        change (((v &&& V_MASK) ||| BOUNDARY_V).testBit (c.row * (GRID + 1) + c.col)) = true
        rw [hidx]
        exact testBit_or_of_right_true (boundaryV_left c.row hrow5)
    | east =>
        have hcol : c.col = 4 := by
          simpa [Cell.isBoundarySide] using hb
        have hidx : c.row * (GRID + 1) + c.col + 1 = c.row * 6 + 5 := by
          simp only [GRID, hcol]
        change (((v &&& V_MASK) ||| BOUNDARY_V).testBit (c.row * (GRID + 1) + c.col + 1)) = true
        rw [hidx]
        exact testBit_or_of_right_true (boundaryV_right c.row hrow5)

theorem setWall_inv {m : Maze} (hm : m.Inv) (cell : Cell) (dir : Direction)
    (present : Bool) : (m.setWall cell dir present).Inv := by
  rcases hm with ⟨hmh, hmv, hbd⟩
  cases dir with
  | north =>
      by_cases hguard : cell.row > 0
      · simp only [setWall, if_pos hguard]
        have hval := cell.val_eq_5
        have hrow := cell.row_lt
        have hcol := cell.col_lt
        dsimp only [GRID] at hval hrow hcol
        have hidxlt : cell.row * 5 + cell.col < 30 := by omega
        have hnewh := setBit30_lt m.horizontal (cell.row * 5 + cell.col) hmh hidxlt present
        refine ⟨hnewh, hmv, ?_⟩
        intro c d hb
        cases d with
        | east => exact hbd c .east hb
        | west => exact hbd c .west hb
        | north =>
            have hcrow : c.row = 0 := by simpa [Cell.isBoundarySide] using hb
            have hcv := c.val_eq_5
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hcv hcr hcc
            have hold := hbd c .north hb
            have hne : c.row * 5 + c.col ≠ cell.row * 5 + cell.col := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.horizontal (cell.row * 5 + cell.col)
              (c.row * 5 + c.col) hmh hidxlt present hne]
            simpa [hasWall] using hold
        | south =>
            have hcrow : c.row = 4 := by simpa [Cell.isBoundarySide] using hb
            have hcv := c.val_eq_5
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hcv hcr hcc hcrow
            have hold := hbd c .south hb
            have hne : (c.row + 1) * 5 + c.col ≠ cell.row * 5 + cell.col := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.horizontal (cell.row * 5 + cell.col)
              ((c.row + 1) * 5 + c.col) hmh hidxlt present hne]
            simpa [hasWall] using hold
      · simp only [setWall, if_neg hguard]
        exact ⟨hmh, hmv, hbd⟩
  | south =>
      by_cases hguard : cell.row + 1 < GRID
      · simp only [setWall, if_pos hguard]
        have hval := cell.val_eq_5
        have hrow := cell.row_lt
        have hcol := cell.col_lt
        dsimp only [GRID] at hval hrow hcol hguard
        have hidxlt : (cell.row + 1) * 5 + cell.col < 30 := by omega
        have hnewh := setBit30_lt m.horizontal ((cell.row + 1) * 5 + cell.col)
          hmh hidxlt present
        refine ⟨hnewh, hmv, ?_⟩
        intro c d hb
        cases d with
        | east => exact hbd c .east hb
        | west => exact hbd c .west hb
        | north =>
            have hcrow : c.row = 0 := by simpa [Cell.isBoundarySide] using hb
            have hcv := c.val_eq_5
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hcv hcr hcc hcrow
            have hold := hbd c .north hb
            have hne : c.row * 5 + c.col ≠ (cell.row + 1) * 5 + cell.col := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.horizontal ((cell.row + 1) * 5 + cell.col)
              (c.row * 5 + c.col) hmh hidxlt present hne]
            simpa [hasWall] using hold
        | south =>
            have hcrow : c.row = 4 := by simpa [Cell.isBoundarySide] using hb
            have hcv := c.val_eq_5
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hcv hcr hcc hcrow
            have hold := hbd c .south hb
            have hne : (c.row + 1) * 5 + c.col ≠ (cell.row + 1) * 5 + cell.col := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.horizontal ((cell.row + 1) * 5 + cell.col)
              ((c.row + 1) * 5 + c.col) hmh hidxlt present hne]
            simpa [hasWall] using hold
      · simp only [setWall, if_neg hguard]
        exact ⟨hmh, hmv, hbd⟩
  | west =>
      by_cases hguard : cell.col > 0
      · simp only [setWall, if_pos hguard]
        have hval := cell.val_eq_5
        have hrow := cell.row_lt
        have hcol := cell.col_lt
        dsimp only [GRID] at hval hrow hcol hguard
        have hidxlt : cell.row * 6 + cell.col < 30 := by omega
        have hnewv := setBit30_lt m.vertical (cell.row * 6 + cell.col) hmv hidxlt present
        refine ⟨hmh, hnewv, ?_⟩
        intro c d hb
        cases d with
        | north => exact hbd c .north hb
        | south => exact hbd c .south hb
        | west =>
            have hccol : c.col = 0 := by simpa [Cell.isBoundarySide] using hb
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hccol hcr hcc
            have hold := hbd c .west hb
            have hne : c.row * 6 + c.col ≠ cell.row * 6 + cell.col := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.vertical (cell.row * 6 + cell.col)
              (c.row * 6 + c.col) hmv hidxlt present hne]
            simpa [hasWall] using hold
        | east =>
            have hccol : c.col = 4 := by simpa [Cell.isBoundarySide] using hb
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hccol hcr hcc
            have hold := hbd c .east hb
            have hne : c.row * 6 + c.col + 1 ≠ cell.row * 6 + cell.col := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.vertical (cell.row * 6 + cell.col)
              (c.row * 6 + c.col + 1) hmv hidxlt present hne]
            simpa [hasWall] using hold
      · simp only [setWall, if_neg hguard]
        exact ⟨hmh, hmv, hbd⟩
  | east =>
      by_cases hguard : cell.col + 1 < GRID
      · simp only [setWall, if_pos hguard]
        have hval := cell.val_eq_5
        have hrow := cell.row_lt
        have hcol := cell.col_lt
        dsimp only [GRID] at hval hrow hcol hguard
        have hidxlt : cell.row * 6 + cell.col + 1 < 30 := by omega
        have hnewv := setBit30_lt m.vertical (cell.row * 6 + cell.col + 1)
          hmv hidxlt present
        refine ⟨hmh, hnewv, ?_⟩
        intro c d hb
        cases d with
        | north => exact hbd c .north hb
        | south => exact hbd c .south hb
        | west =>
            have hccol : c.col = 0 := by simpa [Cell.isBoundarySide] using hb
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hccol hcr hcc
            have hold := hbd c .west hb
            have hne : c.row * 6 + c.col ≠ cell.row * 6 + cell.col + 1 := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.vertical (cell.row * 6 + cell.col + 1)
              (c.row * 6 + c.col) hmv hidxlt present hne]
            simpa [hasWall] using hold
        | east =>
            have hccol : c.col = 4 := by simpa [Cell.isBoundarySide] using hb
            have hcr := c.row_lt
            have hcc := c.col_lt
            dsimp only [GRID] at hccol hcr hcc
            have hold := hbd c .east hb
            have hne : c.row * 6 + c.col + 1 ≠ cell.row * 6 + cell.col + 1 := by
              omega
            simp only [hasWall]
            rw [testBit_setBit30_ne m.vertical (cell.row * 6 + cell.col + 1)
              (c.row * 6 + c.col + 1) hmv hidxlt present hne]
            simpa [hasWall] using hold
      · simp only [setWall, if_neg hguard]
        exact ⟨hmh, hmv, hbd⟩

theorem toggleWall_inv {m : Maze} (hm : m.Inv) (cell : Cell) (dir : Direction) :
    (m.toggleWall cell dir).Inv :=
  setWall_inv hm cell dir (!m.hasWall cell dir)

theorem boundary_wall_stays {m : Maze} (hm : m.Inv) (cell : Cell) (dir : Direction)
    (present : Bool) (hb : cell.isBoundarySide dir = true) :
    (m.setWall cell dir present).hasWall cell dir = true :=
  (setWall_inv hm cell dir present).2.2 cell dir hb

theorem toggleWall_boundary_stays {m : Maze} (hm : m.Inv) (cell : Cell) (dir : Direction)
    (hb : cell.isBoundarySide dir = true) :
    (m.toggleWall cell dir).hasWall cell dir = true :=
  (toggleWall_inv hm cell dir).2.2 cell dir hb

theorem setWall_boundary_noop {m : Maze} (cell : Cell) (dir : Direction) (present : Bool)
    (hb : cell.isBoundarySide dir = true) :
    m.setWall cell dir present = m := by
  cases dir with
  | north =>
      have hrow : cell.row = 0 := by simpa [Cell.isBoundarySide] using hb
      simp [setWall, hrow]
  | south =>
      have hrow : cell.row = 4 := by simpa [Cell.isBoundarySide] using hb
      have : ¬ cell.row + 1 < GRID := by
        dsimp only [GRID] at hrow ⊢; omega
      simp [setWall, this]
  | west =>
      have hcol : cell.col = 0 := by simpa [Cell.isBoundarySide] using hb
      simp [setWall, hcol]
  | east =>
      have hcol : cell.col = 4 := by simpa [Cell.isBoundarySide] using hb
      have : ¬ cell.col + 1 < GRID := by
        dsimp only [GRID] at hcol ⊢; omega
      simp [setWall, this]

theorem setWall_interior_hasWall {m : Maze} (hm : m.Inv) (cell : Cell) (dir : Direction)
    (present : Bool) (hint : cell.isBoundarySide dir = false) :
    (m.setWall cell dir present).hasWall cell dir = present := by
  rcases hm with ⟨hmh, hmv, hbd⟩
  cases dir with
  | north =>
      have hrow : cell.row ≠ 0 := by
        intro h; simp [Cell.isBoundarySide, h] at hint
      have hguard : cell.row > 0 := by omega
      have hval := cell.val_eq_5
      have hcol := cell.col_lt
      dsimp only [GRID] at hval hcol
      have hidxlt : cell.row * 5 + cell.col < 30 := by
        have hr := cell.row_lt; dsimp only [GRID] at hr; omega
      simp only [setWall, if_pos hguard, hasWall]
      rw [testBit_setBit30 m.horizontal (cell.row * 5 + cell.col)
        (cell.row * 5 + cell.col) hmh hidxlt present]
      simp
  | south =>
      have hrow : cell.row ≠ 4 := by
        intro h; simp [Cell.isBoundarySide, h] at hint
      have hguard : cell.row + 1 < GRID := by
        have hr := cell.row_lt; dsimp only [GRID] at hr ⊢; omega
      have hval := cell.val_eq_5
      have hcol := cell.col_lt
      dsimp only [GRID] at hval hcol
      have hidxlt : (cell.row + 1) * 5 + cell.col < 30 := by
        have hr := cell.row_lt; dsimp only [GRID] at hr; omega
      simp only [setWall, if_pos hguard, hasWall]
      rw [testBit_setBit30 m.horizontal ((cell.row + 1) * 5 + cell.col)
        ((cell.row + 1) * 5 + cell.col) hmh hidxlt present]
      simp
  | west =>
      have hcol : cell.col ≠ 0 := by
        intro h; simp [Cell.isBoundarySide, h] at hint
      have hguard : cell.col > 0 := by omega
      have hrow := cell.row_lt
      have hcol' := cell.col_lt
      dsimp only [GRID] at hrow hcol'
      have hidxlt : cell.row * 6 + cell.col < 30 := by omega
      simp only [setWall, if_pos hguard, hasWall]
      rw [testBit_setBit30 m.vertical (cell.row * 6 + cell.col)
        (cell.row * 6 + cell.col) hmv hidxlt present]
      simp
  | east =>
      have hcol : cell.col ≠ 4 := by
        intro h; simp [Cell.isBoundarySide, h] at hint
      have hguard : cell.col + 1 < GRID := by
        have hc := cell.col_lt; dsimp only [GRID] at hc ⊢; omega
      have hrow := cell.row_lt
      have hcol' := cell.col_lt
      dsimp only [GRID] at hrow hcol'
      have hidxlt : cell.row * 6 + cell.col + 1 < 30 := by omega
      simp only [setWall, if_pos hguard, hasWall]
      rw [testBit_setBit30 m.vertical (cell.row * 6 + cell.col + 1)
        (cell.row * 6 + cell.col + 1) hmv hidxlt present]
      simp

theorem hasWall_neighbor_symm (m : Maze) (c c' : Cell) (d : Direction)
    (h : c.neighbor d = some c') :
    m.hasWall c d = m.hasWall c' d.opposite := by
  cases d with
  | north =>
      change m.hasWall c .north = m.hasWall c' .south
      obtain ⟨hval, hrow, hcol⟩ := Cell.neighbor_north_some c c' h
      have hne : c.neighbor .north ≠ none := by rw [h]; simp
      have hge : ¬ c.val < GRID := by
        intro hlt
        exact hne ((Cell.neighbor_north_none_iff c).mpr hlt)
      have hpos : 1 ≤ c.row := by
        have hrowne : c.row ≠ 0 := fun h0 => hge ((Cell.row_zero_iff c).mp h0)
        omega
      have hrowG : c'.row = c.row - 1 := by simpa [GRID] using hrow
      simp only [Maze.hasWall]
      congr 1
      dsimp only [GRID]
      omega
  | south =>
      change m.hasWall c .south = m.hasWall c' .north
      obtain ⟨hval, hrow, hcol⟩ := Cell.neighbor_south_some c c' h
      have hrowG : c'.row = c.row + 1 := by simpa [GRID] using hrow
      simp only [Maze.hasWall]
      congr 1
      dsimp only [GRID]
      omega
  | west =>
      change m.hasWall c .west = m.hasWall c' .east
      obtain ⟨hval, hrow, hcol⟩ := Cell.neighbor_west_some c c' h
      simp only [Maze.hasWall]
      congr 1
      dsimp only [GRID]
      omega
  | east =>
      change m.hasWall c .east = m.hasWall c' .west
      obtain ⟨hval, hrow, hcol⟩ := Cell.neighbor_east_some c c' h
      simp only [Maze.hasWall]
      congr 1
      dsimp only [GRID]
      omega

theorem neighbor_of_no_wall {m : Maze} (hm : m.Inv) {c : Cell} {d : Direction}
    (h : m.hasWall c d = false) : ∃ c', c.neighbor d = some c' := by
  have hb : c.isBoundarySide d = false := by
    cases hb : c.isBoundarySide d with
    | false => rfl
    | true =>
        have htrue := hm.2.2 c d hb
        rw [h] at htrue
        contradiction
  exact Cell.neighbor_some_of_not_boundary c d hb

theorem hasWall_false_neighbor {m : Maze} (hm : m.Inv) {c : Cell} {d : Direction}
    (h : m.hasWall c d = false) :
    ∃ c', c.neighbor d = some c' ∧ c'.neighbor d.opposite = some c ∧
      m.hasWall c' d.opposite = false := by
  obtain ⟨c', hc'⟩ := neighbor_of_no_wall hm h
  refine ⟨c', hc', Cell.neighbor_opposite_of_some c c' d hc', ?_⟩
  rw [← hasWall_neighbor_symm m c c' d hc']
  exact h

end Maze

/-! ## Machine invariant and mutator equations -/

namespace Theseus

@[simp] theorem action_direction_move (dir : Direction) :
    (Action.move dir).direction = dir := rfl

theorem status_running_of_ne_solved {s : Status} (h : s ≠ .solved) : s = .running := by
  cases s with
  | running => rfl
  | solved => exact False.elim (h rfl)

/-- Reachability invariant tying stored fields together.  Cell and direction
ranges are enforced by the `Fin 25` / inductive representations; the fields
below capture the non-structural consistency conditions. -/
structure Inv (t : Theseus) : Prop where
  mazeInv : t.maze.Inv
  entryLockSome : t.entryLock = true → ∃ d, t.entry = some d
  justEnteredLock : t.justEntered = true → t.entryLock = true
  solvedAtGoal : t.status = .solved → t.pos = t.goal
  exploreGoalMovesZero : t.mode = .explore → t.goalMoves = 0

theorem withTurn_eq (maze : Maze) (start goal : Cell) (turn : TurnDirection) :
    Theseus.withTurn maze start goal turn =
      { maze := maze
        memory := fun _ => .east
        pos := start
        heading := .east
        goal := goal
        mode := .explore
        entry := none
        entryLock := false
        justEntered := false
        goalMoves := 0
        runMoves := 0
        status := .running
        turn := turn } := rfl

theorem new_eq (maze : Maze) (start goal : Cell) :
    Theseus.new maze start goal = Theseus.withTurn maze start goal .clockwise := rfl

theorem startRun_eq (t : Theseus) (start : Cell) (mode : Mode) :
    t.startRun start mode =
      { t with
          pos := start
          heading := .east
          mode := mode
          entry := none
          entryLock := false
          justEntered := false
          goalMoves := 0
          runMoves := 0
          status := .running } := rfl

theorem startExplore_eq (t : Theseus) (start : Cell) :
    t.startExplore start =
      { t with
          pos := start
          heading := .east
          mode := .explore
          entry := none
          entryLock := false
          justEntered := false
          goalMoves := 0
          runMoves := 0
          status := .running } := rfl

theorem startGoalRun_eq (t : Theseus) (start : Cell) :
    t.startGoalRun start =
      { t with
          pos := start
          heading := .east
          mode := .goal
          entry := none
          entryLock := false
          justEntered := false
          goalMoves := 0
          runMoves := 0
          status := .running } := rfl

theorem placeMouse_eq (t : Theseus) (cell : Cell) :
    t.placeMouse cell =
      { t with
          pos := cell
          heading := t.memory cell
          entry := none
          entryLock := false
          justEntered := false
          goalMoves := 0
          runMoves := 0
          status := .running } := rfl

theorem resetMemory_eq (t : Theseus) (direction : Direction) :
    t.resetMemory direction = { t with memory := fun _ => direction } := rfl

theorem setWall_eq (t : Theseus) (cell : Cell) (dir : Direction) (present : Bool) :
    t.setWall cell dir present = { t with maze := t.maze.setWall cell dir present } := rfl

theorem toggleWall_eq (t : Theseus) (cell : Cell) (dir : Direction) :
    t.toggleWall cell dir = { t with maze := t.maze.toggleWall cell dir } := rfl

theorem setGoal_eq (t : Theseus) (goal : Cell) :
    t.setGoal goal = { t with goal := goal, status := .running } := rfl

theorem setTurnDirection_eq (t : Theseus) (turn : TurnDirection) :
    t.setTurnDirection turn = { t with turn := turn } := rfl

theorem setMemory_eq (t : Theseus) (cell : Cell) (direction : Direction) :
    t.setMemory cell direction =
      { t with memory := setMemoryValue t.memory cell direction } := rfl

theorem withTurn_inv {maze : Maze} (hm : maze.Inv) (start goal : Cell)
    (turn : TurnDirection) : (Theseus.withTurn maze start goal turn).Inv := by
  refine ⟨hm, ?_, ?_, ?_, ?_⟩ <;> simp [Theseus.withTurn]

theorem new_inv {maze : Maze} (hm : maze.Inv) (start goal : Cell) :
    (Theseus.new maze start goal).Inv :=
  withTurn_inv hm start goal .clockwise

theorem startRun_inv {t : Theseus} (h : t.Inv) (start : Cell) (mode : Mode) :
    (t.startRun start mode).Inv := by
  refine ⟨h.mazeInv, ?_, ?_, ?_, ?_⟩ <;> simp [Theseus.startRun]

theorem startExplore_inv {t : Theseus} (h : t.Inv) (start : Cell) :
    (t.startExplore start).Inv :=
  startRun_inv h start .explore

theorem startGoalRun_inv {t : Theseus} (h : t.Inv) (start : Cell) :
    (t.startGoalRun start).Inv :=
  startRun_inv h start .goal

theorem placeMouse_inv {t : Theseus} (h : t.Inv) (cell : Cell) :
    (t.placeMouse cell).Inv := by
  refine ⟨h.mazeInv, ?_, ?_, ?_, ?_⟩ <;> simp [Theseus.placeMouse]

theorem resetMemory_inv {t : Theseus} (h : t.Inv) (direction : Direction) :
    (t.resetMemory direction).Inv := by
  refine ⟨h.mazeInv, h.entryLockSome, h.justEnteredLock, h.solvedAtGoal,
    h.exploreGoalMovesZero⟩

theorem setWall_inv_t {t : Theseus} (h : t.Inv) (cell : Cell) (dir : Direction)
    (present : Bool) : (t.setWall cell dir present).Inv := by
  refine ⟨Maze.setWall_inv h.mazeInv cell dir present, h.entryLockSome,
    h.justEnteredLock, h.solvedAtGoal, h.exploreGoalMovesZero⟩

theorem toggleWall_inv_t {t : Theseus} (h : t.Inv) (cell : Cell) (dir : Direction) :
    (t.toggleWall cell dir).Inv := by
  refine ⟨Maze.toggleWall_inv h.mazeInv cell dir, h.entryLockSome,
    h.justEnteredLock, h.solvedAtGoal, h.exploreGoalMovesZero⟩

theorem setGoal_inv {t : Theseus} (h : t.Inv) (goal : Cell) :
    (t.setGoal goal).Inv := by
  refine ⟨h.mazeInv, h.entryLockSome, h.justEnteredLock, ?_, h.exploreGoalMovesZero⟩
  intro hs
  simp [Theseus.setGoal] at hs

theorem setTurnDirection_inv {t : Theseus} (h : t.Inv) (turn : TurnDirection) :
    (t.setTurnDirection turn).Inv := by
  refine ⟨h.mazeInv, h.entryLockSome, h.justEnteredLock, h.solvedAtGoal,
    h.exploreGoalMovesZero⟩

theorem setMemory_inv {t : Theseus} (h : t.Inv) (cell : Cell) (direction : Direction) :
    (t.setMemory cell direction).Inv := by
  refine ⟨h.mazeInv, h.entryLockSome, h.justEnteredLock, h.solvedAtGoal,
    h.exploreGoalMovesZero⟩

/-- Exact solved-state behavior: no-op with an invalid result. -/
theorem apply_solved (t : Theseus) (hstatus : t.status = .solved)
    (a : Action) :
    t.apply a =
      (t,
        { valid := false
          moved := false
          bumped := false
          reachedGoal := false
          timedOut := false
          fromCell := t.pos
          toCell := t.pos
          direction := a.direction
          mode := t.mode
          status := t.status }) := by
  cases a with
  | move dir => simp [Theseus.apply, hstatus]

/-- Exact wall-hit transition for a running machine. -/
theorem apply_bump (t : Theseus) (hrun : t.status = .running) (dir : Direction)
    (hwall : t.maze.hasWall t.pos dir = true) :
    let t' :=
      { t with
          heading := dir
          memory := setMemoryValue t.memory t.pos (dir.turn t.turn)
          justEntered := false }
    t.apply (.move dir) =
      (t',
        { valid := true
          moved := false
          bumped := true
          reachedGoal := false
          timedOut := false
          fromCell := t.pos
          toCell := t.pos
          direction := dir
          mode := t.mode
          status := t.status }) := by
  simp [Theseus.apply, action_direction_move, hrun, hwall]

/-- Exact successful-move transition for a running machine. -/
theorem apply_move (t : Theseus) (hrun : t.status = .running) (dir : Direction)
    (hopen : t.maze.hasWall t.pos dir = false) (to : Cell)
    (hto : t.pos.neighbor dir = some to) :
    let reached : Bool := decide (to = t.goal)
    let t' : Theseus :=
      { t with
          pos := to
          heading := dir
          memory := setMemoryValue t.memory t.pos dir
          entry := some dir.opposite
          entryLock := true
          justEntered := true
          runMoves := t.runMoves + 1
          goalMoves := if t.mode = .goal then t.goalMoves + 1 else t.goalMoves
          status := if reached then .solved else .running }
    t.apply (.move dir) =
      (t',
        { valid := true
          moved := true
          bumped := false
          reachedGoal := reached
          timedOut := false
          fromCell := t.pos
          toCell := to
          direction := dir
          mode := t.mode
          status := t'.status }) := by
  simp [Theseus.apply, action_direction_move, hrun, hopen, hto]
  by_cases hg : to = t.goal <;> simp [hg]

theorem apply_inv {t : Theseus} (h : t.Inv) (a : Action) : (t.apply a).1.Inv := by
  cases a with
  | move dir =>
      by_cases hs : t.status = .solved
      · have hres := apply_solved t hs (.move dir)
        rw [hres]
        exact h
      · have hrun : t.status = .running := status_running_of_ne_solved hs
        by_cases hw : t.maze.hasWall t.pos dir = true
        · have hres := apply_bump t hrun dir hw
          rw [hres]
          dsimp only
          refine ⟨h.mazeInv, h.entryLockSome, ?_, h.solvedAtGoal, h.exploreGoalMovesZero⟩
          simp
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          obtain ⟨to, hto, _, _⟩ := Maze.hasWall_false_neighbor h.mazeInv hwfalse
          have hres := apply_move t hrun dir hwfalse to hto
          rw [hres]
          dsimp only
          by_cases hg : to = t.goal
          · simp only [hg, decide_true, ite_true]
            refine ⟨h.mazeInv, (fun _ => ⟨dir.opposite, rfl⟩), ?_, ?_, ?_⟩
            · intro hje; rfl
            · intro hs'
              rfl
            · intro hm
              have hm' : t.mode = .explore := by simpa using hm
              simp [hm', h.exploreGoalMovesZero hm']
          · simp only [hg, decide_false, Bool.false_eq_true, ite_false]
            refine ⟨h.mazeInv, (fun _ => ⟨dir.opposite, rfl⟩), ?_, ?_, ?_⟩
            · intro hje; rfl
            · intro hs'
              simp at hs'
            · intro hm
              have hm' : t.mode = .explore := by simpa using hm
              simp [hm', h.exploreGoalMovesZero hm']

/-- `apply` never changes the mode. -/
theorem apply_mode (t : Theseus) (a : Action) : (t.apply a).1.mode = t.mode := by
  cases a with
  | move dir =>
      by_cases hs : t.status = .solved
      · rw [apply_solved t hs (.move dir)]
      · have hrun : t.status = .running := status_running_of_ne_solved hs
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          simp [Theseus.apply, action_direction_move, hrun, hwfalse]
          split <;> rfl

/-- `apply` never changes the goal. -/
theorem apply_goal (t : Theseus) (a : Action) : (t.apply a).1.goal = t.goal := by
  cases a with
  | move dir =>
      by_cases hs : t.status = .solved
      · rw [apply_solved t hs (.move dir)]
      · have hrun : t.status = .running := status_running_of_ne_solved hs
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          simp [Theseus.apply, action_direction_move, hrun, hwfalse]
          split <;> rfl

/-- `apply` never changes the maze. -/
theorem apply_maze (t : Theseus) (a : Action) : (t.apply a).1.maze = t.maze := by
  cases a with
  | move dir =>
      by_cases hs : t.status = .solved
      · rw [apply_solved t hs (.move dir)]
      · have hrun : t.status = .running := status_running_of_ne_solved hs
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          simp [Theseus.apply, action_direction_move, hrun, hwfalse]
          split <;> rfl

/-- `apply` never changes the configured turn direction. -/
theorem apply_turn (t : Theseus) (a : Action) : (t.apply a).1.turn = t.turn := by
  cases a with
  | move dir =>
      by_cases hs : t.status = .solved
      · rw [apply_solved t hs (.move dir)]
      · have hrun : t.status = .running := status_running_of_ne_solved hs
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          simp [Theseus.apply, action_direction_move, hrun, hwfalse]
          split <;> rfl

/-- Wall-hit memory update: the entered cell's chosen direction is rotated. -/
theorem apply_bump_memory (t : Theseus) (hrun : t.status = .running) (dir : Direction)
    (hwall : t.maze.hasWall t.pos dir = true) :
    let t' := (t.apply (.move dir)).1
    t'.memory t.pos = (dir.turn t.turn) ∧
      (∀ cell : Cell, cell ≠ t.pos → t'.memory cell = t.memory cell) ∧
      t'.pos = t.pos ∧ t'.heading = dir ∧ t'.justEntered = false ∧
      t'.entry = t.entry ∧ t'.entryLock = t.entryLock ∧
      t'.goalMoves = t.goalMoves ∧ t'.runMoves = t.runMoves ∧
      t'.mode = t.mode ∧ t'.status = t.status ∧
      t'.maze = t.maze ∧ t'.goal = t.goal ∧ t'.turn = t.turn := by
  rw [apply_bump t hrun dir hwall]
  dsimp only
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [setMemoryValue]
  · intro cell hne
    simp [setMemoryValue, hne]

/-- Successful-exit memory update: the chosen direction is stored. -/
theorem apply_move_memory (t : Theseus) (hrun : t.status = .running) (dir : Direction)
    (hopen : t.maze.hasWall t.pos dir = false) (to : Cell)
    (hto : t.pos.neighbor dir = some to) :
    let t' := (t.apply (.move dir)).1
    t'.memory t.pos = dir ∧
      (∀ cell : Cell, cell ≠ t.pos → t'.memory cell = t.memory cell) ∧
      t'.pos = to ∧ t'.heading = dir ∧
      t'.entry = some dir.opposite ∧ t'.entryLock = true ∧ t'.justEntered = true ∧
      t'.runMoves = t.runMoves + 1 ∧
      t'.goalMoves = (if t.mode = .goal then t.goalMoves + 1 else t.goalMoves) ∧
      t'.mode = t.mode ∧
      t'.status = (if decide (to = t.goal) then .solved else .running) ∧
      t'.maze = t.maze ∧ t'.goal = t.goal ∧ t'.turn = t.turn := by
  rw [apply_move t hrun dir hopen to hto]
  dsimp only
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  · simp [setMemoryValue]
  · intro cell hne
    simp [setMemoryValue, hne]
  · by_cases hg : to = t.goal <;> simp [hg]

/-- For a running machine, exactly one of `moved`/`bumped`/`timedOut` is set
on `apply` (indeed `timedOut` is always false and one of moved/bumped is true). -/
theorem apply_result_kind (t : Theseus) (a : Action) :
    (if (t.apply a).2.moved then 1 else 0) +
      (if (t.apply a).2.bumped then 1 else 0) +
      (if (t.apply a).2.timedOut then 1 else 0) =
    if t.status = .running then 1 else 0 := by
  cases a with
  | move dir =>
      by_cases hs : t.status = .solved
      · rw [apply_solved t hs (.move dir)]
        simp [hs]
      · have hrun : t.status = .running := status_running_of_ne_solved hs
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
          simp [hrun]
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          simp [Theseus.apply, action_direction_move, hrun, hwfalse]

/-- Solved absorption: applying any action after reaching the goal leaves the
state fixed and returns `valid = false`. -/
theorem apply_solved_absorb (t : Theseus) (hstatus : t.status = .solved)
    (a : Action) :
    (t.apply a).1 = t ∧ (t.apply a).2.valid = false ∧
      (t.apply a).2.moved = false ∧ (t.apply a).2.bumped = false ∧
      (t.apply a).2.reachedGoal = false ∧ (t.apply a).2.timedOut = false := by
  rw [apply_solved t hstatus a]
  simp

/-- Exact autopilot behavior on a solved machine. -/
theorem autopilot_solved (t : Theseus) (hstatus : t.status = .solved) :
    t.autopilotStep = none := by
  simp [Theseus.autopilotStep, hstatus]

/-- Exact goal-mode timeout transition. -/
theorem autopilot_timeout (t : Theseus) (hrun : t.status = .running)
    (hmode : t.mode = .goal) (hgm : t.goalMoves > GOAL_TIMEOUT) :
    let t' := { t with mode := .explore, goalMoves := 0, justEntered := false }
    t.autopilotStep =
      some (t',
        { valid := true
          moved := false
          bumped := false
          reachedGoal := false
          timedOut := true
          fromCell := t.pos
          toCell := t.pos
          direction := t.heading
          mode := .explore
          status := .running }) := by
  simp [Theseus.autopilotStep, hrun, hmode, hgm]

/-- Exact non-timeout autopilot transition: the historical explore/goal
selection followed by `apply`. -/
theorem autopilot_normal (t : Theseus) (hrun : t.status = .running)
    (hno : ¬ (t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT)) :
    let t1 := { t with entryLock := t.autopilotNextEntryLock, justEntered := false }
    t.autopilotStep = some (t1.apply (.move t.autopilotOutdir)) := by
  simp only [Theseus.autopilotStep, hrun]
  rw [if_neg (by decide : ¬ (Status.running = Status.solved))]
  rw [if_neg hno]

/-- Autopilot returns `none` exactly when the machine is solved. -/
theorem autopilot_none_solved (t : Theseus) (h : t.autopilotStep = none) :
    t.status = .solved := by
  by_cases hs : t.status = .solved
  · exact hs
  · have hrun : t.status = .running := status_running_of_ne_solved hs
    by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
    · rw [autopilot_timeout t hrun ht.1 ht.2] at h
      simp at h
    · rw [autopilot_normal t hrun ht] at h
      simp at h


/-- Base direction used by autopilot: explore-mode first entry turns once. -/
theorem autopilotBase_eq (t : Theseus) :
    t.autopilotBase =
      (if t.mode = .explore ∧ t.justEntered = true then
        (t.memory t.pos).turn t.turn
      else t.memory t.pos) := rfl

theorem autopilotBase_explore_entered (t : Theseus)
    (hm : t.mode = .explore) (hj : t.justEntered = true) :
    t.autopilotBase = (t.memory t.pos).turn t.turn := by
  simp [Theseus.autopilotBase, hm, hj]

theorem autopilotBase_otherwise (t : Theseus)
    (h : ¬ (t.mode = .explore ∧ t.justEntered = true)) :
    t.autopilotBase = t.memory t.pos := by
  simp [Theseus.autopilotBase, h]

theorem autopilot_selection_unlocked (t : Theseus) (h : t.entryLock = false) :
    t.autopilotOutdir = t.autopilotBase ∧ t.autopilotNextEntryLock = false := by
  simp [Theseus.autopilotOutdir, Theseus.autopilotNextEntryLock,
    Theseus.autopilotOutAndLock, h]

theorem autopilot_selection_locked_none (t : Theseus)
    (hL : t.entryLock = true) (hN : t.entry = none) :
    t.autopilotOutdir = t.autopilotBase ∧ t.autopilotNextEntryLock = true := by
  simp [Theseus.autopilotOutdir, Theseus.autopilotNextEntryLock,
    Theseus.autopilotOutAndLock, hL, hN]

theorem autopilot_selection_match (t : Theseus) (entry : Direction)
    (hL : t.entryLock = true) (hE : t.entry = some entry)
    (hM : t.autopilotBase = entry) :
    t.autopilotOutdir = t.autopilotBase.turn t.turn ∧
      t.autopilotNextEntryLock = false := by
  simp [Theseus.autopilotOutdir, Theseus.autopilotNextEntryLock,
    Theseus.autopilotOutAndLock, hL, hE, hM]

theorem autopilot_selection_mismatch (t : Theseus) (entry : Direction)
    (hL : t.entryLock = true) (hE : t.entry = some entry)
    (hM : t.autopilotBase ≠ entry) :
    t.autopilotOutdir = t.autopilotBase ∧ t.autopilotNextEntryLock = true := by
  simp [Theseus.autopilotOutdir, Theseus.autopilotNextEntryLock,
    Theseus.autopilotOutAndLock, hL, hE, hM]

theorem apply_timedOut_false (t : Theseus) (a : Action) :
    (t.apply a).2.timedOut = false := by
  cases a with
  | move dir =>
      by_cases hs : t.status = .solved
      · rw [apply_solved t hs (.move dir)]
      · have hrun : t.status = .running := status_running_of_ne_solved hs
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          simp [Theseus.apply, action_direction_move, hrun, hwfalse]

/-- Running `apply` result classification: either a successful move or a wall
bump, never both and never a timeout. -/
theorem apply_running_cases (t : Theseus) (hrun : t.status = .running) (a : Action) :
    ((t.apply a).2.moved = true ∧ (t.apply a).2.bumped = false ∧
      (t.apply a).2.timedOut = false) ∨
    ((t.apply a).2.moved = false ∧ (t.apply a).2.bumped = true ∧
      (t.apply a).2.timedOut = false) := by
  cases a with
  | move dir =>
      by_cases hw : t.maze.hasWall t.pos dir = true
      · right
        rw [apply_bump t hrun dir hw]
        simp
      · left
        have hwfalse : t.maze.hasWall t.pos dir = false := by
          cases hval : t.maze.hasWall t.pos dir <;> simp_all
        simp [Theseus.apply, action_direction_move, hrun, hwfalse]

/-- A running `apply` sets `justEntered` exactly when it moves. -/
theorem apply_running_justEntered_eq_moved (t : Theseus) (hrun : t.status = .running)
    (a : Action) :
    (t.apply a).1.justEntered = (t.apply a).2.moved := by
  cases a with
  | move dir =>
      by_cases hw : t.maze.hasWall t.pos dir = true
      · rw [apply_bump t hrun dir hw]
      · have hwfalse : t.maze.hasWall t.pos dir = false := by
          cases hval : t.maze.hasWall t.pos dir <;> simp_all
        simp [Theseus.apply, action_direction_move, hrun, hwfalse]
        split <;> rfl

/-- In goal mode, a running `apply` either bumps (counter unchanged) or moves
(counter increments by one). -/
theorem apply_running_goalMoves (t : Theseus) (h : t.Inv)
    (hrun : t.status = .running) (hmode : t.mode = .goal) (a : Action) :
    (t.apply a).1.mode = .goal ∧
      ((t.apply a).2.moved = true →
        (t.apply a).1.goalMoves = t.goalMoves + 1) ∧
      ((t.apply a).2.bumped = true →
        (t.apply a).1.goalMoves = t.goalMoves) ∧
      ((t.apply a).2.moved = true ∨ (t.apply a).2.bumped = true) := by
  cases a with
  | move dir =>
      by_cases hw : t.maze.hasWall t.pos dir = true
      · rw [apply_bump t hrun dir hw]
        simp [hmode]
      · have hwfalse : t.maze.hasWall t.pos dir = false := by
          cases hval : t.maze.hasWall t.pos dir <;> simp_all
        obtain ⟨to, hto, _, _⟩ := Maze.hasWall_false_neighbor h.mazeInv hwfalse
        rw [apply_move t hrun dir hwfalse to hto]
        dsimp only
        by_cases hg : to = t.goal
        · simp [hmode, hg]
        · simp [hmode, hg]

/-- In goal mode, one running `apply` leaves `goalMoves ≤ 25` when it started
at most 24 (or in explore mode, where the invariant keeps it at zero). -/
theorem apply_goalMoves_le (t : Theseus) (h : t.Inv) (hrun : t.status = .running)
    (hmode : t.mode = .goal → t.goalMoves ≤ GOAL_TIMEOUT) (a : Action) :
    (t.apply a).1.goalMoves ≤ GOAL_TIMEOUT + 1 := by
  cases a with
  | move dir =>
      by_cases hm : t.mode = .goal
      · have hle : t.goalMoves ≤ GOAL_TIMEOUT := hmode hm
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
          simp only [hm, ite_true]
          omega
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          obtain ⟨to, hto, _, _⟩ := Maze.hasWall_false_neighbor h.mazeInv hwfalse
          rw [apply_move t hrun dir hwfalse to hto]
          dsimp only
          by_cases hg : to = t.goal <;> simp [hm, hg] <;> omega
      · have hmode' : t.mode = .explore := by
          cases hmt : t.mode with
          | explore => rfl
          | goal => exact False.elim (hm hmt)
        have hzero := h.exploreGoalMovesZero hmode'
        by_cases hw : t.maze.hasWall t.pos dir = true
        · rw [apply_bump t hrun dir hw]
          simp [hm, hzero, GOAL_TIMEOUT]
        · have hwfalse : t.maze.hasWall t.pos dir = false := by
            cases hval : t.maze.hasWall t.pos dir <;> simp_all
          obtain ⟨to, hto, _, _⟩ := Maze.hasWall_false_neighbor h.mazeInv hwfalse
          rw [apply_move t hrun dir hwfalse to hto]
          dsimp only
          by_cases hg : to = t.goal <;> simp [hm, hg, hzero, GOAL_TIMEOUT]

/-- The state built by the non-timeout autopilot selection preserves `Inv`. -/
theorem autopilot_selected_inv {t : Theseus} (h : t.Inv) :
    ({ t with entryLock := t.autopilotNextEntryLock, justEntered := false }).Inv := by
  refine ⟨h.mazeInv, ?_, ?_, ?_, ?_⟩
  · intro hlock
    by_cases hL : t.entryLock = true
    · cases he : t.entry with
      | none =>
          have hnone := h.entryLockSome hL
          rcases hnone with ⟨d, hd⟩
          rw [he] at hd
          simp at hd
      | some entry =>
          by_cases hM : t.autopilotBase = entry
          · have hsel := autopilot_selection_match t entry hL he hM
            rw [hsel.2] at hlock
            simp at hlock
          · exact ⟨entry, by simpa using he⟩
    · have hLfalse : t.entryLock = false := by
        cases hval : t.entryLock with
        | false => rfl
        | true => exact False.elim (hL hval)
      have hsel := autopilot_selection_unlocked t hLfalse
      rw [hsel.2] at hlock
      simp at hlock
  · simp
  · intro hs'
    exact h.solvedAtGoal hs'
  · intro hm
    exact h.exploreGoalMovesZero hm

/-- Timeout fires exactly for running goal-mode states whose entry counter is
strictly greater than `GOAL_TIMEOUT` (24). -/
theorem autopilot_timedOut_iff (t : Theseus) (t' : Theseus) (r : StepResult)
    (h : t.autopilotStep = some (t', r)) :
    r.timedOut = true ↔ t.status = .running ∧ t.mode = .goal ∧
      t.goalMoves > GOAL_TIMEOUT := by
  constructor
  · intro hto
    by_cases hs : t.status = .solved
    · rw [autopilot_solved t hs] at h
      simp at h
    · have hrun : t.status = .running := status_running_of_ne_solved hs
      by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
      · exact ⟨hrun, ht.1, ht.2⟩
      · rw [autopilot_normal t hrun ht] at h
        have hp := Option.some.inj h
        have hcomp := congrArg (fun p : Theseus × StepResult => p.2.timedOut) hp
        rw [apply_timedOut_false] at hcomp
        rw [← hcomp] at hto
        simp at hto
  · intro hcond
    rw [autopilot_timeout t hcond.1 hcond.2.1 hcond.2.2] at h
    have hp := Option.some.inj h
    have hcomp := congrArg (fun p : Theseus × StepResult => p.2.timedOut) hp
    exact hcomp.symm

/-- Autopilot invariant preservation. -/
theorem autopilotStep_inv {t : Theseus} (h : t.Inv) {t' : Theseus} {r : StepResult}
    (hstep : t.autopilotStep = some (t', r)) : t'.Inv := by
  by_cases hs : t.status = .solved
  · rw [autopilot_solved t hs] at hstep
    simp at hstep
  · have hrun : t.status = .running := status_running_of_ne_solved hs
    by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
    · rw [autopilot_timeout t hrun ht.1 ht.2] at hstep
      have hp := Option.some.inj hstep
      have ht' : t' = { t with mode := .explore, goalMoves := 0, justEntered := false } :=
        (congrArg Prod.fst hp).symm
      rw [ht']
      refine ⟨h.mazeInv, h.entryLockSome, ?_, ?_, ?_⟩
      · simp
      · intro hsolved
        simp [hrun] at hsolved
      · intro hm
        rfl
    · rw [autopilot_normal t hrun ht] at hstep
      have hp := Option.some.inj hstep
      have ht' : t' =
          (({ t with entryLock := t.autopilotNextEntryLock, justEntered := false }).apply
            (.move t.autopilotOutdir)).1 :=
        (congrArg Prod.fst hp).symm
      rw [ht']
      exact apply_inv (autopilot_selected_inv h) _

/-- Any `autopilotStep` result has exactly one of `moved`, `bumped`, or
`timedOut` set. -/
theorem autopilot_result_kind (t : Theseus) {t' : Theseus} {r : StepResult}
    (h : t.autopilotStep = some (t', r)) :
    (if r.moved then 1 else 0) + (if r.bumped then 1 else 0) +
      (if r.timedOut then 1 else 0) = 1 := by
  by_cases hs : t.status = .solved
  · rw [autopilot_solved t hs] at h
    simp at h
  · have hrun : t.status = .running := status_running_of_ne_solved hs
    by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
    · rw [autopilot_timeout t hrun ht.1 ht.2] at h
      have hp := Option.some.inj h
      have hr : r =
          { valid := true, moved := false, bumped := false, reachedGoal := false,
            timedOut := true, fromCell := t.pos, toCell := t.pos,
            direction := t.heading, mode := .explore, status := .running } :=
        (congrArg Prod.snd hp).symm
      rw [hr]
      rfl
    · rw [autopilot_normal t hrun ht] at h
      have hp := Option.some.inj h
      let t1 : Theseus := { t with entryLock := t.autopilotNextEntryLock, justEntered := false }
      have hr : r = (t1.apply (.move t.autopilotOutdir)).2 := by
        have := (congrArg Prod.snd hp).symm
        simpa [t1] using this
      rw [hr]
      have ht1run : t1.status = .running := by simp [t1, hrun]
      have hc := apply_running_cases t1 ht1run (.move t.autopilotOutdir)
      rcases hc with ⟨hmv, hb, hto⟩ | ⟨hmv, hb, hto⟩
      · simp [hmv, hb, hto]
      · simp [hmv, hb, hto]

/-- A successful autopilot step sets `justEntered` exactly when it moved. -/
theorem autopilot_justEntered_eq_moved (t : Theseus) {t' : Theseus} {r : StepResult}
    (h : t.autopilotStep = some (t', r)) : t'.justEntered = r.moved := by
  by_cases hs : t.status = .solved
  · rw [autopilot_solved t hs] at h
    simp at h
  · have hrun : t.status = .running := status_running_of_ne_solved hs
    by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
    · rw [autopilot_timeout t hrun ht.1 ht.2] at h
      have hp := Option.some.inj h
      have ht' : t' = { t with mode := .explore, goalMoves := 0, justEntered := false } :=
        (congrArg Prod.fst hp).symm
      have hr : r =
          { valid := true, moved := false, bumped := false, reachedGoal := false,
            timedOut := true, fromCell := t.pos, toCell := t.pos,
            direction := t.heading, mode := .explore, status := .running } :=
        (congrArg Prod.snd hp).symm
      rw [ht', hr]
    · rw [autopilot_normal t hrun ht] at h
      have hp := Option.some.inj h
      have ht' : t' =
          (({ t with entryLock := t.autopilotNextEntryLock, justEntered := false }).apply
            (.move t.autopilotOutdir)).1 := (congrArg Prod.fst hp).symm
      have hr : r =
          (({ t with entryLock := t.autopilotNextEntryLock, justEntered := false }).apply
            (.move t.autopilotOutdir)).2 := (congrArg Prod.snd hp).symm
      rw [ht', hr]
      apply apply_running_justEntered_eq_moved
      simp [hrun]

/-- Mode transition under autopilot: timeout switches Goal -> Explore; all
other steps keep the mode fixed. -/
theorem autopilot_step_mode (t : Theseus) {t' : Theseus} {r : StepResult}
    (h : t.autopilotStep = some (t', r)) :
    (r.timedOut = true ∧ t'.mode = .explore ∧ t.mode = .goal) ∨
      (r.timedOut = false ∧ t'.mode = t.mode) := by
  by_cases hs : t.status = .solved
  · rw [autopilot_solved t hs] at h
    simp at h
  · have hrun : t.status = .running := status_running_of_ne_solved hs
    by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
    · rw [autopilot_timeout t hrun ht.1 ht.2] at h
      have hp := Option.some.inj h
      have ht' : t' = { t with mode := .explore, goalMoves := 0, justEntered := false } :=
        (congrArg Prod.fst hp).symm
      have hr : r =
          { valid := true, moved := false, bumped := false, reachedGoal := false,
            timedOut := true, fromCell := t.pos, toCell := t.pos,
            direction := t.heading, mode := .explore, status := .running } :=
        (congrArg Prod.snd hp).symm
      rw [ht', hr]
      exact Or.inl ⟨rfl, rfl, ht.1⟩
    · rw [autopilot_normal t hrun ht] at h
      have hp := Option.some.inj h
      have ht' : t' =
          (({ t with entryLock := t.autopilotNextEntryLock, justEntered := false }).apply
            (.move t.autopilotOutdir)).1 := (congrArg Prod.fst hp).symm
      have hr : r =
          (({ t with entryLock := t.autopilotNextEntryLock, justEntered := false }).apply
            (.move t.autopilotOutdir)).2 := (congrArg Prod.snd hp).symm
      rw [ht', hr]
      refine Or.inr ⟨apply_timedOut_false _ _, ?_⟩
      exact apply_mode _ _

/-- Goal-mode progression: timeout resets the counter to zero in Explore;
otherwise a move increments it by one and a bump leaves it unchanged. -/
theorem autopilot_goal_progress (t : Theseus) (h : t.Inv)
    (hrun : t.status = .running) (hmode : t.mode = .goal)
    {t' : Theseus} {r : StepResult} (hstep : t.autopilotStep = some (t', r)) :
    (r.timedOut = true ∧ t'.mode = .explore ∧ t'.goalMoves = 0 ∧
      r.moved = false ∧ r.bumped = false) ∨
    (r.timedOut = false ∧ t'.mode = .goal ∧
      ((r.moved = true ∧ t'.goalMoves = t.goalMoves + 1) ∨
        (r.bumped = true ∧ t'.goalMoves = t.goalMoves)) ∧
      (r.moved = true ∨ r.bumped = true)) := by
  by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
  · rw [autopilot_timeout t hrun ht.1 ht.2] at hstep
    have hp := Option.some.inj hstep
    have ht' : t' = { t with mode := .explore, goalMoves := 0, justEntered := false } :=
      (congrArg Prod.fst hp).symm
    have hr : r =
        { valid := true, moved := false, bumped := false, reachedGoal := false,
          timedOut := true, fromCell := t.pos, toCell := t.pos,
          direction := t.heading, mode := .explore, status := .running } :=
      (congrArg Prod.snd hp).symm
    rw [ht', hr]
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [autopilot_normal t hrun ht] at hstep
    have hp := Option.some.inj hstep
    let t1 : Theseus := { t with entryLock := t.autopilotNextEntryLock, justEntered := false }
    have ht1Inv : t1.Inv := autopilot_selected_inv h
    have ht1run : t1.status = .running := by simp [t1, hrun]
    have ht1mode : t1.mode = .goal := by simp [t1, hmode]
    have ht' : t' = (t1.apply (.move t.autopilotOutdir)).1 := by
      have := (congrArg Prod.fst hp).symm
      simpa [t1] using this
    have hr : r = (t1.apply (.move t.autopilotOutdir)).2 := by
      have := (congrArg Prod.snd hp).symm
      simpa [t1] using this
    rw [ht', hr]
    have hprog := apply_running_goalMoves t1 ht1Inv ht1run ht1mode (.move t.autopilotOutdir)
    obtain ⟨hmodeOut, hmoved, hbumped, hcases⟩ := hprog
    refine Or.inr ⟨apply_timedOut_false _ _, ?_, ?_, hcases⟩
    · simpa [t1, hrun, hmode] using hmodeOut
    · rcases hcases with hmv | hb
      · exact Or.inl ⟨hmv, by have hg := hmoved hmv; simpa [t1] using hg⟩
      · exact Or.inr ⟨hb, by have hg := hbumped hb; simpa [t1] using hg⟩

/-- Goal-mode entries never exceed `GOAL_TIMEOUT + 1` after an autopilot step
of an invariant state: at 25 entries the next call resets to zero/Explore. -/
theorem autopilot_step_goalMoves_le_25 (t : Theseus) (h : t.Inv)
    {t' : Theseus} {r : StepResult} (hstep : t.autopilotStep = some (t', r)) :
    t'.goalMoves ≤ GOAL_TIMEOUT + 1 := by
  by_cases hs : t.status = .solved
  · rw [autopilot_solved t hs] at hstep
    simp at hstep
  · have hrun : t.status = .running := status_running_of_ne_solved hs
    by_cases ht : t.mode = .goal ∧ t.goalMoves > GOAL_TIMEOUT
    · rw [autopilot_timeout t hrun ht.1 ht.2] at hstep
      have hp := Option.some.inj hstep
      have ht' : t' = { t with mode := .explore, goalMoves := 0, justEntered := false } :=
        (congrArg Prod.fst hp).symm
      rw [ht']
      simp
    · rw [autopilot_normal t hrun ht] at hstep
      have hp := Option.some.inj hstep
      let t1 : Theseus := { t with entryLock := t.autopilotNextEntryLock, justEntered := false }
      have ht1Inv : t1.Inv := autopilot_selected_inv h
      have ht1run : t1.status = .running := by simp [t1, hrun]
      have ht' : t' = (t1.apply (.move t.autopilotOutdir)).1 := by
        have := (congrArg Prod.fst hp).symm
        simpa [t1] using this
      rw [ht']
      apply apply_goalMoves_le t1 ht1Inv ht1run _ (.move t.autopilotOutdir)
      intro htmode
      have hm : t.mode = .goal := by simpa [t1] using htmode
      have hnot : ¬ t.goalMoves > GOAL_TIMEOUT := fun hgt => ht ⟨hm, hgt⟩
      simpa [t1] using Nat.le_of_not_gt hnot


end Theseus

/-! ## Run summaries and autopilot/policy loops -/

namespace RunSummary

@[simp] theorem default_fields :
    RunSummary.default.steps = 0 ∧ RunSummary.default.moves = 0 ∧
      RunSummary.default.bumps = 0 ∧ RunSummary.default.timeouts = 0 := by
  simp [RunSummary.default]

theorem record_fields (s : RunSummary) (r : StepResult) :
    (s.record r).steps = s.steps + 1 ∧
      (s.record r).moves = s.moves + (if r.moved then 1 else 0) ∧
      (s.record r).bumps = s.bumps + (if r.bumped then 1 else 0) ∧
      (s.record r).timeouts = s.timeouts + (if r.timedOut then 1 else 0) := by
  simp [RunSummary.record]

theorem record_accounting (s : RunSummary) (r : StepResult)
    (hs : s.steps = s.moves + s.bumps + s.timeouts)
    (hk : (if r.moved then 1 else 0) + (if r.bumped then 1 else 0) +
      (if r.timedOut then 1 else 0) = 1) :
    (s.record r).steps =
      (s.record r).moves + (s.record r).bumps + (s.record r).timeouts := by
  unfold RunSummary.record
  cases hm : r.moved <;> cases hb : r.bumped <;> cases ht : r.timedOut <;>
    simp [hm, hb, ht] at hk ⊢ <;> omega

end RunSummary

namespace Theseus

/-- Invariant preservation through the bounded autopilot loop. -/
theorem runAutopilotLoop_inv {t : Theseus} (h : t.Inv) (n : Nat) (s : RunSummary) :
    (t.runAutopilotLoop n s).machine.Inv := by
  induction n generalizing t s with
  | zero =>
      simp [runAutopilotLoop]
      exact h
  | succ n ih =>
      simp only [runAutopilotLoop]
      cases hstep : t.autopilotStep with
      | none =>
          simp only [hstep]
          exact h
      | some res =>
          rcases res with ⟨t', r⟩
          simp only [hstep]
          exact ih (t := t') (s := s.record r) (autopilotStep_inv h hstep)

/-- Summary accounting is preserved by the autopilot loop. -/
theorem runAutopilotLoop_accounting (n : Nat) (t : Theseus) (s : RunSummary)
    (hs : s.steps = s.moves + s.bumps + s.timeouts) :
    (t.runAutopilotLoop n s).summary.steps =
      (t.runAutopilotLoop n s).summary.moves +
        (t.runAutopilotLoop n s).summary.bumps +
        (t.runAutopilotLoop n s).summary.timeouts := by
  induction n generalizing t s with
  | zero =>
      simpa [runAutopilotLoop] using hs
  | succ n ih =>
      simp only [runAutopilotLoop]
      cases hstep : t.autopilotStep with
      | none =>
          simp only [hstep]
          simpa using hs
      | some res =>
          rcases res with ⟨t', r⟩
          simp only [hstep]
          exact ih t' (s.record r)
            (RunSummary.record_accounting s r hs (autopilot_result_kind t hstep))

/-- If the autopilot loop stopped early (`stopped = true`) the machine is solved. -/
theorem runAutopilotLoop_stopped_solved (n : Nat) (t : Theseus) (s : RunSummary)
    (h : (t.runAutopilotLoop n s).stopped = true) :
    (t.runAutopilotLoop n s).machine.status = .solved := by
  induction n generalizing t s with
  | zero =>
      simp [runAutopilotLoop] at h
  | succ n ih =>
      simp only [runAutopilotLoop] at h ⊢
      cases hstep : t.autopilotStep with
      | none =>
          exact autopilot_none_solved t hstep
      | some res =>
          rcases res with ⟨t', r⟩
          simp only [hstep] at h ⊢
          exact ih (t := t') (s := s.record r) h

/-- The loop records at most `n` strategy steps. -/
theorem runAutopilotLoop_steps_le (n : Nat) (t : Theseus) (s : RunSummary) :
    (t.runAutopilotLoop n s).summary.steps ≤ s.steps + n := by
  induction n generalizing t s with
  | zero =>
      simp [runAutopilotLoop]
  | succ n ih =>
      simp only [runAutopilotLoop]
      cases hstep : t.autopilotStep with
      | none =>
          simp only [hstep]
          omega
      | some res =>
          rcases res with ⟨t', r⟩
          simp only [hstep]
          have hi := ih (t := t') (s := s.record r)
          simp only [RunSummary.record] at hi ⊢
          omega

/-- If the loop ran to fuel exhaustion (`stopped = false`), it recorded exactly
`n` strategy steps. -/
theorem runAutopilotLoop_not_stopped_steps (n : Nat) (t : Theseus) (s : RunSummary)
    (h : (t.runAutopilotLoop n s).stopped = false) :
    (t.runAutopilotLoop n s).summary.steps = s.steps + n := by
  induction n generalizing t s with
  | zero =>
      simp [runAutopilotLoop]
  | succ n ih =>
      simp only [runAutopilotLoop] at h ⊢
      cases hstep : t.autopilotStep with
      | none =>
          simp only [hstep] at h
          simp at h
      | some res =>
          rcases res with ⟨t', r⟩
          simp only [hstep] at h ⊢
          have hi := ih (t := t') (s := s.record r) h
          rw [hi]
          simp only [RunSummary.record]
          omega

/-- Goal-mode entries stay at most `GOAL_TIMEOUT + 1` under autopilot loop steps. -/
theorem runAutopilotLoop_goalMoves_le_25 (n : Nat) (t : Theseus) (s : RunSummary)
    (hinv : t.Inv) (hle : t.goalMoves ≤ GOAL_TIMEOUT + 1) :
    (t.runAutopilotLoop n s).machine.goalMoves ≤ GOAL_TIMEOUT + 1 := by
  induction n generalizing t s with
  | zero =>
      simp [runAutopilotLoop]
      exact hle
  | succ n ih =>
      simp only [runAutopilotLoop]
      cases hstep : t.autopilotStep with
      | none =>
          simp only [hstep]
          exact hle
      | some res =>
          rcases res with ⟨t', r⟩
          simp only [hstep]
          exact ih (t := t') (s := s.record r) (autopilotStep_inv hinv hstep)
            (autopilot_step_goalMoves_le_25 t hinv hstep)

theorem runAutopilotSummary_solved (t : Theseus) (hstatus : t.status = .solved)
    (maxSteps : Nat) :
    t.runAutopilotSummary maxSteps = (some RunSummary.default, t) := by
  simp [runAutopilotSummary, hstatus]

theorem runAutopilotSummary_inv {t : Theseus} (h : t.Inv) (maxSteps : Nat) :
    (t.runAutopilotSummary maxSteps).2.Inv := by
  by_cases hs : t.status = .solved
  · rw [runAutopilotSummary_solved t hs maxSteps]
    exact h
  · have hloop := runAutopilotLoop_inv h maxSteps RunSummary.default
    simp only [runAutopilotSummary, if_neg hs]
    split
    · exact hloop
    · exact hloop

theorem runAutopilotSummary_some_props {t : Theseus} (maxSteps : Nat)
    {s : RunSummary} (hsome : (t.runAutopilotSummary maxSteps).1 = some s) :
    (t.runAutopilotSummary maxSteps).2.status = .solved ∧
      s.steps = s.moves + s.bumps + s.timeouts ∧ s.steps ≤ maxSteps := by
  by_cases hs : t.status = .solved
  · rw [runAutopilotSummary_solved t hs maxSteps] at hsome ⊢
    simp only [Option.some.injEq] at hsome
    subst hsome
    refine ⟨hs, ?_, ?_⟩
    · simp [RunSummary.default]
    · simp [RunSummary.default]
  · let loop := t.runAutopilotLoop maxSteps RunSummary.default
    have hacc := runAutopilotLoop_accounting maxSteps t RunSummary.default (by simp [RunSummary.default])
    have hle := runAutopilotLoop_steps_le maxSteps t RunSummary.default
    by_cases hstop : loop.stopped = true
    · have hmach : t.runAutopilotSummary maxSteps = (some loop.summary, loop.machine) := by
        simp [runAutopilotSummary, hs, loop, hstop]
      rw [hmach] at hsome ⊢
      simp only [Option.some.injEq] at hsome
      subst hsome
      refine ⟨runAutopilotLoop_stopped_solved maxSteps t RunSummary.default hstop, ?_, ?_⟩
      · simpa [loop] using hacc
      · simpa [loop, RunSummary.default] using hle
    · have hstopfalse : loop.stopped = false := by
        cases hval : loop.stopped with
        | false => rfl
        | true => exact False.elim (hstop hval)
      have hmach : t.runAutopilotSummary maxSteps = (none, loop.machine) := by
        simp [runAutopilotSummary, hs, loop, hstopfalse]
      rw [hmach] at hsome
      simp at hsome

/-- If `runAutopilotSummary` returns `none`, the hidden loop ran all
`maxSteps` calls (the final step may still have solved the maze). -/
theorem runAutopilotSummary_none_loop {t : Theseus} (maxSteps : Nat)
    (hnone : (t.runAutopilotSummary maxSteps).1 = none) :
    let loop := t.runAutopilotLoop maxSteps RunSummary.default
    loop.stopped = false ∧ loop.summary.steps = maxSteps := by
  by_cases hs : t.status = .solved
  · rw [runAutopilotSummary_solved t hs maxSteps] at hnone
    simp at hnone
  · let loop := t.runAutopilotLoop maxSteps RunSummary.default
    have hloopstop : loop.stopped = false := by
      cases hval : loop.stopped with
      | false => rfl
      | true =>
          have hmach : t.runAutopilotSummary maxSteps = (some loop.summary, loop.machine) := by
            simp [runAutopilotSummary, hs, loop, hval]
          rw [hmach] at hnone
          simp at hnone
    have hsteps := runAutopilotLoop_not_stopped_steps maxSteps t RunSummary.default hloopstop
    refine ⟨hloopstop, ?_⟩
    simpa [loop, RunSummary.default] using hsteps

theorem runAutopilotSummary_goalMoves_le_25 {t : Theseus} (h : t.Inv)
    (hle : t.goalMoves ≤ GOAL_TIMEOUT + 1) (maxSteps : Nat) :
    (t.runAutopilotSummary maxSteps).2.goalMoves ≤ GOAL_TIMEOUT + 1 := by
  by_cases hs : t.status = .solved
  · rw [runAutopilotSummary_solved t hs maxSteps]
    exact hle
  · have hloop := runAutopilotLoop_goalMoves_le_25 maxSteps t RunSummary.default h hle
    simp only [runAutopilotSummary, if_neg hs]
    split
    · exact hloop
    · exact hloop

theorem runAutopilot_solved (t : Theseus) (hstatus : t.status = .solved)
    (maxSteps : Nat) :
    t.runAutopilot maxSteps = (some 0, t) := by
  simp [runAutopilot, runAutopilotSummary_solved t hstatus maxSteps]

theorem runAutopilotSummary_accounting_of_some {t : Theseus}
    (maxSteps : Nat) {s : RunSummary}
    (hsome : (t.runAutopilotSummary maxSteps).1 = some s) :
    s.steps = s.moves + s.bumps + s.timeouts := by
  -- follows from the invariant-version if needed; direct version below
  by_cases hs : t.status = .solved
  · rw [runAutopilotSummary_solved t hs maxSteps] at hsome
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp [RunSummary.default]
  · let loop := t.runAutopilotLoop maxSteps RunSummary.default
    by_cases hstop : loop.stopped = true
    · have hmach : t.runAutopilotSummary maxSteps = (some loop.summary, loop.machine) := by
        simp [runAutopilotSummary, hs, loop, hstop]
      rw [hmach] at hsome
      simp only [Option.some.injEq] at hsome
      subst hsome
      simpa [loop] using runAutopilotLoop_accounting maxSteps t RunSummary.default
        (by simp [RunSummary.default])
    · have hstopfalse : loop.stopped = false := by
        cases hval : loop.stopped with
        | false => rfl
        | true => exact False.elim (hstop hval)
      have hmach : t.runAutopilotSummary maxSteps = (none, loop.machine) := by
        simp [runAutopilotSummary, hs, loop, hstopfalse]
      rw [hmach] at hsome
      simp at hsome

/-- Specification of the generic bounded policy loop. -/
theorem runPolicyLoop_spec {P : Type} (nextAction : P → Theseus → Action × P) :
    ∀ (n : Nat) (t : Theseus) (p : P) (s : RunSummary),
      t.status = .running → t.Inv →
      s.steps = s.moves + s.bumps + s.timeouts →
      let res := t.runPolicyLoop nextAction n p s
      res.machine.Inv ∧
      res.summary.steps =
        res.summary.moves + res.summary.bumps + res.summary.timeouts ∧
      (res.finished = true → res.machine.status = .solved) ∧
      (res.finished = false → res.machine.status = .running) ∧
      res.summary.steps ≤ s.steps + n := by
  intro n
  induction n with
  | zero =>
      intro t p s hrun hinv hs
      simp [runPolicyLoop, hinv, hs, hrun]
  | succ n ih =>
      intro t p s hrun hinv hs
      let next := nextAction p t
      let a := next.1
      let p' := next.2
      let out := t.apply a
      let t' := out.1
      let r := out.2
      let s' := s.record r
      have hnext : nextAction p t = (a, p') := rfl
      have hout : t.apply a = (t', r) := rfl
      have hkind := apply_result_kind t a
      rw [hrun] at hkind
      have hs' := RunSummary.record_accounting s r hs hkind
      have ht'inv : t'.Inv := apply_inv hinv a
      simp only [runPolicyLoop, hnext, hout]
      by_cases hsol : t'.status = .solved
      · simp only [if_pos hsol]
        refine ⟨ht'inv, ?_, ?_, ?_, ?_⟩
        · simpa [s'] using hs'
        · intro _
          exact hsol
        · intro hfalse
          simp at hfalse
        · simp [s', RunSummary.record]
      · have ht'run : t'.status = .running := status_running_of_ne_solved hsol
        simp only [if_neg hsol]
        have hrec := ih t' p' s' ht'run ht'inv hs'
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        have hb := hrec.2.2.2.2
        simp only [s', RunSummary.record] at hb ⊢
        omega

theorem runPolicyLoop_not_finished_steps {P : Type}
    (nextAction : P → Theseus → Action × P) (n : Nat) (t : Theseus) (p : P)
    (s : RunSummary)
    (h : (t.runPolicyLoop nextAction n p s).finished = false) :
    (t.runPolicyLoop nextAction n p s).summary.steps = s.steps + n := by
  induction n generalizing t p s with
  | zero =>
      simp [runPolicyLoop]
  | succ n ih =>
      let next := nextAction p t
      let a := next.1
      let p' := next.2
      let out := t.apply a
      let t' := out.1
      let r := out.2
      let s' := s.record r
      have hnext : nextAction p t = (a, p') := rfl
      have hout : t.apply a = (t', r) := rfl
      simp only [runPolicyLoop, hnext, hout] at h ⊢
      by_cases hsol : t'.status = .solved
      · simp only [if_pos hsol] at h
        simp at h
      · simp only [if_neg hsol] at h ⊢
        have hi := ih t' p' s' h
        rw [hi]
        simp only [s', RunSummary.record]
        omega

theorem runPolicyWith_solved {P : Type} (nextAction : P → Theseus → Action × P)
    (maxSteps : Nat) (t : Theseus) (p0 : P) (hstatus : t.status = .solved) :
    t.runPolicyWith nextAction maxSteps p0 = (some RunSummary.default, t, p0) := by
  simp [runPolicyWith, hstatus]

theorem runPolicyWith_running_eq {P : Type} (nextAction : P → Theseus → Action × P)
    (maxSteps : Nat) (t : Theseus) (p0 : P) (hrun : t.status = .running) :
    let res := t.runPolicyLoop nextAction maxSteps p0 RunSummary.default
    t.runPolicyWith nextAction maxSteps p0 =
      if res.finished then (some res.summary, res.machine, res.policy)
      else (none, res.machine, res.policy) := by
  simp [runPolicyWith, hrun]

theorem runPolicyWith_inv {P : Type} (nextAction : P → Theseus → Action × P)
    (maxSteps : Nat) (t : Theseus) (p0 : P) (hinv : t.Inv) :
    (t.runPolicyWith nextAction maxSteps p0).2.1.Inv := by
  cases hst : t.status with
  | solved =>
      simp [runPolicyWith, hst]
      exact hinv
  | running =>
      let res := t.runPolicyLoop nextAction maxSteps p0 RunSummary.default
      have hspec := runPolicyLoop_spec nextAction maxSteps t p0 RunSummary.default hst hinv
        (by simp [RunSummary.default])
      rw [runPolicyWith_running_eq nextAction maxSteps t p0 hst]
      split
      · exact hspec.1
      · exact hspec.1

theorem runPolicyWith_some_props {P : Type} (nextAction : P → Theseus → Action × P)
    (maxSteps : Nat) (t : Theseus) (p0 : P) {s : RunSummary}
    (hinv : t.Inv)
    (hsome : (t.runPolicyWith nextAction maxSteps p0).1 = some s) :
    (t.runPolicyWith nextAction maxSteps p0).2.1.status = .solved ∧
      s.steps = s.moves + s.bumps + s.timeouts ∧ s.steps ≤ maxSteps := by
  cases hst : t.status with
  | solved =>
      rw [runPolicyWith_solved nextAction maxSteps t p0 hst] at hsome ⊢
      simp only [Option.some.injEq] at hsome
      subst hsome
      refine ⟨hst, ?_, ?_⟩
      · simp [RunSummary.default]
      · simp [RunSummary.default]
  | running =>
      have hnot : ¬ (t.status = .solved) := by rw [hst]; decide
      have hspec := runPolicyLoop_spec nextAction maxSteps t p0 RunSummary.default hst hinv
        (by simp [RunSummary.default])
      simp only [runPolicyWith, if_neg hnot] at hsome ⊢
      by_cases hfin : (t.runPolicyLoop nextAction maxSteps p0 RunSummary.default).finished = true
      · simp only [hfin, if_true] at hsome ⊢
        simp only [Option.some.injEq] at hsome
        subst hsome
        refine ⟨hspec.2.2.1 hfin, hspec.2.1, ?_⟩
        have hb := hspec.2.2.2.2
        simpa [RunSummary.default] using hb
      · have hfinfalse :
            (t.runPolicyLoop nextAction maxSteps p0 RunSummary.default).finished = false := by
          cases hval : (t.runPolicyLoop nextAction maxSteps p0 RunSummary.default).finished with
          | false => rfl
          | true => exact False.elim (hfin hval)
        simp only [hfinfalse, Bool.false_eq_true, if_false] at hsome
        simp at hsome

theorem runPolicyWith_none_props {P : Type} (nextAction : P → Theseus → Action × P)
    (maxSteps : Nat) (t : Theseus) (p0 : P) (hinv : t.Inv)
    (hnone : (t.runPolicyWith nextAction maxSteps p0).1 = none) :
    t.status = .running ∧
      (t.runPolicyWith nextAction maxSteps p0).2.1.status = .running ∧
      let res := t.runPolicyLoop nextAction maxSteps p0 RunSummary.default
      res.finished = false ∧ res.summary.steps = maxSteps := by
  cases hst : t.status with
  | solved =>
      rw [runPolicyWith_solved nextAction maxSteps t p0 hst] at hnone
      simp at hnone
  | running =>
      have hnot : ¬ (t.status = .solved) := by rw [hst]; decide
      have hspec := runPolicyLoop_spec nextAction maxSteps t p0 RunSummary.default hst hinv
        (by simp [RunSummary.default])
      simp only [runPolicyWith, if_neg hnot] at hnone ⊢
      have hfin : (t.runPolicyLoop nextAction maxSteps p0 RunSummary.default).finished = false := by
        cases hval : (t.runPolicyLoop nextAction maxSteps p0 RunSummary.default).finished with
        | false => rfl
        | true =>
            simp only [hval, if_true, Option.some.injEq] at hnone
            simp at hnone
      simp only [hfin, Bool.false_eq_true, if_false] at ⊢
      refine ⟨trivial, hspec.2.2.2.1 hfin, ?_⟩
      refine ⟨trivial, ?_⟩
      have hsteps := runPolicyLoop_not_finished_steps nextAction maxSteps t p0
        RunSummary.default hfin
      simpa [RunSummary.default, Nat.zero_add] using hsteps

theorem runRandom_eq (t : Theseus) (seed : UInt64) (maxSteps : Nat) :
    t.runRandom seed maxSteps =
      (let res := t.runPolicyWith RandomPolicy.nextAction maxSteps (RandomPolicy.new seed)
       (res.1, res.2.1)) := rfl

theorem runRandom_inv {t : Theseus} (h : t.Inv) (seed : UInt64) (maxSteps : Nat) :
    (t.runRandom seed maxSteps).2.Inv := by
  simpa [runRandom] using
    runPolicyWith_inv RandomPolicy.nextAction maxSteps t (RandomPolicy.new seed) h

theorem runRandom_some_props {t : Theseus} (h : t.Inv) (seed : UInt64)
    (maxSteps : Nat) {s : RunSummary}
    (hsome : (t.runRandom seed maxSteps).1 = some s) :
    (t.runRandom seed maxSteps).2.status = .solved ∧
      s.steps = s.moves + s.bumps + s.timeouts ∧ s.steps ≤ maxSteps := by
  have hp := runPolicyWith_some_props RandomPolicy.nextAction maxSteps t
    (RandomPolicy.new seed) h (by simpa [runRandom] using hsome)
  simpa [runRandom] using hp

theorem runRandom_solved (t : Theseus) (hstatus : t.status = .solved)
    (seed : UInt64) (maxSteps : Nat) :
    t.runRandom seed maxSteps = (some RunSummary.default, t) := by
  simp [runRandom, runPolicyWith_solved RandomPolicy.nextAction maxSteps t
    (RandomPolicy.new seed) hstatus]

theorem runRandom_none_props {t : Theseus} (h : t.Inv) (seed : UInt64)
    (maxSteps : Nat) (hnone : (t.runRandom seed maxSteps).1 = none) :
    t.status = .running ∧ (t.runRandom seed maxSteps).2.status = .running := by
  have hp := runPolicyWith_none_props RandomPolicy.nextAction maxSteps t
    (RandomPolicy.new seed) h (by simpa [runRandom] using hnone)
  exact ⟨hp.1, hp.2.1⟩

theorem runRandom_deterministic (t : Theseus) (seed : UInt64) (maxSteps : Nat) :
    t.runRandom seed maxSteps = t.runRandom seed maxSteps := rfl

theorem RandomPolicy.nextAction_rng (p : RandomPolicy) (t : Theseus) :
    (p.nextAction t).2.rng = (splitMixNext p.rng).1 := by
  simp [RandomPolicy.nextAction]
  split <;> rfl

theorem RandomPolicy.nextAction_isMove (p : RandomPolicy) (t : Theseus) :
    ∃ d, (p.nextAction t).1 = Action.move d := by
  cases h : (p.nextAction t).1 with
  | move d => exact ⟨d, rfl⟩

theorem mem_openDirections {t : Theseus} {d : Direction} :
    d ∈ RandomPolicy.openDirections t ↔ t.isOpen d = true := by
  cases d <;> simp [RandomPolicy.openDirections, Direction.all, Theseus.isOpen]


theorem actionMask_eq_replicate (t : Theseus) :
    t.actionMask = List.replicate 4 (decide (t.status = .running)) := by
  cases h : t.status <;> simp [Theseus.actionMask, List.replicate, h]

theorem actionMask_length (t : Theseus) : t.actionMask.length = 4 := by
  rw [actionMask_eq_replicate]
  simp

theorem actionMask_all_eq (t : Theseus) :
    t.actionMask.all id = decide (t.status = .running) := by
  cases h : t.status <;> simp [Theseus.actionMask, h]

theorem actionMask_getD (t : Theseus) {i : Nat} (hi : i < 4) :
    t.actionMask.getD i false = decide (t.status = .running) := by
  rw [actionMask_eq_replicate]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [List.replicate]

theorem openMask_length (t : Theseus) : t.openMask.length = 4 := by
  simp [Theseus.openMask, Direction.all]

theorem openMask_getD (t : Theseus) (d : Direction) :
    t.openMask.getD d.index false =
      (decide (t.status = .running) && !t.maze.hasWall t.pos d) := by
  cases hd : d <;> cases hs : t.status <;>
    simp [Theseus.openMask, Direction.all, Direction.index, hd, hs]

theorem openMask_iff (t : Theseus) (d : Direction) :
    t.openMask.getD d.index false = true ↔ t.status = .running ∧ t.isOpen d = true := by
  rw [openMask_getD]
  cases h : t.status <;> simp [Theseus.isOpen, h]

theorem observationTokens_length (t : Theseus) :
    t.observationTokens.length = N_OBS := by
  simp [Theseus.observationTokens, Direction.all, N_OBS, N_CELLS]
  decide

theorem stateKey_ignores_counters (t : Theseus) (rm gm : Nat) (st : Status) :
    ({ t with runMoves := rm, goalMoves := gm, status := st }).stateKey = t.stateKey := rfl

/-- If at least one exit is open, `RandomPolicy.nextAction` chooses an open
direction.  (With no open exits it falls back to a random cardinal attempt.) -/
theorem RandomPolicy.nextAction_open (p : RandomPolicy) (t : Theseus)
    (hne : RandomPolicy.openDirections t ≠ []) :
    t.isOpen (p.nextAction t).1.direction = true := by
  let openDirs := RandomPolicy.openDirections t
  have hne' : openDirs ≠ [] := by simpa [openDirs] using hne
  have hlen_pos : 0 < openDirs.length := List.ne_nil_iff_length_pos.mp hne'
  have hlen_le : openDirs.length ≤ 4 := by
    have h := List.length_filter_le (fun d : Direction => !t.maze.hasWall t.pos d)
      Direction.all
    simpa [openDirs, RandomPolicy.openDirections, Direction.all] using h
  have hempty_false : openDirs.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact hne'
  have hbpos : (0 : UInt64) < UInt64.ofNat openDirs.length := by
    rw [UInt64.lt_iff_toNat_lt]
    simp only [UInt64.toNat_ofNat', Nat.zero_mod, UInt64.toNat_zero]
    have hlen_lt : openDirs.length < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlen_lt]
    omega
  have hmod_lt := UInt64.mod_lt (a := (Theseus.splitMixNext p.rng).2)
    (b := UInt64.ofNat openDirs.length) hbpos
  have hpick_lt : ((Theseus.splitMixNext p.rng).2 % UInt64.ofNat openDirs.length).toNat <
      openDirs.length := by
    rw [UInt64.lt_iff_toNat_lt] at hmod_lt
    have hlen_lt : openDirs.length < 2 ^ 64 := by omega
    have hof : (UInt64.ofNat openDirs.length).toNat = openDirs.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlen_lt]
    simpa [hof] using hmod_lt
  have hchosen_mem :
      openDirs.getD ((Theseus.splitMixNext p.rng).2 %
        UInt64.ofNat openDirs.length).toNat .north ∈ openDirs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpick_lt]
    exact List.getElem_mem hpick_lt
  have hopen : t.isOpen (openDirs.getD ((Theseus.splitMixNext p.rng).2 %
      UInt64.ofNat openDirs.length).toNat .north) = true := by
    exact mem_openDirections.mp hchosen_mem
  have hempty' : (RandomPolicy.openDirections t).isEmpty = false := by
    simpa [openDirs] using hempty_false
  unfold RandomPolicy.nextAction
  simp only [hempty', Bool.false_eq_true, ite_false]
  simpa [openDirs] using hopen

end Theseus

end LdltTheseus
