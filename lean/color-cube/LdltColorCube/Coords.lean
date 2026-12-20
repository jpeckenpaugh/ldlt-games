import LdltColorCube.FaceletsProofs

/-!
# Search coordinates over bounded cubes

Mirrors `crates/ldlt-color-cube/src/coords.rs`:
`corner_twist` (`0..2186`), `edge_flip` (`0..2047`), and the combinadic
`slice_combination` (`0..494`, solved = 494), with the raw setters
`set_corner_twist`, `set_edge_flip`, and `set_slice_combination`.
-/

namespace LdltColorCube

def N_TWIST : Nat := 2187
def N_FLIP : Nat := 2048
def N_SLICE : Nat := 495
def SLICE_SOLVED : Nat := 494

def pow3 : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * pow3 k

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

def digit3 (value i : Nat) : Nat := (value / pow3 i) % 3
def digit2 (value i : Nat) : Nat := (value / pow2 i) % 2

def lift7 (i : Fin 7) : Fin 8 := ⟨i.val, by have := i.isLt; omega⟩
def lift11 (i : Fin 11) : Fin 12 := ⟨i.val, by have := i.isLt; omega⟩

/-- Seven-term base-3 corner twist coordinate. -/
def cornerTwist (c : Cube) : Nat :=
  ((List.finRange 7).map (fun i : Fin 7 =>
    (c.co (lift7 i)).val * pow3 i.val)).sum

/-- Eleven-term base-2 edge flip coordinate. -/
def edgeFlip (c : Cube) : Nat :=
  ((List.finRange 11).map (fun i : Fin 11 =>
    (c.eo (lift11 i)).val * pow2 i.val)).sum

/-- Writes the seven base-3 digits of `value` and the implied eighth digit. -/
def setCornerTwist (c : Cube) (value : Nat) : Cube :=
  let digits : List Nat := (List.finRange 7).map (fun i : Fin 7 => digit3 value i.val)
  let sum := digits.sum
  { c with co := fun i : Fin 8 =>
      if h : i.val < 7 then
        ⟨digit3 value i.val, Nat.mod_lt _ (by decide)⟩
      else
        ⟨(3 - sum % 3) % 3, Nat.mod_lt _ (by decide)⟩ }

/-- Writes the eleven base-2 digits of `value` and the implied twelfth parity. -/
def setEdgeFlip (c : Cube) (value : Nat) : Cube :=
  let digits : List Nat := (List.finRange 11).map (fun i : Fin 11 => digit2 value i.val)
  let sum := digits.sum
  { c with eo := fun i : Fin 12 =>
      if h : i.val < 11 then
        ⟨digit2 value i.val, Nat.mod_lt _ (by decide)⟩
      else
        ⟨sum % 2, Nat.mod_lt _ (by decide)⟩ }

/-- Binomial coefficient `C(n,k)`, with `0` when `k > n` (matches Rust `binom`). -/
def binom (n k : Nat) : Nat :=
  if k > n then 0
  else (List.range k).foldl (fun res i => res * (n - i) / (i + 1)) 1

def findUnrankP (k remaining : Nat) : Nat :=
  (((List.range 12).reverse).find? (fun p => decide (binom p k <= remaining))).getD 0

/-- Descending combinadic unranking of a four-position slice (rank `0..494`). -/
def unrankSlice (rank : Nat) : Vector Nat 4 :=
  let p4 := findUnrankP 4 rank
  let r3 := rank - binom p4 4
  let p3 := findUnrankP 3 r3
  let r2 := r3 - binom p3 3
  let p2 := findUnrankP 2 r2
  let r1 := r2 - binom p2 2
  let p1 := findUnrankP 1 r1
  #v[p1, p2, p3, p4]

/-- Sorted positions holding middle-slice pieces (`piece >= 8`). -/
def middlePositions (c : Cube) : List Nat :=
  ((List.finRange 12).filter (fun pos : Fin 12 => decide (8 <= (c.ep pos).val))).map Fin.val

def sliceRankSum : List Nat → Nat → Nat
  | [], _ => 0
  | pos :: rest, k => binom pos k + sliceRankSum rest (k + 1)

/-- Combinadic slice coordinate (`0..494`). -/
def sliceCombination (c : Cube) : Nat :=
  sliceRankSum (middlePositions c) 1

def epPieces (c : Cube) : List (Fin 12) := (List.finRange 12).map c.ep

def middlePieces (c : Cube) : List (Fin 12) :=
  (epPieces c).filter (fun piece => decide (8 <= piece.val))

def otherPieces (c : Cube) : List (Fin 12) :=
  (epPieces c).filter (fun piece => !decide (8 <= piece.val))

def targetContains (targets : Vector Nat 4) (i : Nat) : Bool :=
  targets.toList.contains i

def countTargetsBelow (targets : Vector Nat 4) (i : Nat) : Nat :=
  targets.toList.countP (fun t => decide (t < i))

/-- Raw slice setter: stable partition moving middle pieces to `unrankSlice value`. -/
def setSliceCombination (c : Cube) (value : Nat) : Cube :=
  let targets := unrankSlice value
  let middle := middlePieces c
  let other := otherPieces c
  let newEp : Fin 12 → Fin 12 := fun i =>
    let below := countTargetsBelow targets i.val
    if targetContains targets i.val then
      middle.getD below (0 : Fin 12)
    else
      other.getD (i.val - below) (0 : Fin 12)
  { c with ep := newEp }

/-! ## Bounds and basic round-trip checks -/

theorem list_sum_le_of_pointwise {α : Type} (f g : α → Nat) (l : List α)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

theorem finRange7_eq :
    List.finRange 7 = [(0 : Fin 7), 1, 2, 3, 4, 5, 6] := by decide

theorem finRange11_eq :
    List.finRange 11 = [(0 : Fin 11), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide

theorem cornerTwist_lt (c : Cube) : cornerTwist c < N_TWIST := by
  unfold cornerTwist N_TWIST
  have hle : ((List.finRange 7).map (fun i : Fin 7 =>
      (c.co (lift7 i)).val * pow3 i.val)).sum ≤
      ((List.finRange 7).map (fun i : Fin 7 => 2 * pow3 i.val)).sum := by
    apply list_sum_le_of_pointwise
    intro i _
    have hi : (c.co (lift7 i)).val < 3 := (c.co (lift7 i)).isLt
    exact Nat.mul_le_mul_right _ (by omega)
  have hconst : ((List.finRange 7).map (fun i : Fin 7 => 2 * pow3 i.val)).sum = 2186 := by
    rw [finRange7_eq]; decide
  omega

theorem edgeFlip_lt (c : Cube) : edgeFlip c < N_FLIP := by
  unfold edgeFlip N_FLIP
  have hle : ((List.finRange 11).map (fun i : Fin 11 =>
      (c.eo (lift11 i)).val * pow2 i.val)).sum ≤
      ((List.finRange 11).map (fun i : Fin 11 => 1 * pow2 i.val)).sum := by
    apply list_sum_le_of_pointwise
    intro i _
    have hi : (c.eo (lift11 i)).val < 2 := (c.eo (lift11 i)).isLt
    exact Nat.mul_le_mul_right _ (by omega)
  have hconst : ((List.finRange 11).map (fun i : Fin 11 => 1 * pow2 i.val)).sum = 2047 := by
    rw [finRange11_eq]; decide
  omega


theorem finRange8_eq :
    List.finRange 8 = [(0 : Fin 8), 1, 2, 3, 4, 5, 6, 7] := by decide

theorem cornerTwist_digits (c : Cube) (k : Fin 7) :
    digit3 (cornerTwist c) k.val = (c.co (lift7 k)).val := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    have := k.isLt; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold digit3 cornerTwist lift7
    rw [finRange7_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow3]
    omega

theorem edgeFlip_digits (c : Cube) (k : Fin 11) :
    digit2 (edgeFlip c) k.val = (c.eo (lift11 k)).val := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
    have := k.isLt; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold digit2 edgeFlip lift11
    rw [finRange11_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow2]
    omega

theorem setCornerTwist_co_lift (c : Cube) (v : Nat) (k : Fin 7) :
    ((setCornerTwist c v).co (lift7 k)).val = digit3 v k.val := by
  unfold setCornerTwist lift7
  simp only [dite_eq_left (show k.val < 7 from k.isLt)]

theorem setEdgeFlip_eo_lift (c : Cube) (v : Nat) (k : Fin 11) :
    ((setEdgeFlip c v).eo (lift11 k)).val = digit2 v k.val := by
  unfold setEdgeFlip lift11
  simp only [dite_eq_left (show k.val < 11 from k.isLt)]

theorem cornerTwist_setCornerTwist (c : Cube) (v : Nat) (hv : v < N_TWIST) :
    cornerTwist (setCornerTwist c v) = v := by
  unfold cornerTwist
  unfold N_TWIST at hv
  rw [finRange7_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pow3, setCornerTwist_co_lift, digit3]
  omega

theorem edgeFlip_setEdgeFlip (c : Cube) (v : Nat) (hv : v < N_FLIP) :
    edgeFlip (setEdgeFlip c v) = v := by
  unfold edgeFlip
  unfold N_FLIP at hv
  rw [finRange11_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pow2, setEdgeFlip_eo_lift, digit2]
  omega


/-! ## Coordinate round-trips and validity preservation -/

theorem setCornerTwist_co_val_lt (c : Cube) (v : Nat) (i : Fin 8) (hi : i.val < 7) :
    ((setCornerTwist c v).co i).val = digit3 v i.val := by
  unfold setCornerTwist
  simp only [dite_eq_left hi]

theorem setCornerTwist_co_val_ge (c : Cube) (v : Nat) (i : Fin 8) (hi : ¬ i.val < 7) :
    ((setCornerTwist c v).co i).val =
      (3 - ((List.finRange 7).map (fun k : Fin 7 => digit3 v k.val)).sum % 3) % 3 := by
  unfold setCornerTwist
  simp only [dite_eq_right hi]

theorem setEdgeFlip_eo_val_lt (c : Cube) (v : Nat) (i : Fin 12) (hi : i.val < 11) :
    ((setEdgeFlip c v).eo i).val = digit2 v i.val := by
  unfold setEdgeFlip
  simp only [dite_eq_left hi]

theorem setEdgeFlip_eo_val_ge (c : Cube) (v : Nat) (i : Fin 12) (hi : ¬ i.val < 11) :
    ((setEdgeFlip c v).eo i).val =
      ((List.finRange 11).map (fun k : Fin 11 => digit2 v k.val)).sum % 2 := by
  unfold setEdgeFlip
  simp only [dite_eq_right hi]

theorem coSum_split (c : Cube) :
    coSum c = ((List.finRange 7).map (fun k : Fin 7 => (c.co (lift7 k)).val)).sum +
      (c.co (7 : Fin 8)).val := by
  unfold coSum
  rw [List.finRange_succ_last]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, lift7]
  rfl

theorem eoSum_split (c : Cube) :
    eoSum c = ((List.finRange 11).map (fun k : Fin 11 => (c.eo (lift11 k)).val)).sum +
      (c.eo (11 : Fin 12)).val := by
  unfold eoSum
  rw [List.finRange_succ_last]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, lift11]
  rfl

theorem eoSum_setCornerTwist (c : Cube) (v : Nat) :
    eoSum (setCornerTwist c v) = eoSum c := by
  unfold eoSum setCornerTwist
  rfl

theorem coSum_setEdgeFlip (c : Cube) (v : Nat) :
    coSum (setEdgeFlip c v) = coSum c := by
  unfold coSum setEdgeFlip
  rfl

theorem setCornerTwist_cornerTwist {c : Cube} (hco : coSum c % 3 = 0) :
    setCornerTwist c (cornerTwist c) = c := by
  apply cube_ext
  · rfl
  · funext i
    apply Fin.ext
    by_cases h7 : i.val < 7
    · rw [setCornerTwist_co_val_lt c (cornerTwist c) i h7]
      have hk := cornerTwist_digits c ⟨i.val, h7⟩
      have hlift : lift7 ⟨i.val, h7⟩ = i := by apply Fin.ext; rfl
      rw [hlift] at hk
      exact hk
    · rw [setCornerTwist_co_val_ge c (cornerTwist c) i h7]
      have hi7 : i.val = 7 := by have := i.isLt; omega
      have hieq : i = (7 : Fin 8) := Fin.ext (by show i.val = (7 : Fin 8).val; omega)
      subst i
      have hsumDigits : ((List.finRange 7).map (fun k : Fin 7 => digit3 (cornerTwist c) k.val)).sum =
          ((List.finRange 7).map (fun k : Fin 7 => (c.co (lift7 k)).val)).sum := by
        congr 1
        apply List.map_congr_left
        intro k _
        exact cornerTwist_digits c k
      rw [hsumDigits]
      have hsplit := coSum_split c
      have hco' : (((List.finRange 7).map (fun k : Fin 7 => (c.co (lift7 k)).val)).sum +
          (c.co (7 : Fin 8)).val) % 3 = 0 := by
        rw [← hsplit]
        exact hco
      have b7 := (c.co (7 : Fin 8)).isLt
      omega
  · rfl
  · rfl

theorem setEdgeFlip_edgeFlip {c : Cube} (heo : eoSum c % 2 = 0) :
    setEdgeFlip c (edgeFlip c) = c := by
  apply cube_ext
  · rfl
  · rfl
  · rfl
  · funext i
    apply Fin.ext
    by_cases h11 : i.val < 11
    · rw [setEdgeFlip_eo_val_lt c (edgeFlip c) i h11]
      have hk := edgeFlip_digits c ⟨i.val, h11⟩
      have hlift : lift11 ⟨i.val, h11⟩ = i := by apply Fin.ext; rfl
      rw [hlift] at hk
      exact hk
    · rw [setEdgeFlip_eo_val_ge c (edgeFlip c) i h11]
      have hi11 : i.val = 11 := by have := i.isLt; omega
      have hieq : i = (11 : Fin 12) := Fin.ext (by show i.val = (11 : Fin 12).val; omega)
      subst i
      have hsumDigits : ((List.finRange 11).map (fun k : Fin 11 => digit2 (edgeFlip c) k.val)).sum =
          ((List.finRange 11).map (fun k : Fin 11 => (c.eo (lift11 k)).val)).sum := by
        congr 1
        apply List.map_congr_left
        intro k _
        exact edgeFlip_digits c k
      rw [hsumDigits]
      have hsplit := eoSum_split c
      have heo' : (((List.finRange 11).map (fun k : Fin 11 => (c.eo (lift11 k)).val)).sum +
          (c.eo (11 : Fin 12)).val) % 2 = 0 := by
        rw [← hsplit]
        exact heo
      have b11 := (c.eo (11 : Fin 12)).isLt
      omega

theorem setCornerTwist_valid {c : Cube} (hc : Valid c) (v : Nat) (_hv : v < N_TWIST) :
    Valid (setCornerTwist c v) := by
  rcases hc with ⟨hcp, hep, hco, heo, hpar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [setCornerTwist] using hcp
  · simpa [setCornerTwist] using hep
  · have hsplit := coSum_split (setCornerTwist c v)
    rw [hsplit]
    have hsum7 : ((List.finRange 7).map (fun k : Fin 7 =>
        (((setCornerTwist c v).co (lift7 k)).val))).sum =
        ((List.finRange 7).map (fun k : Fin 7 => digit3 v k.val)).sum := by
      congr 1
    rw [hsum7]
    have hco7 : ((setCornerTwist c v).co (7 : Fin 8)).val =
        (3 - ((List.finRange 7).map (fun k : Fin 7 => digit3 v k.val)).sum % 3) % 3 :=
      setCornerTwist_co_val_ge c v (7 : Fin 8) (by decide)
    rw [hco7]
    omega
  · rw [eoSum_setCornerTwist]
    exact heo
  · simpa [setCornerTwist] using hpar

theorem setEdgeFlip_valid {c : Cube} (hc : Valid c) (v : Nat) (_hv : v < N_FLIP) :
    Valid (setEdgeFlip c v) := by
  rcases hc with ⟨hcp, hep, hco, heo, hpar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [setEdgeFlip] using hcp
  · simpa [setEdgeFlip] using hep
  · rw [coSum_setEdgeFlip]
    exact hco
  · have hsplit := eoSum_split (setEdgeFlip c v)
    rw [hsplit]
    have hsum11 : ((List.finRange 11).map (fun k : Fin 11 =>
        (((setEdgeFlip c v).eo (lift11 k)).val))).sum =
        ((List.finRange 11).map (fun k : Fin 11 => digit2 v k.val)).sum := by
      congr 1
    rw [hsum11]
    have heo11 : ((setEdgeFlip c v).eo (11 : Fin 12)).val =
        ((List.finRange 11).map (fun k : Fin 11 => digit2 v k.val)).sum % 2 :=
      setEdgeFlip_eo_val_ge c v (11 : Fin 12) (by decide)
    rw [heo11]
    omega
  · simpa [setEdgeFlip] using hpar

set_option maxRecDepth 100000 in
theorem unrankSlice_spec (r : Fin N_SLICE) :
    (unrankSlice r.val).toList.length = 4 ∧
    (unrankSlice r.val).toList.getD 0 99 < (unrankSlice r.val).toList.getD 1 99 ∧
    (unrankSlice r.val).toList.getD 1 99 < (unrankSlice r.val).toList.getD 2 99 ∧
    (unrankSlice r.val).toList.getD 2 99 < (unrankSlice r.val).toList.getD 3 99 ∧
    (unrankSlice r.val).toList.getD 3 99 < 12 ∧
    sliceRankSum (unrankSlice r.val).toList 1 = r.val := by
  revert r
  decide

theorem middlePositions_length {c : Cube} (hep : IsPerm c.ep) :
    (middlePositions c).length = 4 := by
  unfold middlePositions
  rw [List.length_map]
  rw [← List.countP_eq_length_filter]
  have hmap : ((List.finRange 12).map c.ep).countP (fun piece : Fin 12 => decide (8 <= piece.val)) =
      (List.finRange 12).countP (fun pos : Fin 12 => decide (8 <= (c.ep pos).val)) := by
    rw [List.countP_map]
    rfl
  rw [← hmap]
  have hcount := List.Perm.countP_eq (fun p : Fin 12 => decide (8 <= p.val)) hep
  rw [hcount]
  decide

theorem middlePositions_pairwise (c : Cube) :
    (middlePositions c).Pairwise (· < ·) := by
  unfold middlePositions
  have hpwFin : List.Pairwise (· < ·) (List.finRange 12) := List.pairwise_lt_finRange 12
  have hpwFilt : List.Pairwise (· < ·)
      ((List.finRange 12).filter (fun pos : Fin 12 => decide (8 <= (c.ep pos).val))) :=
    List.Pairwise.sublist (List.filter_sublist) hpwFin
  exact List.Pairwise.map Fin.val (fun a b h => h) hpwFilt

theorem middlePositions_lt (c : Cube) : ∀ x ∈ middlePositions c, x < 12 := by
  intro x hx
  unfold middlePositions at hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange] at hx
  rcases hx with ⟨pos, _, rfl⟩
  exact pos.isLt

theorem list_eq_four_of_length {α : Type} {l : List α} (hlen : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  match l with
  | [] => simp at hlen
  | [a] => simp at hlen
  | [a, b] => simp at hlen
  | [a, b, c] => simp at hlen
  | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

theorem sliceCombination_lt {c : Cube} (hc : Valid c) : sliceCombination c < N_SLICE := by
  rcases hc with ⟨_, hep, _, _, _⟩
  have hlen := middlePositions_length hep
  have hpw := middlePositions_pairwise c
  have hmem := middlePositions_lt c
  obtain ⟨a, b, e, d, hmid⟩ := list_eq_four_of_length hlen
  unfold sliceCombination
  rw [hmid] at hpw hmem ⊢
  have hord : a < b ∧ b < e ∧ e < d := by
    have h1 : a < b := by
      have := List.Pairwise.rel_getElem_of_lt (l := [a, b, e, d]) (R := (· < ·)) (by simp) (by simp) hpw (by decide : (0:Nat) < 1)
      simpa using this
    have h2 : b < e := by
      have := List.Pairwise.rel_getElem_of_lt (l := [a, b, e, d]) (R := (· < ·)) (by simp) (by simp) hpw (by decide : (1:Nat) < 2)
      simpa using this
    have h3 : e < d := by
      have := List.Pairwise.rel_getElem_of_lt (l := [a, b, e, d]) (R := (· < ·)) (by simp) (by simp) hpw (by decide : (2:Nat) < 3)
      simpa using this
    exact ⟨h1,h2,h3⟩
  have ha12 : a < 12 := hmem a (by simp)
  have hb12 : b < 12 := hmem b (by simp)
  have he12 : e < 12 := hmem e (by simp)
  have hd12 : d < 12 := hmem d (by simp)
  have ha : a < 9 := by omega
  have hb : b < 10 := by omega
  have he : e < 11 := by omega
  have hd : d < 12 := hd12
  have b1 : binom a 1 ≤ 8 := (by decide : ∀ m : Fin 9, binom m.val 1 ≤ 8) ⟨a, ha⟩
  have b2 : binom b 2 ≤ 36 := (by decide : ∀ m : Fin 10, binom m.val 2 ≤ 36) ⟨b, hb⟩
  have b3 : binom e 3 ≤ 120 := (by decide : ∀ m : Fin 11, binom m.val 3 ≤ 120) ⟨e, he⟩
  have b4 : binom d 4 ≤ 330 := (by decide : ∀ m : Fin 12, binom m.val 4 ≤ 330) ⟨d, hd⟩
  simp only [sliceRankSum, N_SLICE]
  have b2' : binom b (1 + 1) ≤ 36 := b2
  have b3' : binom e (1 + 1 + 1) ≤ 120 := b3
  have b4' : binom d (1 + 1 + 1 + 1) ≤ 330 := b4
  omega

end LdltColorCube
