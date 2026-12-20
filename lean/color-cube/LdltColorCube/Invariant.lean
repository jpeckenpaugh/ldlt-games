import LdltColorCube.Geometry

/-!
# Transition invariants and move laws

Kernel-checked proofs that every face turn preserves permutation, orientation
sum, parity, and hence `Valid`; that inverse moves cancel; and that every face
turn has order four on all cubes.
-/

namespace LdltColorCube

theorem sum_map_mod (m : Nat) (l : List Nat) :
    ((l.map (fun x => x % m)).sum) % m = l.sum % m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (x % m + (xs.map fun x => x % m).sum) % m =
        (x + (xs.map fun x => x % m).sum) % m := Nat.mod_add_mod x m _
    rw [h1]
    rw [Nat.add_mod x _ m, Nat.add_mod x xs.sum m, ih]

theorem sum_map_fun_mod {α : Type} (m : Nat) (f : α → Nat) (l : List α) :
    ((l.map (fun i => f i % m)).sum) % m = (l.map f).sum % m := by
  have h := sum_map_mod m (l.map f)
  simpa [List.map_map, Function.comp_def] using h

theorem sum_map_add {α : Type} (f g : α → Nat) (l : List α) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_perm {n : Nat} (p : Fin n → Fin n)
    (h : List.Perm ((List.finRange n).map p) (List.finRange n))
    (f : Fin n → Nat) :
    ((List.finRange n).map (fun i => f (p i))).sum =
      ((List.finRange n).map f).sum := by
  have hmap := List.Perm.map f h
  have hleft : ((List.finRange n).map p).map f =
      (List.finRange n).map (fun i => f (p i)) := by
    simp [List.map_map, Function.comp_def]
  rw [← hleft]
  exact List.Perm.sum_nat hmap

def transCoTotal (m : Move) : Nat :=
  ((List.finRange 8).map (fun i => (transCoFun m i).val)).sum

def transEoTotal (m : Move) : Nat :=
  ((List.finRange 12).map (fun i => (transEoFun m i).val)).sum

theorem transCoTotal_mod3 (m : Move) : transCoTotal m % 3 = 0 := by
  cases m <;> decide

theorem transEoTotal_mod2 (m : Move) : transEoTotal m % 2 = 0 := by
  cases m <;> decide

theorem coSum_apply_mod (c : Cube) (m : Move) :
    coSum (apply c m) % 3 = (coSum c + transCoTotal m) % 3 := by
  unfold coSum transCoTotal
  simp only [apply_co, addMod3_val]
  rw [sum_map_fun_mod 3 (fun i : Fin 8 =>
    (c.co (transCpFun m i)).val + (transCoFun m i).val) (List.finRange 8)]
  rw [sum_map_add (fun i : Fin 8 => (c.co (transCpFun m i)).val)
    (fun i : Fin 8 => (transCoFun m i).val) (List.finRange 8)]
  have hreindex := sum_map_perm (transCpFun m) (transCp_isPerm m)
    (fun j : Fin 8 => (c.co j).val)
  rw [hreindex]

theorem eoSum_apply_mod (c : Cube) (m : Move) :
    eoSum (apply c m) % 2 = (eoSum c + transEoTotal m) % 2 := by
  unfold eoSum transEoTotal
  simp only [apply_eo, addMod2_val]
  rw [sum_map_fun_mod 2 (fun i : Fin 12 =>
    (c.eo (transEpFun m i)).val + (transEoFun m i).val) (List.finRange 12)]
  rw [sum_map_add (fun i : Fin 12 => (c.eo (transEpFun m i)).val)
    (fun i : Fin 12 => (transEoFun m i).val) (List.finRange 12)]
  have hreindex := sum_map_perm (transEpFun m) (transEp_isPerm m)
    (fun j : Fin 12 => (c.eo j).val)
  rw [hreindex]

theorem cpSwaps_eq_fin (m : Move) :
    applySwaps (List.finRange 8) (cpSwaps m) =
      (List.finRange 8).map (transCpFun m) := by
  cases m <;> decide

theorem epSwaps_eq_fin (m : Move) :
    applySwaps (List.finRange 12) (epSwaps m) =
      (List.finRange 12).map (transEpFun m) := by
  cases m <;> decide

theorem cpFinList_apply (c : Cube) (m : Move) :
    ((List.finRange 8).map (apply c m).cp) =
      applySwaps ((List.finRange 8).map c.cp) (cpSwaps m) := by
  have hmap := applySwaps_map c.cp (List.finRange 8) (cpSwaps m)
  rw [cpSwaps_eq_fin] at hmap
  have hsimp : ((List.finRange 8).map (transCpFun m)).map c.cp =
      (List.finRange 8).map (apply c m).cp := by
    simp [List.map_map, Function.comp_def, apply]
  rw [hsimp] at hmap
  exact hmap

theorem epFinList_apply (c : Cube) (m : Move) :
    ((List.finRange 12).map (apply c m).ep) =
      applySwaps ((List.finRange 12).map c.ep) (epSwaps m) := by
  have hmap := applySwaps_map c.ep (List.finRange 12) (epSwaps m)
  rw [epSwaps_eq_fin] at hmap
  have hsimp : ((List.finRange 12).map (transEpFun m)).map c.ep =
      (List.finRange 12).map (apply c m).ep := by
    simp [List.map_map, Function.comp_def, apply]
  rw [hsimp] at hmap
  exact hmap

theorem nodup_finRange_map_of_isPerm {n : Nat} {f : Fin n → Fin n}
    (h : IsPerm f) : ((List.finRange n).map f).Nodup := by
  have hfin : (List.finRange n).Nodup := List.nodup_finRange n
  exact (h.symm).nodup hfin

theorem cpParity_apply (c : Cube) (m : Move) (hp : IsPerm c.cp) :
    cpParity (apply c m).cp =
      (cpParity c.cp + (cpSwaps m).length) % 2 := by
  unfold cpParity
  rw [cpFinList_apply]
  have hnd := nodup_finRange_map_of_isPerm hp
  have hk : ∀ k ∈ cpSwaps m, k + 1 < ((List.finRange 8).map c.cp).length := by
    intro k hk0
    have hv := cpSwaps_valid m k hk0
    simp [hv]
  exact invParityFin_applySwaps hnd (cpSwaps m) hk

theorem epParity_apply (c : Cube) (m : Move) (hp : IsPerm c.ep) :
    epParity (apply c m).ep =
      (epParity c.ep + (epSwaps m).length) % 2 := by
  unfold epParity
  rw [epFinList_apply]
  have hnd := nodup_finRange_map_of_isPerm hp
  have hk : ∀ k ∈ epSwaps m, k + 1 < ((List.finRange 12).map c.ep).length := by
    intro k hk0
    have hv := epSwaps_valid m k hk0
    simp [hv]
  exact invParityFin_applySwaps hnd (epSwaps m) hk

theorem isPerm_cp_apply (c : Cube) (m : Move) (hp : IsPerm c.cp) :
    IsPerm (apply c m).cp := by
  have hcomp : IsPerm (fun i => c.cp (transCpFun m i)) :=
    Perm.map_apply hp (transCp_isPerm m)
  simpa [apply] using hcomp

theorem isPerm_ep_apply (c : Cube) (m : Move) (hp : IsPerm c.ep) :
    IsPerm (apply c m).ep := by
  have hcomp : IsPerm (fun i => c.ep (transEpFun m i)) :=
    Perm.map_apply hp (transEp_isPerm m)
  simpa [apply] using hcomp

theorem apply_preserves_valid {c : Cube} (hc : Valid c) (m : Move) :
    Valid (apply c m) := by
  rcases hc with ⟨hcp, hep, hco, heo, hpar⟩
  refine ⟨isPerm_cp_apply c m hcp, isPerm_ep_apply c m hep, ?_, ?_, ?_⟩
  · rw [coSum_apply_mod, Nat.add_mod, hco, transCoTotal_mod3]
  · rw [eoSum_apply_mod, Nat.add_mod, heo, transEoTotal_mod2]
  · rw [cpParity_apply c m hcp, epParity_apply c m hep, hpar]
    have hlen := cpSwaps_parity_eq_epSwaps m
    omega

theorem applyAll_preserves_valid {c : Cube} (hc : Valid c) (ms : List Move) :
    Valid (applyAll c ms) := by
  induction ms generalizing c with
  | nil => exact hc
  | cons m ms ih =>
    exact ih (apply_preserves_valid hc m)

theorem solved_valid : Valid Cube.solved := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold IsPerm; simp [Cube.solved]
  · unfold IsPerm; simp [Cube.solved]
  · unfold coSum Cube.solved; decide
  · unfold eoSum Cube.solved; decide
  · unfold cpParity epParity invParityFin Cube.solved; decide

theorem Valid.isValid {c : Cube} (h : Valid c) : isValid c = true :=
  (isValid_eq_true_iff c).2 h

/-- Any state reachable from the solved cube by face turns is valid. -/
theorem applyAll_solved_valid (ms : List Move) :
    Valid (applyAll Cube.solved ms) :=
  applyAll_preserves_valid solved_valid ms

theorem applyAll_append (c : Cube) (l1 l2 : List Move) :
    applyAll c (l1 ++ l2) = applyAll (applyAll c l1) l2 := by
  induction l1 generalizing c with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append, applyAll]
    exact ih (apply c m)

theorem cube_ext {c1 c2 : Cube} (hcp : c1.cp = c2.cp) (hco : c1.co = c2.co)
    (hep : c1.ep = c2.ep) (heo : c1.eo = c2.eo) : c1 = c2 := by
  cases c1 with
  | mk cp1 co1 ep1 eo1 =>
    cases c2 with
    | mk cp2 co2 ep2 eo2 =>
      simp only at hcp hco hep heo
      rw [hcp, hco, hep, heo]

/-! ## Inverse cancellation and order-four laws -/

theorem inverse_cp_ok (m : Move) : ∀ i : Fin 8,
    transCpFun m (transCpFun (Move.inverse m) i) = i := by
  cases m <;> decide

theorem inverse_co_ok (m : Move) : ∀ i : Fin 8, ∀ a : Fin 3,
    addMod3 (addMod3 a
      (transCoFun m (transCpFun (Move.inverse m) i)))
      (transCoFun (Move.inverse m) i) = a := by
  cases m <;> decide

theorem inverse_ep_ok (m : Move) : ∀ i : Fin 12,
    transEpFun m (transEpFun (Move.inverse m) i) = i := by
  cases m <;> decide

theorem inverse_eo_ok (m : Move) : ∀ i : Fin 12, ∀ a : Fin 2,
    addMod2 (addMod2 a
      (transEoFun m (transEpFun (Move.inverse m) i)))
      (transEoFun (Move.inverse m) i) = a := by
  cases m <;> decide

theorem apply_inverse_cancel (c : Cube) (m : Move) :
    apply (apply c m) (Move.inverse m) = c := by
  apply cube_ext
  · funext i
    simp only [apply_cp]
    exact congrArg c.cp (inverse_cp_ok m i)
  · funext i
    simp only [apply_co]
    rw [inverse_cp_ok m i]
    exact inverse_co_ok m i (c.co i)
  · funext i
    simp only [apply_ep]
    exact congrArg c.ep (inverse_ep_ok m i)
  · funext i
    simp only [apply_eo]
    rw [inverse_ep_ok m i]
    exact inverse_eo_ok m i (c.eo i)

theorem apply_apply_inverse (c : Cube) (m : Move) :
    apply (apply c m) (Move.inverse m) = c := apply_inverse_cancel c m

theorem move_order_four_cp (m : Move) : ∀ i : Fin 8,
    transCpFun m (transCpFun m (transCpFun m (transCpFun m i))) = i := by
  cases m <;> decide

theorem move_order_four_co (m : Move) : ∀ i : Fin 8, ∀ a : Fin 3,
    addMod3 (addMod3 (addMod3 (addMod3 a
      (transCoFun m (transCpFun m (transCpFun m (transCpFun m i)))))
      (transCoFun m (transCpFun m (transCpFun m i))))
      (transCoFun m (transCpFun m i)))
      (transCoFun m i) = a := by
  cases m <;> decide

theorem move_order_four_ep (m : Move) : ∀ i : Fin 12,
    transEpFun m (transEpFun m (transEpFun m (transEpFun m i))) = i := by
  cases m <;> decide

theorem move_order_four_eo (m : Move) : ∀ i : Fin 12, ∀ a : Fin 2,
    addMod2 (addMod2 (addMod2 (addMod2 a
      (transEoFun m (transEpFun m (transEpFun m (transEpFun m i)))))
      (transEoFun m (transEpFun m (transEpFun m i))))
      (transEoFun m (transEpFun m i)))
      (transEoFun m i) = a := by
  cases m <;> decide

theorem apply_order_four (c : Cube) (m : Move) :
    apply (apply (apply (apply c m) m) m) m = c := by
  apply cube_ext
  · funext i
    simp only [apply_cp]
    have h := move_order_four_cp m i
    -- c.cp on both sides
    rw [show transCpFun m (transCpFun m (transCpFun m (transCpFun m i))) = i from h]
  · funext i
    simp only [apply_co]
    rw [move_order_four_cp m i]
    exact move_order_four_co m i (c.co i)
  · funext i
    simp only [apply_ep]
    rw [show transEpFun m (transEpFun m (transEpFun m (transEpFun m i))) = i from move_order_four_ep m i]
  · funext i
    simp only [apply_eo]
    rw [move_order_four_ep m i]
    exact move_order_four_eo m i (c.eo i)

end LdltColorCube
