import LdltColorCube.Rng

/-!
# Seeded-state, scramble, and mask proofs
-/

namespace LdltColorCube

theorem sum_map_getD_finRange {α : Type} (l : List α) (d : α) (f : α → Nat) :
    ((List.finRange l.length).map (fun i : Fin l.length => f (l.getD i.val d))).sum =
      (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons]
    rw [List.finRange_succ]
    simp only [List.map_cons, List.sum_cons]
    have htail : ((List.map Fin.succ (List.finRange as.length)).map
        (fun i : Fin (as.length + 1) => f ((a :: as).getD i.val d))).sum =
        ((List.finRange as.length).map (fun i : Fin as.length => f (as.getD i.val d))).sum := by
      rw [List.map_map]
      rfl
    rw [htail, ih]
    simp

theorem drawCoList_length (rng : SplitMix64) : ∀ n, (drawCoList rng n).1.length = n := by
  intro n
  induction n generalizing rng with
  | zero => rfl
  | succ n ih =>
    unfold drawCoList
    simp only [List.length_cons]
    rw [ih]

theorem drawEoList_length (rng : SplitMix64) : ∀ n, (drawEoList rng n).1.length = n := by
  intro n
  induction n generalizing rng with
  | zero => rfl
  | succ n ih =>
    unfold drawEoList
    simp only [List.length_cons]
    rw [ih]

theorem coSum_coOfDigits (base : Cube) (digits : List (Fin 3)) (hd : digits.length = 7) :
    coSum { base with co := coOfDigits digits } % 3 = 0 := by
  have hsplit := coSum_split { base with co := coOfDigits digits }
  rw [hsplit]
  have hfirst : ((List.finRange 7).map (fun k : Fin 7 =>
      ((({ base with co := coOfDigits digits } : Cube).co (lift7 k)).val))).sum =
      (digits.map Fin.val).sum := by
    have hmap : ((List.finRange 7).map (fun k : Fin 7 =>
        ((({ base with co := coOfDigits digits } : Cube).co (lift7 k)).val))) =
        ((List.finRange 7).map (fun k : Fin 7 =>
          (digits.getD k.val (0 : Fin 3)).val)) := by
      apply List.map_congr_left
      intro k _
      unfold coOfDigits lift7
      simp only [dite_eq_left (show k.val < 7 from k.isLt)]
    rw [hmap]
    have hnd := sum_map_getD_finRange digits (0 : Fin 3) Fin.val
    rw [hd] at hnd
    exact hnd
  rw [hfirst]
  have hlast : (({ base with co := coOfDigits digits } : Cube).co (7 : Fin 8)).val =
      (3 - (digits.map Fin.val).sum % 3) % 3 := by
    unfold coOfDigits
    simp only [dite_eq_right (show ¬ (7 : Fin 8).val < 7 by decide)]
  rw [hlast]
  omega

theorem eoSum_eoOfDigits (base : Cube) (digits : List (Fin 2)) (hd : digits.length = 11) :
    eoSum { base with eo := eoOfDigits digits } % 2 = 0 := by
  have hsplit := eoSum_split { base with eo := eoOfDigits digits }
  rw [hsplit]
  have hfirst : ((List.finRange 11).map (fun k : Fin 11 =>
      ((({ base with eo := eoOfDigits digits } : Cube).eo (lift11 k)).val))).sum =
      (digits.map Fin.val).sum := by
    have hmap : ((List.finRange 11).map (fun k : Fin 11 =>
        ((({ base with eo := eoOfDigits digits } : Cube).eo (lift11 k)).val))) =
        ((List.finRange 11).map (fun k : Fin 11 =>
          (digits.getD k.val (0 : Fin 2)).val)) := by
      apply List.map_congr_left
      intro k _
      unfold eoOfDigits lift11
      simp only [dite_eq_left (show k.val < 11 from k.isLt)]
    rw [hmap]
    have hnd := sum_map_getD_finRange digits (0 : Fin 2) Fin.val
    rw [hd] at hnd
    exact hnd
  rw [hfirst]
  have hlast : (({ base with eo := eoOfDigits digits } : Cube).eo (11 : Fin 12)).val =
      (digits.map Fin.val).sum % 2 := by
    unfold eoOfDigits
    simp only [dite_eq_right (show ¬ (11 : Fin 12).val < 11 by decide)]
  rw [hlast]
  omega


theorem epParity_lt_two (ep : Fin 12 → Fin 12) : epParity ep < 2 := by
  unfold epParity invParityFin
  exact Nat.mod_lt _ (by decide)

theorem cpParity_lt_two (cp : Fin 8 → Fin 8) : cpParity cp < 2 := by
  unfold cpParity invParityFin
  exact Nat.mod_lt _ (by decide)

theorem epParity_swap_last {ep : Fin 12 → Fin 12} (hp : IsPerm ep) :
    epParity (swapFin ep (10 : Fin 12) (11 : Fin 12)) = (epParity ep + 1) % 2 := by
  have hinj := injective_of_isPerm hp
  have habFin : (10 : Fin 12) ≠ 11 := by decide
  have hab : ep 10 ≠ ep 11 := fun h => habFin (hinj h)
  have habVal : (ep 10).val ≠ (ep 11).val := fun h => hab (Fin.ext h)
  let pre : List Nat :=
    [(ep 0).val, (ep 1).val, (ep 2).val, (ep 3).val, (ep 4).val,
     (ep 5).val, (ep 6).val, (ep 7).val, (ep 8).val, (ep 9).val]
  have hL : List.map Fin.val (List.map (swapFin ep (10 : Fin 12) (11 : Fin 12)) (List.finRange 12)) =
      pre ++ [(ep 11).val, (ep 10).val] := rfl
  have hR : List.map Fin.val (List.map ep (List.finRange 12)) =
      pre ++ [(ep 10).val, (ep 11).val] := rfl
  unfold epParity invParityFin
  rw [hL, hR]
  have hstep := invCount_swap_mid pre [] (ep 10).val (ep 11).val habVal
  omega

theorem parity_eq_of_bne {a b : Nat} (ha : a < 2) (hb : b < 2)
    (h : (a != b) = true) : a = (b + 1) % 2 := by
  have hne : a ≠ b := by
    intro heq
    subst a
    simp at h
  omega

theorem parity_eq_of_not_bne {a b : Nat} (h : (a != b) = false) : a = b := by
  by_cases heq : a = b
  · exact heq
  · have : (a != b) = true := by simp [heq]
    rw [this] at h
    cases h

theorem coSum_congr_co {c1 c2 : Cube} (h : c1.co = c2.co) : coSum c1 = coSum c2 := by
  unfold coSum
  rw [h]

theorem eoSum_congr_eo {c1 c2 : Cube} (h : c1.eo = c2.eo) : eoSum c1 = eoSum c2 := by
  unfold eoSum
  rw [h]

theorem uniformState_cp (seed : UInt64) :
    (uniformState seed).cp = (fisherYates (n := 8) (SplitMix64.new seed)).1 := rfl

theorem uniformState_co (seed : UInt64) :
    (uniformState seed).co =
      coOfDigits (drawCoList (fisherYates (n := 8) (SplitMix64.new seed)).2 7).1 := rfl

theorem uniformState_ep (seed : UInt64) :
    (uniformState seed).ep =
      let cp := (fisherYates (n := 8) (SplitMix64.new seed)).1
      let ep := (fisherYates (n := 12)
        (drawCoList (fisherYates (n := 8) (SplitMix64.new seed)).2 7).2).1
      if (cpParity cp != epParity ep) = true then
        swapFin ep (10 : Fin 12) (11 : Fin 12)
      else ep := rfl

theorem uniformState_eo (seed : UInt64) :
    (uniformState seed).eo =
      eoOfDigits (drawEoList
        (fisherYates (n := 12)
          (drawCoList (fisherYates (n := 8) (SplitMix64.new seed)).2 7).2).2 11).1 := rfl

theorem uniformState_valid (seed : UInt64) : Valid (uniformState seed) := by
  let cp := (fisherYates (n := 8) (SplitMix64.new seed)).1
  let rng1 := (fisherYates (n := 8) (SplitMix64.new seed)).2
  let coD := (drawCoList rng1 7).1
  let ep0 := (fisherYates (n := 12) (drawCoList rng1 7).2).1
  let eoD := (drawEoList
    (fisherYates (n := 12) (drawCoList rng1 7).2).2 11).1
  have hcp : (uniformState seed).cp = cp := rfl
  have hco : (uniformState seed).co = coOfDigits coD := rfl
  have hep : (uniformState seed).ep =
      if (cpParity cp != epParity ep0) = true then
        swapFin ep0 (10 : Fin 12) (11 : Fin 12)
      else ep0 := rfl
  have heo : (uniformState seed).eo = eoOfDigits eoD := rfl
  have hcpPerm : IsPerm (uniformState seed).cp := by
    rw [hcp]; exact fisherYates_isPerm 8 (SplitMix64.new seed)
  have hep0Perm : IsPerm ep0 := by
    unfold ep0; exact fisherYates_isPerm 12 (drawCoList rng1 7).2
  have hepPerm : IsPerm (uniformState seed).ep := by
    rw [hep]
    split
    · exact isPerm_swapFin hep0Perm 10 11
    · exact hep0Perm
  have hcoSum : coSum (uniformState seed) % 3 = 0 := by
    have hlen : coD.length = 7 := by
      unfold coD; exact drawCoList_length rng1 7
    have hcongr : coSum (uniformState seed) =
        coSum { (uniformState seed) with co := coOfDigits coD } := by
      apply coSum_congr_co
      exact hco
    rw [hcongr]
    exact coSum_coOfDigits (uniformState seed) coD hlen
  have heoSum : eoSum (uniformState seed) % 2 = 0 := by
    have hlen : eoD.length = 11 := by
      unfold eoD; exact drawEoList_length _ 11
    have hcongr : eoSum (uniformState seed) =
        eoSum { (uniformState seed) with eo := eoOfDigits eoD } := by
      apply eoSum_congr_eo
      exact heo
    rw [hcongr]
    exact eoSum_eoOfDigits (uniformState seed) eoD hlen
  have hpar : cpParity (uniformState seed).cp = epParity (uniformState seed).ep := by
    rw [hcp, hep]
    by_cases hcond : (cpParity cp != epParity ep0) = true
    · simp only [hcond, ite_true]
      have hswap := epParity_swap_last hep0Perm
      have hstar : cpParity cp = (epParity ep0 + 1) % 2 :=
        parity_eq_of_bne (cpParity_lt_two cp) (epParity_lt_two ep0) hcond
      rw [hswap, hstar]
    · have hfalse : (cpParity cp != epParity ep0) = false := by
        cases hb : (cpParity cp != epParity ep0) with
        | false => rfl
        | true => exact absurd hb hcond
      simp only [hcond]
      exact parity_eq_of_not_bne hfalse
  exact ⟨hcpPerm, hepPerm, hcoSum, heoSum, hpar⟩

end LdltColorCube
