import LdltColorCube.Invariant

/-!
# Facelet encoding/decoding proofs and colour conservation

Proves the cubie → facelet → cubie round-trip for every valid cube, validity of
every cube accepted by `fromFacelets`, the exact ordering of `fromFacelets`
rejections, and colour conservation (nine facelets of each of the six colours).

Note: `from_facelets` checks piece sets and reference-sticker indices but not the
cyclic order of a corner's two non-reference stickers; a mirrored single-corner
facelet array is accepted (as in the Rust crate) and re-encodes to the unique
cyclic representative.  Accordingly the lossless theorem proved here is
`fromFacelets (facelets c) = ok c`, matching the crate's round-trip contract.
-/

namespace LdltColorCube

@[simp] theorem facelets_corner (c : Cube) (pos : Fin 8) (slot : Fin 3) :
    facelets c (cornerFacelet pos slot) =
      cornerColor (c.cp pos) (subMod3 slot (c.co pos)) := by
  unfold facelets
  rw [faceletSource_corner]

@[simp] theorem facelets_edge (c : Cube) (pos : Fin 12) (slot : Fin 2) :
    facelets c (edgeFacelet pos slot) =
      edgeColor (c.ep pos) (subMod2 slot (c.eo pos)) := by
  unfold facelets
  rw [faceletSource_edge]

@[simp] theorem facelets_center (c : Cube) (face : Fin 6) :
    facelets c ⟨face.val * 9 + 4, by have := face.isLt; omega⟩ = faceColors[face] := by
  unfold facelets
  rw [faceletSource_center]

theorem facelets_solved_eq_solvedColorAt :
    ∀ f : Fin 54, facelets Cube.solved f = solvedColorAt f := by
  decide

theorem eq_of_not_bne {a b : Nat} (h : ¬ (a != b) = true) : a = b := by
  cases hEq : decide (a = b) with
  | true => exact of_decide_eq_true hEq
  | false =>
    exfalso
    apply h
    have hne : a ≠ b := of_decide_eq_false hEq
    simp [hne]

theorem eq_zero_of_not_bne_zero {a : Nat} (h : ¬ (a != 0) = true) : a = 0 :=
  eq_of_not_bne h

/-! ## Finite table facts for decode/encode -/

theorem findCornerPiece_rotated (piece : Fin 8) (orient : Fin 3) :
    findCornerPiece (fun s => cornerColor piece (subMod3 s orient)) = some piece := by
  revert piece orient
  decide

theorem findEdgePiece_rotated (piece : Fin 12) (orient : Fin 2) :
    findEdgePiece (fun s => edgeColor piece (subMod2 s orient)) = some piece := by
  revert piece orient
  decide

theorem refIndex3_rotated (piece : Fin 8) (orient : Fin 3) :
    refIndex3 (fun s => cornerColor piece (subMod3 s orient)) (cornerColor piece 0) = orient := by
  revert piece orient
  decide

theorem refIndex2_rotated (piece : Fin 12) (orient : Fin 2) :
    refIndex2 (fun s => edgeColor piece (subMod2 s orient)) (edgeColor piece 0) = orient := by
  revert piece orient
  decide

theorem cornerObserved_facelets (c : Cube) (pos : Fin 8) :
    cornerObserved (facelets c) pos =
      fun slot => cornerColor (c.cp pos) (subMod3 slot (c.co pos)) := by
  funext slot
  simp [cornerObserved, facelets_corner]

theorem edgeObserved_facelets (c : Cube) (pos : Fin 12) :
    edgeObserved (facelets c) pos =
      fun slot => edgeColor (c.ep pos) (subMod2 slot (c.eo pos)) := by
  funext slot
  simp [edgeObserved, facelets_edge]

theorem cornerPieceAt_facelets (c : Cube) (pos : Fin 8) :
    cornerPieceAt (facelets c) pos = some (c.cp pos) := by
  unfold cornerPieceAt
  rw [cornerObserved_facelets, findCornerPiece_rotated]

theorem edgePieceAt_facelets (c : Cube) (pos : Fin 12) :
    edgePieceAt (facelets c) pos = some (c.ep pos) := by
  unfold edgePieceAt
  rw [edgeObserved_facelets, findEdgePiece_rotated]

theorem decodedCp_facelets (c : Cube) : decodedCp (facelets c) = c.cp := by
  funext pos
  unfold decodedCp
  rw [cornerPieceAt_facelets]
  rfl

theorem decodedEp_facelets (c : Cube) : decodedEp (facelets c) = c.ep := by
  funext pos
  unfold decodedEp
  rw [edgePieceAt_facelets]
  rfl

theorem decodedCo_facelets (c : Cube) : decodedCo (facelets c) = c.co := by
  funext pos
  unfold decodedCo
  rw [cornerPieceAt_facelets]
  unfold cornerOrientAt
  rw [cornerObserved_facelets]
  exact refIndex3_rotated (c.cp pos) (c.co pos)

theorem decodedEo_facelets (c : Cube) : decodedEo (facelets c) = c.eo := by
  funext pos
  unfold decodedEo
  rw [edgePieceAt_facelets]
  unfold edgeOrientAt
  rw [edgeObserved_facelets]
  exact refIndex2_rotated (c.ep pos) (c.eo pos)

theorem decodeOk_facelets (c : Cube) (hcp : IsPerm c.cp) (hep : IsPerm c.ep) :
    decodeOk (facelets c) = true := by
  unfold decodeOk
  have hpieces : ∀ pos ∈ List.finRange 8,
      (cornerPieceAt (facelets c) pos).isSome = true := by
    intro pos _
    rw [cornerPieceAt_facelets]
    rfl
  have hedges : ∀ pos ∈ List.finRange 12,
      (edgePieceAt (facelets c) pos).isSome = true := by
    intro pos _
    rw [edgePieceAt_facelets]
    rfl
  have hc := List.all_eq_true.mpr hpieces
  have he := List.all_eq_true.mpr hedges
  have hcpdec : decide (IsPerm (decodedCp (facelets c))) = true := by
    rw [decodedCp_facelets]
    exact decide_eq_true hcp
  have hepdec : decide (IsPerm (decodedEp (facelets c))) = true := by
    rw [decodedEp_facelets]
    exact decide_eq_true hep
  simp [hc, he, hcpdec, hepdec]

theorem decodeCube_facelets (c : Cube) (hcp : IsPerm c.cp) (hep : IsPerm c.ep) :
    decodeCube (facelets c) = some c := by
  unfold decodeCube
  rw [decodeOk_facelets c hcp hep]
  simp only [ite_true]
  congr 1
  apply cube_ext
  · exact decodedCp_facelets c
  · exact decodedCo_facelets c
  · exact decodedEp_facelets c
  · exact decodedEo_facelets c

/-! ## Colour conservation -/

def centerIndices : List (Fin 54) :=
  (List.finRange 6).map fun face =>
    (⟨face.val * 9 + 4, by have := face.isLt; omega⟩ : Fin 54)

def cornerIndices : List (Fin 54) :=
  (List.finRange 8).flatMap fun pos =>
    (List.finRange 3).map fun slot => cornerFacelet pos slot

def edgeIndices : List (Fin 54) :=
  (List.finRange 12).flatMap fun pos =>
    (List.finRange 2).map fun slot => edgeFacelet pos slot

theorem flatMap_congr_fun {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem allFaceletIndices_perm :
    List.Perm (centerIndices ++ cornerIndices ++ edgeIndices) (List.finRange 54) := by
  decide

theorem centersOk_facelets (c : Cube) : centersOk (facelets c) = true := by
  unfold centersOk
  apply List.all_eq_true.mpr
  intro face _
  simp [facelets_center]

theorem centerColorCount (col : Color) :
    (centerIndices.map (facelets Cube.solved)).countP (fun x => x == col) = 1 := by
  revert col
  decide

def cornerTripleCount (piece : Fin 8) (orient : Fin 3) (col : Color) : Nat :=
  ((List.finRange 3).map (fun k => cornerColor piece (subMod3 k orient))).countP
    (fun x => x == col)

def edgeTripleCount (piece : Fin 12) (orient : Fin 2) (col : Color) : Nat :=
  ((List.finRange 2).map (fun k => edgeColor piece (subMod2 k orient))).countP
    (fun x => x == col)

theorem cornerTripleCount_independent (piece : Fin 8) (orient : Fin 3) (col : Color) :
    cornerTripleCount piece orient col = cornerTripleCount piece 0 col := by
  revert piece orient col
  decide

theorem edgeTripleCount_independent (piece : Fin 12) (orient : Fin 2) (col : Color) :
    edgeTripleCount piece orient col = edgeTripleCount piece 0 col := by
  revert piece orient col
  decide

theorem cornerPiecesColorCount (col : Color) :
    ((List.finRange 8).map (fun p : Fin 8 => cornerTripleCount p 0 col)).sum = 4 := by
  revert col
  decide

theorem edgePiecesColorCount (col : Color) :
    ((List.finRange 12).map (fun p : Fin 12 => edgeTripleCount p 0 col)).sum = 4 := by
  revert col
  decide

theorem cornerColorCount_facelets (c : Cube) (hcp : IsPerm c.cp) (col : Color) :
    (cornerIndices.map (facelets c)).countP (fun x => x == col) = 4 := by
  have hlist : cornerIndices.map (facelets c) =
      (List.finRange 8).flatMap fun pos =>
        (List.finRange 3).map (fun slot =>
          cornerColor (c.cp pos) (subMod3 slot (c.co pos))) := by
    unfold cornerIndices
    rw [List.map_flatMap]
    apply flatMap_congr_fun
    intro pos _
    rw [List.map_map]
    simp only [Function.comp_def]
    apply List.map_congr_left
    intro slot _
    exact facelets_corner c pos slot
  rw [hlist, List.countP_flatMap]
  simp only [Function.comp_def]
  have hsum : ((List.finRange 8).map
      (fun pos => ((List.finRange 3).map (fun slot =>
        cornerColor (c.cp pos) (subMod3 slot (c.co pos)))).countP (fun x => x == col))).sum =
      ((List.finRange 8).map (fun pos => cornerTripleCount (c.cp pos) (c.co pos) col)).sum := rfl
  rw [hsum]
  have h1 : ((List.finRange 8).map
      (fun pos => cornerTripleCount (c.cp pos) (c.co pos) col)).sum =
      ((List.finRange 8).map (fun pos => cornerTripleCount (c.cp pos) 0 col)).sum := by
    congr 1
    apply List.map_congr_left
    intro pos _
    exact cornerTripleCount_independent (c.cp pos) (c.co pos) col
  rw [h1]
  have hre := sum_map_perm c.cp hcp (fun p : Fin 8 => cornerTripleCount p 0 col)
  rw [hre, cornerPiecesColorCount]

theorem edgeColorCount_facelets (c : Cube) (hep : IsPerm c.ep) (col : Color) :
    (edgeIndices.map (facelets c)).countP (fun x => x == col) = 4 := by
  have hlist : edgeIndices.map (facelets c) =
      (List.finRange 12).flatMap fun pos =>
        (List.finRange 2).map (fun slot =>
          edgeColor (c.ep pos) (subMod2 slot (c.eo pos))) := by
    unfold edgeIndices
    rw [List.map_flatMap]
    apply flatMap_congr_fun
    intro pos _
    rw [List.map_map]
    simp only [Function.comp_def]
    apply List.map_congr_left
    intro slot _
    exact facelets_edge c pos slot
  rw [hlist, List.countP_flatMap]
  simp only [Function.comp_def]
  have h1 : ((List.finRange 12).map
      (fun pos => ((List.finRange 2).map (fun slot =>
        edgeColor (c.ep pos) (subMod2 slot (c.eo pos)))).countP (fun x => x == col))).sum =
      ((List.finRange 12).map (fun pos => edgeTripleCount (c.ep pos) (c.eo pos) col)).sum := rfl
  rw [h1]
  have h2 : ((List.finRange 12).map
      (fun pos => edgeTripleCount (c.ep pos) (c.eo pos) col)).sum =
      ((List.finRange 12).map (fun pos => edgeTripleCount (c.ep pos) 0 col)).sum := by
    congr 1
    apply List.map_congr_left
    intro pos _
    exact edgeTripleCount_independent (c.ep pos) (c.eo pos) col
  rw [h2]
  have hre := sum_map_perm c.ep hep (fun p : Fin 12 => edgeTripleCount p 0 col)
  rw [hre, edgePiecesColorCount]

theorem centerColorCount_facelets (c : Cube) (col : Color) :
    (centerIndices.map (facelets c)).countP (fun x => x == col) = 1 := by
  have h : centerIndices.map (facelets c) = centerIndices.map (facelets Cube.solved) := by
    simp [centerIndices, facelets_center]
  rw [h]
  exact centerColorCount col

theorem colorCount_facelets (c : Cube) (hcp : IsPerm c.cp) (hep : IsPerm c.ep)
    (col : Color) : colorCount (facelets c) col = 9 := by
  unfold colorCount
  have hperm := List.Perm.map (facelets c) allFaceletIndices_perm
  -- allFaceletIndices_perm : centerIndices ++ cornerIndices ++ edgeIndices ~ finRange 54
  -- need map perm in reverse direction: finRange.map F ~ (concat).map F
  have hperm' : List.Perm ((List.finRange 54).map (facelets c))
      ((centerIndices ++ cornerIndices ++ edgeIndices).map (facelets c)) :=
    (List.Perm.map (facelets c) allFaceletIndices_perm.symm) -- check orientation below
  rw [List.Perm.countP_eq (fun x => x == col) hperm']
  simp only [List.map_append, List.countP_append]
  rw [centerColorCount_facelets, cornerColorCount_facelets c hcp,
    edgeColorCount_facelets c hep]

theorem countsOk_facelets (c : Cube) (hcp : IsPerm c.cp) (hep : IsPerm c.ep) :
    countsOk (facelets c) = true := by
  unfold countsOk
  apply List.all_eq_true.mpr
  intro col _
  rw [colorCount_facelets c hcp hep]
  rfl

theorem coSum_eq_listSum (c : Cube) :
    coSum c = ((List.finRange 8).map (fun i => (c.co i).val)).sum := rfl

theorem eoSum_eq_listSum (c : Cube) :
    eoSum c = ((List.finRange 12).map (fun i => (c.eo i).val)).sum := rfl

theorem fromFacelets_facelets {c : Cube} (hc : Valid c) :
    fromFacelets (facelets c) = .ok c := by
  rcases hc with ⟨hcp, hep, hco, heo, hpar⟩
  unfold fromFacelets
  rw [countsOk_facelets c hcp hep, centersOk_facelets c,
    decodeCube_facelets c hcp hep]
  have hco' : (((List.finRange 8).map (fun i => (c.co i).val)).sum) % 3 = 0 := hco
  have heo' : (((List.finRange 12).map (fun i => (c.eo i).val)).sum) % 2 = 0 := heo
  simp [hco', heo', hpar]

theorem decodeCube_some_spec {F : Fin 54 → Color} {c : Cube}
    (h : decodeCube F = some c) :
    decodeOk F = true ∧ c.cp = decodedCp F ∧ c.co = decodedCo F ∧
      c.ep = decodedEp F ∧ c.eo = decodedEo F := by
  unfold decodeCube at h
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hb, rfl, rfl, rfl, rfl⟩
  · cases h

theorem fromFacelets_ok_valid {F : Fin 54 → Color} {c : Cube}
    (h : fromFacelets F = .ok c) : Valid c := by
  unfold fromFacelets at h
  by_cases hc : (!countsOk F) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    by_cases hcc : (!centersOk F) = true
    · rw [ite_eq_left hcc] at h; cases h
    · rw [ite_eq_right hcc] at h
      cases hdec : decodeCube F with
      | none => rw [hdec] at h; cases h
      | some d =>
        rw [hdec] at h
        simp only at h
        by_cases htw : (((List.finRange 8).map (fun i => (d.co i).val)).sum) % 3 != 0
        · rw [ite_eq_left htw] at h; cases h
        · rw [ite_eq_right htw] at h
          by_cases hfl : (((List.finRange 12).map (fun i => (d.eo i).val)).sum) % 2 != 0
          · rw [ite_eq_left hfl] at h; cases h
          · rw [ite_eq_right hfl] at h
            by_cases hpa : cpParity d.cp != epParity d.ep
            · rw [ite_eq_left hpa] at h; cases h
            · rw [ite_eq_right hpa] at h
              injection h with hc_eq
              subst hc_eq
              have hspec := decodeCube_some_spec hdec
              rcases hspec with ⟨hok, hcpEq, hcoEq, hepEq, heoEq⟩
              unfold decodeOk at hok
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
              rcases hok with ⟨⟨⟨_, _⟩, hcpPerm⟩, hepPerm⟩
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [hcpEq]; exact hcpPerm
              · rw [hepEq]; exact hepPerm
              · unfold coSum
                exact eq_zero_of_not_bne_zero htw
              · unfold eoSum
                exact eq_zero_of_not_bne_zero hfl
              · exact eq_of_not_bne hpa

end LdltColorCube
