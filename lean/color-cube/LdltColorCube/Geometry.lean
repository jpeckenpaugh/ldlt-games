import LdltColorCube.Parity

/-!
# Facelet geometry, encoding/decoding, and facelet validity checks

This module mirrors `crates/ldlt-color-cube/src/{geometry,error,lib}.rs`:
the 54-facelet net, fixed centers, Kociemba corner/edge tables, lossless
cubie facelet encoding, facelet decoding, and the ordered `from_facelets`
rejection checks (`MalformedFacelets`, `InvalidCenter`, `InvalidPermutation`,
`Twist`, `Flip`, `Parity`).
-/

namespace LdltColorCube

/-- Face colours in face order `U R F D L B` (colour discriminants `U D F B R L`). -/
def faceColors : Vector Color 6 := #v[0, 4, 2, 1, 5, 3]

/-- Facelet indices of each corner position in Kociemba order. -/
def cornerFacelets : Vector (Vector (Fin 54) 3) 8 :=
  #v[#v[8, 9, 20], #v[6, 18, 38], #v[0, 36, 47], #v[2, 45, 11],
     #v[29, 26, 15], #v[27, 44, 24], #v[33, 53, 42], #v[35, 17, 51]]

/-- Facelet indices of each edge position in Kociemba order. -/
def edgeFacelets : Vector (Vector (Fin 54) 2) 12 :=
  #v[#v[5, 10], #v[7, 19], #v[3, 37], #v[1, 46],
     #v[32, 16], #v[28, 25], #v[30, 43], #v[34, 52],
     #v[23, 12], #v[21, 41], #v[50, 39], #v[48, 14]]

/-- Colour indices of each corner piece in its home position's facelet order. -/
def cornerColors : Vector (Vector Color 3) 8 :=
  #v[#v[0, 4, 2], #v[0, 2, 5], #v[0, 5, 3], #v[0, 3, 4],
     #v[1, 2, 4], #v[1, 5, 2], #v[1, 3, 5], #v[1, 4, 3]]

/-- Colour indices of each edge piece in its home position's facelet order. -/
def edgeColors : Vector (Vector Color 2) 12 :=
  #v[#v[0, 4], #v[0, 2], #v[0, 5], #v[0, 3],
     #v[1, 4], #v[1, 2], #v[1, 5], #v[1, 3],
     #v[2, 4], #v[2, 5], #v[3, 5], #v[3, 4]]

/-- Descriptor of the role of each facelet index in the 54-facelet net. -/
inductive FaceletSource
  | center (face : Fin 6)
  | corner (pos : Fin 8) (slot : Fin 3)
  | edge (pos : Fin 12) (slot : Fin 2)
  deriving DecidableEq, Repr, Inhabited

def faceletSource : Vector FaceletSource 54 :=
  #v[.corner 2 0,
    .edge 3 0,
    .corner 3 0,
    .edge 2 0,
    .center 0,
    .edge 0 0,
    .corner 1 0,
    .edge 1 0,
    .corner 0 0,
    .corner 0 1,
    .edge 0 1,
    .corner 3 2,
    .edge 8 1,
    .center 1,
    .edge 11 1,
    .corner 4 2,
    .edge 4 1,
    .corner 7 1,
    .corner 1 1,
    .edge 1 1,
    .corner 0 2,
    .edge 9 0,
    .center 2,
    .edge 8 0,
    .corner 5 2,
    .edge 5 1,
    .corner 4 1,
    .corner 5 0,
    .edge 5 0,
    .corner 4 0,
    .edge 6 0,
    .center 3,
    .edge 4 0,
    .corner 6 0,
    .edge 7 0,
    .corner 7 0,
    .corner 2 1,
    .edge 2 1,
    .corner 1 2,
    .edge 10 1,
    .center 4,
    .edge 9 1,
    .corner 6 2,
    .edge 6 1,
    .corner 5 1,
    .corner 3 1,
    .edge 3 1,
    .corner 2 2,
    .edge 11 0,
    .center 5,
    .edge 10 0,
    .corner 7 2,
    .edge 7 1,
    .corner 6 1]

def faceletSourceAt (f : Fin 54) : FaceletSource := faceletSource[f]

def cornerFacelet (pos : Fin 8) (slot : Fin 3) : Fin 54 := cornerFacelets[pos][slot]
def cornerColor (piece : Fin 8) (slot : Fin 3) : Color := cornerColors[piece][slot]
def edgeFacelet (pos : Fin 12) (slot : Fin 2) : Fin 54 := edgeFacelets[pos][slot]
def edgeColor (piece : Fin 12) (slot : Fin 2) : Color := edgeColors[piece][slot]

def faceOfFacelet (f : Fin 54) : Fin 6 :=
  ⟨f.val / 9, by have := f.isLt; omega⟩

def solvedColorAt (f : Fin 54) : Color := faceColors[faceOfFacelet f]

/-- The 54 facelet colours of a bounded cubie state.  Matches the Rust
`Cube::facelets` construction (centres fixed; corner/edge facelets coloured
from the occupying piece rotated by the position's orientation). -/
def facelets (c : Cube) (f : Fin 54) : Color :=
  match faceletSource[f] with
  | .center face => faceColors[face]
  | .corner pos slot => cornerColor (c.cp pos) (subMod3 slot (c.co pos))
  | .edge pos slot => edgeColor (c.ep pos) (subMod2 slot (c.eo pos))

theorem faceletSource_corner (pos : Fin 8) (slot : Fin 3) :
    faceletSource[cornerFacelet pos slot] = .corner pos slot := by
  unfold cornerFacelet; unfold cornerFacelets faceletSource
  revert pos slot
  decide

theorem faceletSource_edge (pos : Fin 12) (slot : Fin 2) :
    faceletSource[edgeFacelet pos slot] = .edge pos slot := by
  unfold edgeFacelet; unfold edgeFacelets faceletSource
  revert pos slot
  decide

theorem faceletSource_center (face : Fin 6) :
    faceletSource[(⟨face.val * 9 + 4, by have := face.isLt; omega⟩ : Fin 54)] =
      FaceletSource.center face := by
  unfold faceletSource
  revert face
  decide

/-! ## Facelet decoding -/

/-- Whether the three observed colours contain `needle`. -/
def contains3 (obs : Fin 3 → Color) (needle : Color) : Bool :=
  obs 0 == needle || obs 1 == needle || obs 2 == needle

def contains2 (obs : Fin 2 → Color) (needle : Color) : Bool :=
  obs 0 == needle || obs 1 == needle

/-- Membership-based comparison of a three-colour corner reading with a piece. -/
def sameSet3 (obs : Fin 3 → Color) (piece : Fin 8) : Bool :=
  contains3 obs (cornerColor piece 0) &&
  contains3 obs (cornerColor piece 1) &&
  contains3 obs (cornerColor piece 2)

/-- Membership-based comparison of a two-colour edge reading with a piece. -/
def sameSet2 (obs : Fin 2 → Color) (piece : Fin 12) : Bool :=
  contains2 obs (edgeColor piece 0) &&
  contains2 obs (edgeColor piece 1)

/-- Find the unique corner piece whose colour set matches `obs`. -/
def findCornerPiece (obs : Fin 3 → Color) : Option (Fin 8) :=
  (List.finRange 8).find? (fun piece => sameSet3 obs piece)

/-- Find the unique edge piece whose colour set matches `obs`. -/
def findEdgePiece (obs : Fin 2 → Color) : Option (Fin 12) :=
  (List.finRange 12).find? (fun piece => sameSet2 obs piece)

/-- Index of the reference colour in a three-colour corner reading. -/
def refIndex3 (obs : Fin 3 → Color) (reference : Color) : Fin 3 :=
  if obs 0 == reference then 0
  else if obs 1 == reference then 1
  else if obs 2 == reference then 2
  else 0

/-- Index of the reference colour in a two-colour edge reading. -/
def refIndex2 (obs : Fin 2 → Color) (reference : Color) : Fin 2 :=
  if obs 0 == reference then 0
  else if obs 1 == reference then 1
  else 0

def cornerObserved (F : Fin 54 → Color) (pos : Fin 8) : Fin 3 → Color :=
  fun slot => F (cornerFacelet pos slot)

def edgeObserved (F : Fin 54 → Color) (pos : Fin 12) : Fin 2 → Color :=
  fun slot => F (edgeFacelet pos slot)

def cornerPieceAt (F : Fin 54 → Color) (pos : Fin 8) : Option (Fin 8) :=
  findCornerPiece (cornerObserved F pos)

def cornerOrientAt (F : Fin 54 → Color) (pos : Fin 8) (piece : Fin 8) : Fin 3 :=
  refIndex3 (cornerObserved F pos) (cornerColor piece 0)

def edgePieceAt (F : Fin 54 → Color) (pos : Fin 12) : Option (Fin 12) :=
  findEdgePiece (edgeObserved F pos)

def edgeOrientAt (F : Fin 54 → Color) (pos : Fin 12) (piece : Fin 12) : Fin 2 :=
  refIndex2 (edgeObserved F pos) (edgeColor piece 0)

def decodedCp (F : Fin 54 → Color) (pos : Fin 8) : Fin 8 :=
  (cornerPieceAt F pos).getD 0

def decodedCo (F : Fin 54 → Color) (pos : Fin 8) : Fin 3 :=
  match cornerPieceAt F pos with
  | some piece => cornerOrientAt F pos piece
  | none => 0

def decodedEp (F : Fin 54 → Color) (pos : Fin 12) : Fin 12 :=
  (edgePieceAt F pos).getD 0

def decodedEo (F : Fin 54 → Color) (pos : Fin 12) : Fin 2 :=
  match edgePieceAt F pos with
  | some piece => edgeOrientAt F pos piece
  | none => 0

def decodeOk (F : Fin 54 → Color) : Bool :=
  (List.finRange 8).all (fun pos => (cornerPieceAt F pos).isSome) &&
  (List.finRange 12).all (fun pos => (edgePieceAt F pos).isSome) &&
  decide (IsPerm (decodedCp F)) &&
  decide (IsPerm (decodedEp F))

def decodeCube (F : Fin 54 → Color) : Option Cube :=
  if decodeOk F then
    some { cp := decodedCp F, co := decodedCo F, ep := decodedEp F, eo := decodedEo F }
  else none

/-- Errors produced when converting facelets into a legal cube state. -/
inductive CubeError
  | MalformedFacelets
  | InvalidCenter
  | InvalidPermutation
  | Twist
  | Flip
  | Parity
  deriving DecidableEq, Repr, Inhabited

def cubeErrorName : CubeError → String
  | .MalformedFacelets => "MalformedFacelets"
  | .InvalidCenter => "InvalidCenter"
  | .InvalidPermutation => "InvalidPermutation"
  | .Twist => "Twist"
  | .Flip => "Flip"
  | .Parity => "Parity"

def colorCount (F : Fin 54 → Color) (col : Color) : Nat :=
  ((List.finRange 54).map F).countP (fun c => c == col)

def countsOk (F : Fin 54 → Color) : Bool :=
  (List.finRange 6).all (fun col => colorCount F col == 9)

def centersOk (F : Fin 54 → Color) : Bool :=
  (List.finRange 6).all (fun face =>
    F ⟨face.val * 9 + 4, by have := face.isLt; omega⟩ == faceColors[face])

/-- Ordered facelet-to-cube validation mirroring `Cube::from_facelets`. -/
def fromFacelets (F : Fin 54 → Color) : Except CubeError Cube :=
  if !countsOk F then .error .MalformedFacelets
  else if !centersOk F then .error .InvalidCenter
  else
    match decodeCube F with
    | none => .error .InvalidPermutation
    | some c =>
      if (((List.finRange 8).map (fun i => (c.co i).val)).sum) % 3 != 0 then
        .error .Twist
      else if (((List.finRange 12).map (fun i => (c.eo i).val)).sum) % 2 != 0 then
        .error .Flip
      else if cpParity c.cp != epParity c.ep then
        .error .Parity
      else .ok c

end LdltColorCube
