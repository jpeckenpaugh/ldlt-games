import LdltCheckers.Rules

/-!
# Move-generation soundness and completeness for `ldlt-checkers`

This module proves exact membership characterizations for
`get_piece_jumps`, `get_piece_steps`, and `get_legal_moves`, including
mandatory capture and continuation-lock behavior, plus coordinate/geometry
facts about generated moves.
-/

namespace LdltCheckers

/-! ## Coordinate lemmas -/

theorem squareCoord_coordToIndex {row col : Nat}
    (hr : row < 8) (hc : col < 8) (hp : (row + col) % 2 = 1) :
    squareCoord ⟨row * 4 + col / 2, by omega⟩ = (row, col) := by
  unfold squareCoord
  have hdiv : (row * 4 + col / 2) / 4 = row := by omega
  have hmod : (row * 4 + col / 2) % 4 = col / 2 := by omega
  have hlt : col / 2 < 4 := by omega
  have hcol : (if row % 2 = 0 then col / 2 * 2 + 1 else col / 2 * 2) = col := by
    by_cases h0 : row % 2 = 0
    · have hcodd : col % 2 = 1 := by omega
      simp only [h0, ↓reduceIte]
      omega
    · have hrowodd : row % 2 = 1 := by omega
      have hceven : col % 2 = 0 := by omega
      simp only [h0, ↓reduceIte]
      omega
  show ((row * 4 + col / 2) / 4,
        if (row * 4 + col / 2) / 4 % 2 = 0 then
          ((row * 4 + col / 2) % 4) * 2 + 1
        else ((row * 4 + col / 2) % 4) * 2) = (row, col)
  rw [hdiv, hmod]
  exact Prod.ext rfl hcol

theorem squareCoord_of_coordToIndex {row col : Nat} {sq : Fin 32}
    (h : coordToIndex row col = some sq) :
    row < 8 ∧ col < 8 ∧ (row + col) % 2 = 1 ∧ squareCoord sq = (row, col) := by
  unfold coordToIndex at h
  split at h
  · rename_i hcond
    simp at h
    subst h
    exact ⟨hcond.1, hcond.2.1, hcond.2.2,
      squareCoord_coordToIndex hcond.1 hcond.2.1 hcond.2.2⟩
  · simp at h

theorem coordToIndex_squareCoord (sq : Fin 32) :
    coordToIndex (squareCoord sq).1 (squareCoord sq).2 = some sq := by
  have hall : (List.finRange 32).all
      (fun s => coordToIndex (squareCoord s).1 (squareCoord s).2 == some s) = true := by
    decide
  have hs := List.all_eq_true.mp hall sq (List.mem_finRange sq)
  simpa using hs

theorem squareCoord_rows (sq : Fin 32) : (squareCoord sq).1 < 8 :=
  (squareCoord_of_coordToIndex (coordToIndex_squareCoord sq)).1

theorem squareCoord_cols (sq : Fin 32) : (squareCoord sq).2 < 8 :=
  (squareCoord_of_coordToIndex (coordToIndex_squareCoord sq)).2.1

theorem squareCoord_dark (sq : Fin 32) :
    ((squareCoord sq).1 + (squareCoord sq).2) % 2 = 1 :=
  (squareCoord_of_coordToIndex (coordToIndex_squareCoord sq)).2.2.1

/-! ## Direction/step/jump geometry -/

theorem allFinRangeAll {f : Fin 32 → Bool}
    (h : (List.finRange 32).all f = true) : ∀ sq, f sq = true :=
  fun sq => List.all_eq_true.mp h sq (List.mem_finRange sq)

theorem allDirs_mem (d : Dir) : d ∈ allDirs := by
  cases d <;> simp [allDirs]

theorem stepCoord_row {sq to : Fin 32} {d : Dir}
    (h : stepCoord sq d = some to) :
    Int.ofNat (squareRow to) = Int.ofNat (squareRow sq) + d.rowDelta := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match stepCoord s dd with
      | none => true
      | some t => Int.ofNat (squareRow t) == Int.ofNat (squareRow s) + dd.rowDelta)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact beq_iff_eq.mp hd

theorem stepCoord_col {sq to : Fin 32} {d : Dir}
    (h : stepCoord sq d = some to) :
    Int.ofNat (squareCol to) = Int.ofNat (squareCol sq) + d.colDelta := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match stepCoord s dd with
      | none => true
      | some t => Int.ofNat (squareCol t) == Int.ofNat (squareCol s) + dd.colDelta)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact beq_iff_eq.mp hd

theorem stepCoord_ne {sq to : Fin 32} {d : Dir}
    (h : stepCoord sq d = some to) : to ≠ sq := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match stepCoord s dd with
      | none => true
      | some t => t != s)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact bne_iff_ne.mp hd

theorem jumpCoord_capRow {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) :
    Int.ofNat (squareRow cap) = Int.ofNat (squareRow sq) + d.rowDelta := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match jumpCoord s dd with
      | none => true
      | some (c, _) => Int.ofNat (squareRow c) == Int.ofNat (squareRow s) + dd.rowDelta)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact beq_iff_eq.mp hd

theorem jumpCoord_capCol {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) :
    Int.ofNat (squareCol cap) = Int.ofNat (squareCol sq) + d.colDelta := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match jumpCoord s dd with
      | none => true
      | some (c, _) => Int.ofNat (squareCol c) == Int.ofNat (squareCol s) + dd.colDelta)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact beq_iff_eq.mp hd

theorem jumpCoord_toRow {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) :
    Int.ofNat (squareRow to) = Int.ofNat (squareRow sq) + 2 * d.rowDelta := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match jumpCoord s dd with
      | none => true
      | some (_, t) => Int.ofNat (squareRow t) == Int.ofNat (squareRow s) + 2 * dd.rowDelta)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact beq_iff_eq.mp hd

theorem jumpCoord_toCol {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) :
    Int.ofNat (squareCol to) = Int.ofNat (squareCol sq) + 2 * d.colDelta := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match jumpCoord s dd with
      | none => true
      | some (_, t) => Int.ofNat (squareCol t) == Int.ofNat (squareCol s) + 2 * dd.colDelta)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact beq_iff_eq.mp hd

theorem jumpCoord_cap_ne {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) : cap ≠ sq := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match jumpCoord s dd with
      | none => true
      | some (c, _) => c != s)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact bne_iff_ne.mp hd

theorem jumpCoord_to_ne {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) : to ≠ sq := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match jumpCoord s dd with
      | none => true
      | some (_, t) => t != s)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact bne_iff_ne.mp hd

theorem jumpCoord_to_ne_cap {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) : to ≠ cap := by
  have hall : (List.finRange 32).all (fun s => allDirs.all (fun dd =>
      match jumpCoord s dd with
      | none => true
      | some (c, t) => t != c)) = true := by
    decide
  have hs := allFinRangeAll hall sq
  have hd := List.all_eq_true.mp hs d (allDirs_mem d)
  rw [h] at hd
  exact bne_iff_ne.mp hd

theorem stepCoord_spec {sq to : Fin 32} {d : Dir}
    (h : stepCoord sq d = some to) :
    Int.ofNat (squareRow to) = Int.ofNat (squareRow sq) + d.rowDelta ∧
    Int.ofNat (squareCol to) = Int.ofNat (squareCol sq) + d.colDelta ∧
    to ≠ sq :=
  ⟨stepCoord_row h, stepCoord_col h, stepCoord_ne h⟩

theorem jumpCoord_spec {sq cap to : Fin 32} {d : Dir}
    (h : jumpCoord sq d = some (cap, to)) :
    Int.ofNat (squareRow cap) = Int.ofNat (squareRow sq) + d.rowDelta ∧
    Int.ofNat (squareCol cap) = Int.ofNat (squareCol sq) + d.colDelta ∧
    Int.ofNat (squareRow to) = Int.ofNat (squareRow sq) + 2 * d.rowDelta ∧
    Int.ofNat (squareCol to) = Int.ofNat (squareCol sq) + 2 * d.colDelta ∧
    cap ≠ sq ∧ to ≠ sq ∧ to ≠ cap :=
  ⟨jumpCoord_capRow h, jumpCoord_capCol h, jumpCoord_toRow h, jumpCoord_toCol h,
   jumpCoord_cap_ne h, jumpCoord_to_ne h, jumpCoord_to_ne_cap h⟩

theorem redMan_step_row {sq to : Fin 32} {d : Dir}
    (ha : allowedDir .redMan d = true) (h : stepCoord sq d = some to) :
    squareRow sq = squareRow to + 1 := by
  have hs := stepCoord_spec h
  cases d <;> simp [allowedDir] at ha
  · simp [Dir.rowDelta] at hs; omega
  · simp [Dir.rowDelta] at hs; omega

theorem blackMan_step_row {sq to : Fin 32} {d : Dir}
    (ha : allowedDir .blackMan d = true) (h : stepCoord sq d = some to) :
    squareRow to = squareRow sq + 1 := by
  have hs := stepCoord_spec h
  cases d <;> simp [allowedDir] at ha
  · simp [Dir.rowDelta] at hs; omega
  · simp [Dir.rowDelta] at hs; omega

theorem redMan_jump_rows {sq cap to : Fin 32} {d : Dir}
    (ha : allowedDir .redMan d = true) (h : jumpCoord sq d = some (cap, to)) :
    squareRow sq = squareRow cap + 1 ∧ squareRow cap = squareRow to + 1 := by
  have hs := jumpCoord_spec h
  cases d <;> simp [allowedDir] at ha
  · simp [Dir.rowDelta] at hs; omega
  · simp [Dir.rowDelta] at hs; omega

theorem blackMan_jump_rows {sq cap to : Fin 32} {d : Dir}
    (ha : allowedDir .blackMan d = true) (h : jumpCoord sq d = some (cap, to)) :
    squareRow cap = squareRow sq + 1 ∧ squareRow to = squareRow cap + 1 := by
  have hs := jumpCoord_spec h
  cases d <;> simp [allowedDir] at ha
  · simp [Dir.rowDelta] at hs; omega
  · simp [Dir.rowDelta] at hs; omega

/-! ## Declarative move predicates -/

/-- Declarative legality of a non-capturing one-square move. -/
def IsStep (board : Board) (player : Player) (mv : Move) : Prop :=
  mv.isJump = false ∧
  mv.captured = none ∧
  isPlayerPiece (board mv.fromSq) player = true ∧
  board mv.toSq = .empty ∧
  ∃ d : Dir, allowedDir (board mv.fromSq) d = true ∧
    stepCoord mv.fromSq d = some mv.toSq

/-- Declarative legality of a capturing jump move. -/
def IsJump (board : Board) (player : Player) (mv : Move) : Prop :=
  mv.isJump = true ∧
  ∃ (cap : Fin 32) (d : Dir),
    mv.captured = some cap ∧
    isPlayerPiece (board mv.fromSq) player = true ∧
    allowedDir (board mv.fromSq) d = true ∧
    jumpCoord mv.fromSq d = some (cap, mv.toSq) ∧
    board mv.toSq = .empty ∧
    isOpponentPiece (board cap) player = true

/-- No jump exists anywhere for `player`. -/
def NoJumps (board : Board) (player : Player) : Prop :=
  ∀ sq : Fin 32, getPieceJumps board sq player = []

/-- Declarative legal-move predicate, parameterized by the continuation lock. -/
def IsLegalMove (board : Board) (player : Player) (requiredPiece : Option (Fin 32))
    (mv : Move) : Prop :=
  match requiredPiece with
  | some sq => IsJump board player mv ∧ mv.fromSq = sq
  | none => IsJump board player mv ∨ (IsStep board player mv ∧ NoJumps board player)

/-! ## Membership in piece move lists -/

theorem length_filterMap_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.filterMap_cons]
      split <;> simp <;> omega

theorem getPieceJumps_length_le (board : Board) (sq : Fin 32) (player : Player) :
    (getPieceJumps board sq player).length ≤ 4 := by
  unfold getPieceJumps
  split
  · simp
  · have hlen := length_filterMap_le
      (fun d => if allowedDir (board sq) d then
          match jumpCoord sq d with
          | some (cap, to) =>
              if board to == .empty && isOpponentPiece (board cap) player then
                (some ({ fromSq := sq, toSq := to, isJump := true, captured := some cap } : Move))
              else none
          | none => none
        else none) allDirs
    have hDirs : allDirs.length = 4 := rfl
    rw [hDirs] at hlen
    exact hlen

theorem getPieceSteps_length_le (board : Board) (sq : Fin 32) (player : Player) :
    (getPieceSteps board sq player).length ≤ 4 := by
  unfold getPieceSteps
  split
  · simp
  · have hlen := length_filterMap_le
      (fun d => if allowedDir (board sq) d then
          match stepCoord sq d with
          | some to =>
              if board to == .empty then
                (some ({ fromSq := sq, toSq := to, isJump := false, captured := none } : Move))
              else none
          | none => none
        else none) allDirs
    have hDirs : allDirs.length = 4 := rfl
    rw [hDirs] at hlen
    exact hlen

theorem mem_getPieceSteps_iff (board : Board) (sq : Fin 32) (player : Player)
    (mv : Move) :
    mv ∈ getPieceSteps board sq player ↔
      mv.fromSq = sq ∧ IsStep board player mv := by
  rcases mv with ⟨src, dst, jump, capOpt⟩
  unfold getPieceSteps IsStep
  by_cases hown : isPlayerPiece (board sq) player = true
  · simp only [hown, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_filterMap]
    constructor
    · rintro ⟨d, _, hfd⟩
      by_cases ha : allowedDir (board sq) d = true
      · simp only [ha, ite_true] at hfd
        cases hs : stepCoord sq d with
        | none => simp [hs] at hfd
        | some to =>
            simp only [hs] at hfd
            by_cases hempty : board to = .empty
            · simp [hempty, Option.some.injEq, Move.mk.injEq] at hfd
              rcases hfd with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, hown, hempty, d, ha, hs⟩
            · simp [hempty] at hfd
      · have hfa : allowedDir (board sq) d = false := by
          cases hb : allowedDir (board sq) d <;> simp_all
        simp [hfa] at hfd
    · rintro ⟨hfrom, hjump, hcap, hown', hempty, d, ha, hstep⟩
      subst hfrom
      subst hjump
      subst hcap
      refine ⟨d, allDirs_mem d, ?_⟩
      simp [ha, hstep, hempty]
  · have hown' : isPlayerPiece (board sq) player = false := by
      cases hb : isPlayerPiece (board sq) player <;> simp_all
    constructor
    · intro h
      unfold getPieceSteps at h
      simp [hown'] at h
    · rintro ⟨hfrom, _, _, hown2, _⟩
      rw [hfrom] at hown2
      simp [hown'] at hown2

theorem mem_getPieceJumps_iff (board : Board) (sq : Fin 32) (player : Player)
    (mv : Move) :
    mv ∈ getPieceJumps board sq player ↔
      mv.fromSq = sq ∧ IsJump board player mv := by
  rcases mv with ⟨src, dst, jump, capOpt⟩
  unfold getPieceJumps IsJump
  by_cases hown : isPlayerPiece (board sq) player = true
  · simp only [hown, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_filterMap]
    constructor
    · rintro ⟨d, _, hfd⟩
      by_cases ha : allowedDir (board sq) d = true
      · simp only [ha, ite_true] at hfd
        cases hj : jumpCoord sq d with
        | none => simp [hj] at hfd
        | some pair =>
            rcases pair with ⟨cap, to⟩
            simp only [hj] at hfd
            by_cases hcond : (board to = .empty ∧ isOpponentPiece (board cap) player = true)
            · simp [hcond, Option.some.injEq, Move.mk.injEq] at hfd
              rcases hfd with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨rfl, rfl, cap, d, rfl, hown, ha, hj, hcond.1, hcond.2⟩
            · simp [hcond] at hfd
      · have hfa : allowedDir (board sq) d = false := by
          cases hb : allowedDir (board sq) d <;> simp_all
        simp [hfa] at hfd
    · rintro ⟨hfrom, hjumpBool, cap, dir, hcap, hown', ha, hjcoord, hempty, hcapOpp⟩
      subst hfrom
      subst hjumpBool
      subst hcap
      refine ⟨dir, allDirs_mem dir, ?_⟩
      have hcond : (board dst = .empty ∧ isOpponentPiece (board cap) player = true) :=
        ⟨hempty, hcapOpp⟩
      simp [ha, hjcoord, hcond]
  · have hown' : isPlayerPiece (board sq) player = false := by
      cases hb : isPlayerPiece (board sq) player <;> simp_all
    constructor
    · intro h
      unfold getPieceJumps at h
      simp [hown'] at h
    · rintro ⟨hfrom, _, cap, dir, _, hown2, _⟩
      rw [hfrom] at hown2
      simp [hown'] at hown2

/-! ## No-jump equivalence -/

theorem list_exists_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) :
    ∃ x : α, x ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, by simp⟩

theorem noJumps_iff_noIsJump (board : Board) (player : Player) :
    NoJumps board player ↔ ¬ ∃ mv : Move, IsJump board player mv := by
  constructor
  · intro hn hj
    rcases hj with ⟨mv, hjump⟩
    have hmem : mv ∈ getPieceJumps board mv.fromSq player :=
      (mem_getPieceJumps_iff board mv.fromSq player mv).2 ⟨rfl, hjump⟩
    have hempty := hn mv.fromSq
    rw [hempty] at hmem
    exact List.not_mem_nil hmem
  · intro hn sq
    by_cases hnil : getPieceJumps board sq player = []
    · exact hnil
    · obtain ⟨mv, hmv⟩ := list_exists_of_ne_nil hnil
      exact absurd ⟨mv, ((mem_getPieceJumps_iff board sq player mv).1 hmv).2⟩ hn

/-! ## Legal move generation: soundness and completeness -/

theorem length_flatMap_le_four (l : List (Fin 32)) (f : Fin 32 → List Move)
    (hf : ∀ a, (f a).length ≤ 4) :
    (l.flatMap f).length ≤ 4 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hf a
      omega

theorem jumps_length_le_48 (board : Board) (player : Player)
    (hbound : Board.playerCount board player ≤ 12) :
    (((Board.ownSquares board player).flatMap
      (fun sq => getPieceJumps board sq player))).length ≤ 48 := by
  have h := length_flatMap_le_four (Board.ownSquares board player)
    (fun sq => getPieceJumps board sq player)
    (fun sq => getPieceJumps_length_le board sq player)
  have hplen : (Board.ownSquares board player).length = Board.playerCount board player :=
    Board.ownSquares_length board player
  omega

theorem steps_length_le_48 (board : Board) (player : Player)
    (hbound : Board.playerCount board player ≤ 12) :
    (((Board.ownSquares board player).flatMap
      (fun sq => getPieceSteps board sq player))).length ≤ 48 := by
  have h := length_flatMap_le_four (Board.ownSquares board player)
    (fun sq => getPieceSteps board sq player)
    (fun sq => getPieceSteps_length_le board sq player)
  have hplen : (Board.ownSquares board player).length = Board.playerCount board player :=
    Board.ownSquares_length board player
  omega

theorem mem_getLegalMoves_some_iff (board : Board) (player : Player)
    (sq : Fin 32) (mv : Move) :
    mv ∈ getLegalMoves board player (some sq) ↔
      IsJump board player mv ∧ mv.fromSq = sq := by
  unfold getLegalMoves
  rw [mem_getPieceJumps_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩

theorem mem_getLegalMoves_none_sound (board : Board) (player : Player)
    (mv : Move) (hmem : mv ∈ getLegalMoves board player none) :
    IsJump board player mv ∨ (IsStep board player mv ∧ NoJumps board player) := by
  unfold getLegalMoves at hmem
  simp only at hmem
  let pieces := Board.ownSquares board player
  let jumps := pieces.flatMap (fun sq => getPieceJumps board sq player)
  let steps := pieces.flatMap (fun sq => getPieceSteps board sq player)
  change mv ∈ (if !jumps.isEmpty then jumps.take 48 else steps.take 48) at hmem
  by_cases hj : jumps.isEmpty = true
  · have htake : mv ∈ steps.take 48 := by
      simpa [hj] using hmem
    have hraw : mv ∈ steps := List.mem_of_mem_take htake
    change mv ∈ pieces.flatMap (fun sq => getPieceSteps board sq player) at hraw
    rw [List.mem_flatMap] at hraw
    rcases hraw with ⟨sq, hsq, hmv⟩
    have hstep := ((mem_getPieceSteps_iff board sq player mv).1 hmv).2
    refine Or.inr ⟨hstep, ?_⟩
    intro s
    by_cases hnil : getPieceJumps board s player = []
    · exact hnil
    · obtain ⟨w, hw⟩ := list_exists_of_ne_nil hnil
      have hwij := (mem_getPieceJumps_iff board s player w).1 hw
      have hwown : isPlayerPiece (board s) player = true := by
        rcases hwij.2 with ⟨_, cap, d, _, hownW, _⟩
        rwa [hwij.1] at hownW
      have hs : s ∈ pieces :=
        List.mem_filter.mpr ⟨List.mem_finRange s, hwown⟩
      have hwj : w ∈ jumps := by
        change w ∈ (Board.ownSquares board player).flatMap
          (fun sq => getPieceJumps board sq player)
        exact List.mem_flatMap.mpr ⟨s, hs, hw⟩
      have hnilj : jumps = [] := List.isEmpty_iff.mp hj
      rw [hnilj] at hwj
      exact absurd hwj List.not_mem_nil
  · have hnonempty : jumps.isEmpty = false := by
      cases h : jumps.isEmpty
      · rfl
      · exact absurd h hj
    have htake : mv ∈ jumps.take 48 := by
      simpa [hnonempty] using hmem
    have hraw := List.mem_of_mem_take htake
    change mv ∈ pieces.flatMap (fun sq => getPieceJumps board sq player) at hraw
    rw [List.mem_flatMap] at hraw
    rcases hraw with ⟨sq, _, hmv⟩
    exact Or.inl ((mem_getPieceJumps_iff board sq player mv).1 hmv).2

theorem mem_getLegalMoves_none_complete (board : Board) (player : Player)
    (hbound : Board.playerCount board player ≤ 12) (mv : Move)
    (hmv : IsJump board player mv ∨ (IsStep board player mv ∧ NoJumps board player)) :
    mv ∈ getLegalMoves board player none := by
  unfold getLegalMoves
  simp only
  let pieces := Board.ownSquares board player
  let jumps := pieces.flatMap (fun sq => getPieceJumps board sq player)
  let steps := pieces.flatMap (fun sq => getPieceSteps board sq player)
  have hjlen : jumps.length ≤ 48 := jumps_length_le_48 board player hbound
  have hstlen : steps.length ≤ 48 := steps_length_le_48 board player hbound
  rcases hmv with hjump | ⟨hstep, hnoj⟩
  · have hfromOwn : isPlayerPiece (board mv.fromSq) player = true := by
      rcases hjump with ⟨_, cap, d, _, hown, _⟩; exact hown
    have hsqmem : mv.fromSq ∈ pieces :=
      List.mem_filter.mpr ⟨List.mem_finRange _, hfromOwn⟩
    have hmemsq : mv ∈ getPieceJumps board mv.fromSq player :=
      (mem_getPieceJumps_iff board mv.fromSq player mv).2 ⟨rfl, hjump⟩
    have hmj : mv ∈ jumps := by
      change mv ∈ (Board.ownSquares board player).flatMap
        (fun sq => getPieceJumps board sq player)
      exact List.mem_flatMap.mpr ⟨mv.fromSq, hsqmem, hmemsq⟩
    have hnonempty : jumps.isEmpty = false := by
      cases h : jumps.isEmpty
      · rfl
      · have hnil : jumps = [] := List.isEmpty_iff.mp h
        rw [hnil] at hmj
        exact absurd hmj List.not_mem_nil
    change mv ∈ (if !jumps.isEmpty then jumps.take 48 else steps.take 48)
    simp only [hnonempty, Bool.not_false, ↓reduceIte]
    rw [List.take_of_length_le hjlen]
    exact hmj
  · have hfromOwn : isPlayerPiece (board mv.fromSq) player = true := by
      rcases hstep with ⟨_, _, hown, _⟩; exact hown
    have hsqmem : mv.fromSq ∈ pieces :=
      List.mem_filter.mpr ⟨List.mem_finRange _, hfromOwn⟩
    have hmemsq : mv ∈ getPieceSteps board mv.fromSq player :=
      (mem_getPieceSteps_iff board mv.fromSq player mv).2 ⟨rfl, hstep⟩
    have hmstep : mv ∈ steps := by
      change mv ∈ (Board.ownSquares board player).flatMap
        (fun sq => getPieceSteps board sq player)
      exact List.mem_flatMap.mpr ⟨mv.fromSq, hsqmem, hmemsq⟩
    have hjempty : jumps.isEmpty = true := by
      cases h : jumps.isEmpty
      · exfalso
        have hnonraw : jumps ≠ [] := by
          intro hnil
          have hbeq : jumps.isEmpty = true := by rw [hnil]; rfl
          rw [h] at hbeq
          exact Bool.noConfusion hbeq
        obtain ⟨w, hw⟩ := list_exists_of_ne_nil hnonraw
        change w ∈ (Board.ownSquares board player).flatMap
          (fun sq => getPieceJumps board sq player) at hw
        rw [List.mem_flatMap] at hw
        rcases hw with ⟨sq, _, hmw⟩
        have hwij := ((mem_getPieceJumps_iff board sq player w).1 hmw).2
        exact (noJumps_iff_noIsJump board player).1 hnoj ⟨w, hwij⟩
      · rfl
    change mv ∈ (if !jumps.isEmpty then jumps.take 48 else steps.take 48)
    simp only [hjempty, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [List.take_of_length_le hstlen]
    exact hmstep

theorem mem_getLegalMoves_none_iff (board : Board) (player : Player)
    (hbound : Board.playerCount board player ≤ 12) (mv : Move) :
    mv ∈ getLegalMoves board player none ↔
      IsJump board player mv ∨ (IsStep board player mv ∧ NoJumps board player) :=
  ⟨mem_getLegalMoves_none_sound board player mv,
   mem_getLegalMoves_none_complete board player hbound mv⟩

end LdltCheckers
