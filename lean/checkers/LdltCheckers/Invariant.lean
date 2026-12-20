import LdltCheckers.MoveProofs

/-!
# Invariants and transition proofs for `ldlt-checkers`

This module proves soundness/completeness of legal move membership, exact
rejection behavior, crowning/multi-jump/turn/draw transitions, status
consistency, and preservation of the reachability invariant by every hop.
-/

namespace LdltCheckers

/-! ## General board-count facts -/

def boardCount (b : Board) (p : Piece → Bool) : Nat :=
  (List.finRange 32).countP (fun sq => p (b sq))

theorem boardCount_red (b : Board) : boardCount b Piece.isRed = b.redCount := rfl
theorem boardCount_black (b : Board) : boardCount b Piece.isBlack = b.blackCount := rfl
theorem boardCount_player (b : Board) (player : Player) :
    boardCount b (fun piece => isPlayerPiece piece player) = Board.playerCount b player := rfl

theorem finRange_nodup : (List.finRange 32).Nodup := by decide

theorem List.countP_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, x ∈ l → p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.countP_cons]
      rw [ih (fun x hx => h x (by simp [hx]))]
      rw [h a (by simp)]

theorem countP_pos_of_mem {α : Type} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hp : p a = true) : 0 < l.countP p := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
      simp only [List.countP_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · simp [hp]
      · have := ih hmem
        omega

theorem countP_update_list {α β : Type} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (sq : α) (hsq : sq ∈ l)
    (b : α → β) (x : β) (p : β → Bool) :
    l.countP (fun s => p (if s = sq then x else b s)) =
      l.countP (fun s => p (b s)) - (if p (b sq) = true then 1 else 0) +
        (if p x = true then 1 else 0) := by
  induction l with
  | nil => exact absurd hsq List.not_mem_nil
  | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨haNot, htNodup⟩
      by_cases ha : a = sq
      · subst a
        have hcongr : t.countP (fun s => p (if s = sq then x else b s)) =
            t.countP (fun s => p (b s)) := by
          apply List.countP_congr
          intro y hy
          have hyne : y ≠ sq := fun h => haNot (h ▸ hy)
          simp [hyne]
        simp only [List.countP_cons, ite_true]
        rw [hcongr]
        by_cases hp0 : p (b sq) = true <;> by_cases hp1 : p x = true
        · simp [hp0, hp1]
        · simp [hp0, hp1]
        · simp [hp0, hp1]
        · simp [hp0, hp1]
      · have hsq' : sq ∈ t := by
          rcases List.mem_cons.mp hsq with h | h
          · exact absurd h.symm ha
          · exact h
        have hih := ih htNodup hsq'
        have hane : a ≠ sq := ha
        have hleft : (if a = sq then x else b a) = b a := by simp [hane]
        simp only [List.countP_cons, hleft]
        rw [hih]
        by_cases hp0 : p (b sq) = true
        · have hpos : 0 < t.countP (fun s => p (b s)) := countP_pos_of_mem hsq' hp0
          cases hpa : p (b a) <;> cases hp1 : p x <;>
            simp_all <;> omega
        · have hp0f : p (b sq) = false := by
            cases hb : p (b sq) <;> simp_all
          cases hpa : p (b a) <;> cases hp1 : p x <;>
            simp_all <;> omega

theorem boardCount_set (b : Board) (sq : Fin 32) (x : Piece) (p : Piece → Bool) :
    boardCount (Board.set b sq x) p =
      boardCount b p - (if p (b sq) = true then 1 else 0) +
        (if p x = true then 1 else 0) := by
  unfold boardCount Board.set
  simpa using countP_update_list (List.finRange 32) finRange_nodup sq
    (List.mem_finRange sq) b x p

theorem boardCount_pos_of_piece {b : Board} {p : Piece → Bool} {sq : Fin 32}
    (hp : p (b sq) = true) : 0 < boardCount b p :=
  countP_pos_of_mem (List.mem_finRange sq) hp

theorem boardCount_nonneg (b : Board) (p : Piece → Bool) : 0 ≤ boardCount b p :=
  Nat.zero_le _

@[simp] theorem piece_isRed_empty : Piece.isRed .empty = false := rfl
@[simp] theorem piece_isBlack_empty : Piece.isBlack .empty = false := rfl

theorem isRed_false_of_isBlack {piece : Piece} (h : piece.isBlack = true) :
    piece.isRed = false := by
  cases piece <;> simp [Piece.isRed, Piece.isBlack] at h ⊢

theorem isBlack_false_of_isRed {piece : Piece} (h : piece.isRed = true) :
    piece.isBlack = false := by
  cases piece <;> simp [Piece.isRed, Piece.isBlack] at h ⊢

theorem isRed_of_own_red {piece : Piece} (h : isPlayerPiece piece .red = true) :
    piece.isRed = true := by
  simpa [isPlayerPiece] using h

theorem isBlack_of_own_black {piece : Piece} (h : isPlayerPiece piece .black = true) :
    piece.isBlack = true := by
  simpa [isPlayerPiece] using h

theorem isBlack_of_opponent_red {piece : Piece}
    (h : isOpponentPiece piece .red = true) : piece.isBlack = true := by
  simpa [isOpponentPiece, isPlayerPiece, Player.opponent] using h

theorem isRed_of_opponent_black {piece : Piece}
    (h : isOpponentPiece piece .black = true) : piece.isRed = true := by
  simpa [isOpponentPiece, isPlayerPiece, Player.opponent] using h

/-! ## Promotion and move-board shape -/

theorem finalPiece_crowned_iff (prev : Piece) (to : Fin 32) :
    (finalPiece prev to).2 = true ↔
      (prev = .redMan ∧ to.val ≤ 3) ∨ (prev = .blackMan ∧ to.val ≥ 28) := by
  cases prev <;> (unfold finalPiece; by_cases h1 : to.val ≤ 3 <;> by_cases h2 : to.val ≥ 28 <;>
    simp [h1, h2] <;> omega)

theorem finalPiece_red_of_red {prev : Piece} {to : Fin 32}
    (h : prev.isRed = true) : (finalPiece prev to).1.isRed = true := by
  cases prev <;> simp [Piece.isRed] at h
  · unfold finalPiece; by_cases h1 : to.val ≤ 3 <;> simp [h1, Piece.isRed]
  · unfold finalPiece; simp [Piece.isRed]

theorem finalPiece_black_of_black {prev : Piece} {to : Fin 32}
    (h : prev.isBlack = true) : (finalPiece prev to).1.isBlack = true := by
  cases prev <;> simp [Piece.isBlack] at h
  · unfold finalPiece; by_cases h2 : to.val ≥ 28 <;> simp [h2, Piece.isBlack]
  · unfold finalPiece; simp [Piece.isBlack]

theorem finalPiece_not_red_of_black {prev : Piece} {to : Fin 32}
    (h : prev.isBlack = true) : (finalPiece prev to).1.isRed = false := by
  cases prev <;> simp [Piece.isBlack] at h
  · unfold finalPiece; by_cases h2 : to.val ≥ 28 <;> simp [h2, Piece.isRed]
  · unfold finalPiece; simp [Piece.isRed]

theorem finalPiece_not_black_of_red {prev : Piece} {to : Fin 32}
    (h : prev.isRed = true) : (finalPiece prev to).1.isBlack = false := by
  cases prev <;> simp [Piece.isRed] at h
  · unfold finalPiece; by_cases h1 : to.val ≤ 3 <;> simp [h1, Piece.isBlack]
  · unfold finalPiece; simp [Piece.isBlack]

theorem finalPiece_redMan_low (to : Fin 32) (h : to.val ≤ 3) :
    finalPiece .redMan to = (.redKing, true) := by
  unfold finalPiece; simp [h]

theorem finalPiece_blackMan_high (to : Fin 32) (h : to.val ≥ 28) :
    finalPiece .blackMan to = (.blackKing, true) := by
  unfold finalPiece; simp [h]

theorem IsStep.own {b p mv} (h : IsStep b p mv) :
    isPlayerPiece (b mv.fromSq) p = true := h.2.2.1

theorem IsStep.empty {b p mv} (h : IsStep b p mv) :
    b mv.toSq = .empty := h.2.2.2.1

theorem IsStep.to_ne_from {b p mv} (h : IsStep b p mv) : mv.toSq ≠ mv.fromSq := by
  rcases h with ⟨_, _, _, _, d, _, hs⟩
  exact stepCoord_ne hs

theorem IsJump.own {b p mv} (h : IsJump b p mv) :
    isPlayerPiece (b mv.fromSq) p = true := by
  rcases h with ⟨_, cap, d, _, hown, _⟩; exact hown

theorem IsJump.captured_some {b p mv} (h : IsJump b p mv) :
    ∃ cap : Fin 32, mv.captured = some cap := by
  rcases h with ⟨_, cap, _, hcap, _⟩; exact ⟨cap, hcap⟩

theorem IsJump.exists_cap {b p mv} (h : IsJump b p mv) :
    ∃ (cap : Fin 32) (d : Dir),
      mv.captured = some cap ∧
      isPlayerPiece (b mv.fromSq) p = true ∧
      allowedDir (b mv.fromSq) d = true ∧
      jumpCoord mv.fromSq d = some (cap, mv.toSq) ∧
      b mv.toSq = .empty ∧
      isOpponentPiece (b cap) p = true := h.2

theorem IsJump.shape {b p mv} (h : IsJump b p mv) :
    ∃ (cap : Fin 32), mv.captured = some cap ∧
      mv.toSq ≠ mv.fromSq ∧ cap ≠ mv.fromSq ∧ mv.toSq ≠ cap ∧
      b mv.toSq = .empty ∧ isOpponentPiece (b cap) p = true := by
  rcases h.exists_cap with ⟨cap, d, hcap, hown, ha, hj, hempty, hcapOpp⟩
  have hspec := jumpCoord_spec hj
  exact ⟨cap, hcap, hspec.2.2.2.2.2.1, hspec.2.2.2.2.1,
    hspec.2.2.2.2.2.2, hempty, hcapOpp⟩

theorem applyMoveInPlace_step_board {b p mv} (h : IsStep b p mv) :
    (applyMoveInPlace b mv).1 =
      Board.set (Board.set b mv.fromSq .empty) mv.toSq
        (finalPiece (b mv.fromSq) mv.toSq).1 := by
  rcases h with ⟨hjump, hcap, hown, hempty, rest⟩
  unfold applyMoveInPlace
  simp only [hjump, Bool.false_eq_true, ite_false, hcap]

theorem applyMoveInPlace_jump_board {b p mv} {cap : Fin 32} (h : IsJump b p mv)
    (hcapEq : mv.captured = some cap) :
    (applyMoveInPlace b mv).1 =
      Board.set (Board.set (Board.set b mv.fromSq .empty) cap .empty) mv.toSq
        (finalPiece (b mv.fromSq) mv.toSq).1 := by
  rcases h with ⟨hjump, rest⟩
  unfold applyMoveInPlace
  simp only [hjump, hcapEq, ite_true]

theorem applyMoveInPlace_jump_board' {b p mv} (h : IsJump b p mv) :
    ∃ cap : Fin 32, (applyMoveInPlace b mv).1 =
      Board.set (Board.set (Board.set b mv.fromSq .empty) cap .empty) mv.toSq
        (finalPiece (b mv.fromSq) mv.toSq).1 := by
  rcases h.captured_some with ⟨cap, hcap⟩
  exact ⟨cap, applyMoveInPlace_jump_board h hcap⟩

theorem applyMoveInPlace_step_crowned {b p mv} (_h : IsStep b p mv) :
    (applyMoveInPlace b mv).2.crowned = true ↔
      ((b mv.fromSq = .redMan ∧ mv.toSq.val ≤ 3) ∨
       (b mv.fromSq = .blackMan ∧ mv.toSq.val ≥ 28)) := by
  unfold applyMoveInPlace
  exact finalPiece_crowned_iff (b mv.fromSq) mv.toSq

theorem applyMoveInPlace_jump_crowned {b p mv} (_h : IsJump b p mv) :
    (applyMoveInPlace b mv).2.crowned = true ↔
      ((b mv.fromSq = .redMan ∧ mv.toSq.val ≤ 3) ∨
       (b mv.fromSq = .blackMan ∧ mv.toSq.val ≥ 28)) := by
  unfold applyMoveInPlace
  exact finalPiece_crowned_iff (b mv.fromSq) mv.toSq


/-! ## Board-count effects of a move -/

theorem boardCount_step_formula {b : Board} {player : Player} {mv : Move}
    (h : IsStep b player mv) (pred : Piece → Bool) :
    boardCount (applyMoveInPlace b mv).1 pred =
      boardCount b pred
        - (if pred (b mv.fromSq) = true then 1 else 0)
        + (if pred .empty = true then 1 else 0)
        - (if pred (b mv.toSq) = true then 1 else 0)
        + (if pred (finalPiece (b mv.fromSq) mv.toSq).1 = true then 1 else 0) := by
  rw [applyMoveInPlace_step_board h]
  have hto : mv.toSq ≠ mv.fromSq := h.to_ne_from
  rw [boardCount_set, boardCount_set]
  have hval : Board.set b mv.fromSq .empty mv.toSq = b mv.toSq :=
    Board.set_of_ne b mv.fromSq mv.toSq .empty hto
  rw [hval]

theorem boardCount_jump_formula {b : Board} {player : Player} {mv : Move} {cap : Fin 32}
    (h : IsJump b player mv) (hcapEq : mv.captured = some cap) (pred : Piece → Bool) :
    boardCount (applyMoveInPlace b mv).1 pred =
      boardCount b pred
        - (if pred (b mv.fromSq) = true then 1 else 0)
        + (if pred .empty = true then 1 else 0)
        - (if pred (b cap) = true then 1 else 0)
        + (if pred .empty = true then 1 else 0)
        - (if pred (b mv.toSq) = true then 1 else 0)
        + (if pred (finalPiece (b mv.fromSq) mv.toSq).1 = true then 1 else 0) := by
  rw [applyMoveInPlace_jump_board h hcapEq]
  rcases h.shape with ⟨c, hcEq, htoFrom, hcapFrom, htoCap, hempty, hcapOpp⟩
  -- use the witness cap from hcapEq (same as captured)
  have hcapEq' : c = cap := by
    have h1 : some c = some cap := hcEq.symm.trans hcapEq
    exact Option.some.inj h1
  subst c
  rw [boardCount_set, boardCount_set, boardCount_set]
  have h1 : Board.set b mv.fromSq .empty cap = b cap :=
    Board.set_of_ne b mv.fromSq cap .empty hcapFrom
  have h2a : Board.set (Board.set b mv.fromSq .empty) cap .empty mv.toSq =
      Board.set b mv.fromSq .empty mv.toSq :=
    Board.set_of_ne (Board.set b mv.fromSq .empty) cap mv.toSq .empty htoCap
  have h2b : Board.set b mv.fromSq .empty mv.toSq = b mv.toSq :=
    Board.set_of_ne b mv.fromSq mv.toSq .empty htoFrom
  rw [h1, h2a, h2b]

theorem boardCount_red_step {b : Board} {player : Player} {mv : Move}
    (h : IsStep b player mv) :
    boardCount (applyMoveInPlace b mv).1 Piece.isRed = boardCount b Piece.isRed := by
  rw [boardCount_step_formula h Piece.isRed]
  rcases player with _ | _
  · have hown : (b mv.fromSq).isRed = true := isRed_of_own_red h.own
    have hto : (b mv.toSq).isRed = false := by simp [h.empty, Piece.isRed]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isRed = true :=
      finalPiece_red_of_red hown
    have hpos : 0 < boardCount b Piece.isRed := boardCount_pos_of_piece hown
    simp [hown, hto, hfin]
    omega
  · have hown : (b mv.fromSq).isBlack = true := isBlack_of_own_black h.own
    have hownR : (b mv.fromSq).isRed = false := isRed_false_of_isBlack hown
    have hto : (b mv.toSq).isRed = false := by simp [h.empty, Piece.isRed]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isRed = false := by
      apply isRed_false_of_isBlack
      exact finalPiece_black_of_black hown
    simp [hownR, hto, hfin]

theorem boardCount_black_step {b : Board} {player : Player} {mv : Move}
    (h : IsStep b player mv) :
    boardCount (applyMoveInPlace b mv).1 Piece.isBlack = boardCount b Piece.isBlack := by
  rw [boardCount_step_formula h Piece.isBlack]
  rcases player with _ | _
  · have hown : (b mv.fromSq).isRed = true := isRed_of_own_red h.own
    have hownB : (b mv.fromSq).isBlack = false := isBlack_false_of_isRed hown
    have hto : (b mv.toSq).isBlack = false := by simp [h.empty, Piece.isBlack]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isBlack = false :=
      finalPiece_not_black_of_red hown
    simp [hownB, hto, hfin]
  · have hown : (b mv.fromSq).isBlack = true := isBlack_of_own_black h.own
    have hto : (b mv.toSq).isBlack = false := by simp [h.empty, Piece.isBlack]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isBlack = true :=
      finalPiece_black_of_black hown
    have hpos : 0 < boardCount b Piece.isBlack := boardCount_pos_of_piece hown
    simp [hown, hto, hfin]
    omega

theorem redCount_step {b : Board} {player : Player} {mv : Move}
    (h : IsStep b player mv) :
    (applyMoveInPlace b mv).1.redCount = b.redCount :=
  boardCount_red_step h

theorem blackCount_step {b : Board} {player : Player} {mv : Move}
    (h : IsStep b player mv) :
    (applyMoveInPlace b mv).1.blackCount = b.blackCount :=
  boardCount_black_step h

theorem boardCount_red_jump {b : Board} {player : Player} {mv : Move}
    (h : IsJump b player mv) :
    boardCount (applyMoveInPlace b mv).1 Piece.isRed =
      if player = .black then boardCount b Piece.isRed - 1
      else boardCount b Piece.isRed := by
  rcases h.captured_some with ⟨cap, hcapEq⟩
  rw [boardCount_jump_formula h hcapEq Piece.isRed]
  rcases h.shape with ⟨cap', hcEq, htoFrom, hcapFrom, htoCap, hempty, hcapOpp⟩
  have hcapEq' : cap' = cap :=
    Option.some.inj (hcEq.symm.trans hcapEq)
  subst cap'
  rcases player with _ | _
  · have hown : (b mv.fromSq).isRed = true := isRed_of_own_red h.own
    have hcapB : (b cap).isBlack = true := isBlack_of_opponent_red hcapOpp
    have hcapR : (b cap).isRed = false := isRed_false_of_isBlack hcapB
    have hto : (b mv.toSq).isRed = false := by simp [hempty, Piece.isRed]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isRed = true :=
      finalPiece_red_of_red hown
    have hpos : 0 < boardCount b Piece.isRed := boardCount_pos_of_piece hown
    simp [hown, hcapR, hto, hfin]
    omega
  · have hown : (b mv.fromSq).isBlack = true := isBlack_of_own_black h.own
    have hfromR : (b mv.fromSq).isRed = false := isRed_false_of_isBlack hown
    have hcapR : (b cap).isRed = true := isRed_of_opponent_black hcapOpp
    have hto : (b mv.toSq).isRed = false := by simp [hempty, Piece.isRed]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isRed = false := by
      apply isRed_false_of_isBlack
      exact finalPiece_black_of_black hown
    simp [hfromR, hcapR, hto, hfin]

theorem boardCount_black_jump {b : Board} {player : Player} {mv : Move}
    (h : IsJump b player mv) :
    boardCount (applyMoveInPlace b mv).1 Piece.isBlack =
      if player = .red then boardCount b Piece.isBlack - 1
      else boardCount b Piece.isBlack := by
  rcases h.captured_some with ⟨cap, hcapEq⟩
  rw [boardCount_jump_formula h hcapEq Piece.isBlack]
  rcases h.shape with ⟨cap', hcEq, htoFrom, hcapFrom, htoCap, hempty, hcapOpp⟩
  have hcapEq' : cap' = cap :=
    Option.some.inj (hcEq.symm.trans hcapEq)
  subst cap'
  rcases player with _ | _
  · have hown : (b mv.fromSq).isRed = true := isRed_of_own_red h.own
    have hfromB : (b mv.fromSq).isBlack = false := isBlack_false_of_isRed hown
    have hcapB : (b cap).isBlack = true := isBlack_of_opponent_red hcapOpp
    have hto : (b mv.toSq).isBlack = false := by simp [hempty, Piece.isBlack]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isBlack = false :=
      finalPiece_not_black_of_red hown
    simp [hfromB, hcapB, hto, hfin]
  · have hown : (b mv.fromSq).isBlack = true := isBlack_of_own_black h.own
    have hcapR : (b cap).isRed = true := isRed_of_opponent_black hcapOpp
    have hcapB : (b cap).isBlack = false := isBlack_false_of_isRed hcapR
    have hto : (b mv.toSq).isBlack = false := by simp [hempty, Piece.isBlack]
    have hfin : (finalPiece (b mv.fromSq) mv.toSq).1.isBlack = true :=
      finalPiece_black_of_black hown
    have hpos : 0 < boardCount b Piece.isBlack := boardCount_pos_of_piece hown
    simp [hown, hcapB, hto, hfin]
    omega

theorem redCount_jump {b : Board} {player : Player} {mv : Move}
    (h : IsJump b player mv) :
    (applyMoveInPlace b mv).1.redCount =
      if player = .black then b.redCount - 1 else b.redCount := by
  have h' := boardCount_red_jump h
  change boardCount (applyMoveInPlace b mv).1 Piece.isRed =
    if player = .black then boardCount b Piece.isRed - 1 else boardCount b Piece.isRed at h'
  exact h'

theorem blackCount_jump {b : Board} {player : Player} {mv : Move}
    (h : IsJump b player mv) :
    (applyMoveInPlace b mv).1.blackCount =
      if player = .red then b.blackCount - 1 else b.blackCount := by
  have h' := boardCount_black_jump h
  change boardCount (applyMoveInPlace b mv).1 Piece.isBlack =
    if player = .red then boardCount b Piece.isBlack - 1 else boardCount b Piece.isBlack at h'
  exact h'

theorem IsLegalMove.jump_or_step {b p req mv} (h : IsLegalMove b p req mv) :
    IsJump b p mv ∨ IsStep b p mv := by
  unfold IsLegalMove at h
  cases req with
  | some sq => exact Or.inl h.1
  | none =>
      rcases h with hj | hs
      · exact Or.inl hj
      · exact Or.inr hs.1

theorem IsLegalMove.own {b p req mv} (h : IsLegalMove b p req mv) :
    isPlayerPiece (b mv.fromSq) p = true := by
  rcases h.jump_or_step with hj | hs
  · exact hj.own
  · exact hs.own

theorem IsLegalMove.from_lt_32 {b p req mv} (_h : IsLegalMove b p req mv) :
    mv.fromSq.val < 32 := mv.fromSq.isLt



/-! ## Terminal-status characterization -/

theorem checkGameOver_draw_iff (b : Board) (p : Player) (h : Nat) :
    checkGameOver b p h = .draw ↔ h ≥ DRAW_RULE_HALF_MOVES := by
  unfold checkGameOver
  by_cases hh : h ≥ DRAW_RULE_HALF_MOVES
  · simp [hh]
  · by_cases hred : b.redCount = 0
    · simp [hh, hred]
    · by_cases hblk : b.blackCount = 0
      · simp [hh, hred, hblk]
      · by_cases hleg : getLegalMoves b p none = []
        · by_cases hp : p = .red
          · subst p
            simp [hh, hred, hblk, hleg]
          · have hpb : p = .black := by cases p <;> simp_all
            subst p
            simp [hh, hred, hblk, hleg]
        · simp [hh, hred, hblk, hleg]

theorem checkGameOver_ongoing_iff (b : Board) (p : Player) (h : Nat) :
    checkGameOver b p h = .ongoing ↔
      ¬ h ≥ DRAW_RULE_HALF_MOVES ∧ b.redCount ≠ 0 ∧ b.blackCount ≠ 0 ∧
        (getLegalMoves b p none).isEmpty = false := by
  unfold checkGameOver
  by_cases hh : h ≥ DRAW_RULE_HALF_MOVES
  · simp [hh]
  · by_cases hred : b.redCount = 0
    · simp [hh, hred]
    · by_cases hblk : b.blackCount = 0
      · simp [hh, hred, hblk]
      · by_cases hleg : getLegalMoves b p none = []
        · by_cases hp : p = .red
          · subst p
            simp [hh, hred, hblk, hleg]
          · have hpb : p = .black := by cases p <;> simp_all
            subst p
            simp [hh, hred, hblk, hleg]
        · simp [hh, hred, hblk, hleg]

theorem checkGameOver_ongoing_half_lt {b : Board} {p : Player} {h : Nat}
    (hg : checkGameOver b p h = .ongoing) : h < DRAW_RULE_HALF_MOVES := by
  have := (checkGameOver_ongoing_iff b p h).1 hg
  omega

theorem checkGameOver_ongoing_red_pos {b : Board} {p : Player} {h : Nat}
    (hg : checkGameOver b p h = .ongoing) : 0 < b.redCount := by
  have := (checkGameOver_ongoing_iff b p h).1 hg
  omega

theorem checkGameOver_ongoing_black_pos {b : Board} {p : Player} {h : Nat}
    (hg : checkGameOver b p h = .ongoing) : 0 < b.blackCount := by
  have := (checkGameOver_ongoing_iff b p h).1 hg
  omega

theorem checkGameOver_ongoing_legal_nonempty {b : Board} {p : Player} {h : Nat}
    (hg : checkGameOver b p h = .ongoing) :
    (getLegalMoves b p none).isEmpty = false :=
  (checkGameOver_ongoing_iff b p h).1 hg |>.2.2.2

theorem checkGameOver_eq_ongoing_of_conditions {b : Board} {p : Player} {h : Nat}
    (hh : h < DRAW_RULE_HALF_MOVES) (hred : b.redCount ≠ 0)
    (hblk : b.blackCount ≠ 0) (hleg : (getLegalMoves b p none).isEmpty = false) :
    checkGameOver b p h = .ongoing :=
  (checkGameOver_ongoing_iff b p h).2 ⟨by omega, hred, hblk, hleg⟩

theorem checkGameOver_eq_draw_of_half {b : Board} {p : Player} {h : Nat}
    (hh : h ≥ DRAW_RULE_HALF_MOVES) : checkGameOver b p h = .draw :=
  (checkGameOver_draw_iff b p h).2 hh

theorem checkGameOver_eq_blackWins_of_red_zero {b : Board} {p : Player} {h : Nat}
    (hh : h < DRAW_RULE_HALF_MOVES) (hred : b.redCount = 0) :
    checkGameOver b p h = .blackWins := by
  unfold checkGameOver
  simp [show ¬ h ≥ DRAW_RULE_HALF_MOVES by omega, hred]

theorem checkGameOver_eq_redWins_of_black_zero {b : Board} {p : Player} {h : Nat}
    (hh : h < DRAW_RULE_HALF_MOVES) (hred : b.redCount ≠ 0) (hblk : b.blackCount = 0) :
    checkGameOver b p h = .redWins := by
  unfold checkGameOver
  simp [show ¬ h ≥ DRAW_RULE_HALF_MOVES by omega, hred, hblk]

theorem checkGameOver_eq_blackWins_of_stuck_red {b : Board} {h : Nat}
    (hh : h < DRAW_RULE_HALF_MOVES) (hred : b.redCount ≠ 0) (hblk : b.blackCount ≠ 0)
    (hleg : (getLegalMoves b .red none).isEmpty = true) :
    checkGameOver b .red h = .blackWins := by
  unfold checkGameOver
  simp [show ¬ h ≥ DRAW_RULE_HALF_MOVES by omega, hred, hblk, hleg]

theorem checkGameOver_eq_blackWins_of_stuck_initial {b : Board} {h : Nat}
    (hh : h < DRAW_RULE_HALF_MOVES) (hred : b.redCount ≠ 0) (hblk : b.blackCount ≠ 0)
    (hleg : (getLegalMoves b .red none).isEmpty = true) :
    checkGameOver b .red h = .blackWins :=
  checkGameOver_eq_blackWins_of_stuck_red hh hred hblk hleg

/-! ## Move-application shape -/

theorem applyChosen_eq (s : State) (mv : Move) :
    applyChosen s mv =
      if canContinue s mv then (contState s mv, contResult s mv)
      else (completeState s mv, completeResult s mv) := rfl

theorem applyChosen_eq_cont {s : State} {mv : Move} (h : canContinue s mv = true) :
    applyChosen s mv = (contState s mv, contResult s mv) := by
  rw [applyChosen_eq]
  simp [h]

theorem applyChosen_eq_complete {s : State} {mv : Move} (h : canContinue s mv = false) :
    applyChosen s mv = (completeState s mv, completeResult s mv) := by
  rw [applyChosen_eq]
  simp [h]

theorem applyChosen_canContinue (s : State) (mv : Move) :
    (applyChosen s mv).2.canContinueJump = canContinue s mv := by
  rw [applyChosen_eq]
  cases canContinue s mv <;> rfl

theorem applyChosen_board (s : State) (mv : Move) :
    (applyChosen s mv).1.board = moveBoard s mv := by
  rw [applyChosen_eq]
  cases canContinue s mv <;> rfl

theorem applyChosen_valid (s : State) (mv : Move) :
    (applyChosen s mv).2.valid = true := by
  rw [applyChosen_eq]
  cases canContinue s mv <;> rfl

theorem applyChosen_isJump (s : State) (mv : Move) :
    (applyChosen s mv).2.isJump = mv.isJump := by
  rw [applyChosen_eq]
  cases canContinue s mv <;> rfl

theorem applyChosen_crowned (s : State) (mv : Move) :
    (applyChosen s mv).2.crowned = (moveUndo s mv).crowned := by
  rw [applyChosen_eq]
  cases canContinue s mv <;> rfl

theorem applyChosen_turnComplete (s : State) (mv : Move) :
    (applyChosen s mv).2.turnComplete = !(applyChosen s mv).2.canContinueJump := by
  rw [applyChosen_eq]
  cases canContinue s mv <;> rfl

theorem applyChosen_cont_state {s : State} {mv : Move} (h : canContinue s mv = true) :
    (applyChosen s mv).1 = contState s mv := by
  rw [applyChosen_eq_cont h]

theorem applyChosen_complete_state {s : State} {mv : Move} (h : canContinue s mv = false) :
    (applyChosen s mv).1 = completeState s mv := by
  rw [applyChosen_eq_complete h]

theorem contState_fields (s : State) (mv : Move) :
    (contState s mv).board = moveBoard s mv ∧
    (contState s mv).turn = s.turn ∧
    (contState s mv).mustContinueFrom = some mv.toSq ∧
    (contState s mv).halfMovesNoProgress = s.halfMovesNoProgress ∧
    (contState s mv).moveCount = s.moveCount ∧
    (contState s mv).winner = s.winner :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem completeState_fields (s : State) (mv : Move) :
    (completeState s mv).board = moveBoard s mv ∧
    (completeState s mv).turn = s.turn.opponent ∧
    (completeState s mv).mustContinueFrom = none ∧
    (completeState s mv).halfMovesNoProgress = nextHalfMoves s mv ∧
    (completeState s mv).moveCount = wrapAddU32 s.moveCount ∧
    (completeState s mv).winner =
      checkGameOver (moveBoard s mv) s.turn.opponent (nextHalfMoves s mv) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ## Counter and continuation helper lemmas -/

theorem satAddU16_le (n : Nat) : satAddU16 n ≤ U16_MAX := by
  unfold satAddU16
  split <;> omega

theorem wrapAddU32_le (n : Nat) : wrapAddU32 n ≤ U32_MAX := by
  unfold wrapAddU32
  split <;> omega

theorem nextHalfMoves_le (s : State) (mv : Move) :
    nextHalfMoves s mv ≤ U16_MAX := by
  unfold nextHalfMoves
  split
  · decide
  · exact satAddU16_le _

theorem canContinue_jump {s : State} {mv : Move} (h : canContinue s mv = true) :
    mv.isJump = true := by
  unfold canContinue at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem canContinue_not_crowned {s : State} {mv : Move} (h : canContinue s mv = true) :
    (moveUndo s mv).crowned = false := by
  unfold canContinue at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

theorem canContinue_further_jumps {s : State} {mv : Move} (h : canContinue s mv = true) :
    (getPieceJumps (moveBoard s mv) mv.toSq s.turn).isEmpty = false := by
  unfold canContinue at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem exists_mem_of_isEmpty_false {α : Type} {l : List α} (h : l.isEmpty = false) :
    ∃ x, x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a t => exact ⟨a, by simp⟩

theorem length_pos_of_isEmpty_false {α : Type} {l : List α} (h : l.isEmpty = false) :
    0 < l.length := by
  obtain ⟨a, ha⟩ := exists_mem_of_isEmpty_false h
  cases l with
  | nil => cases ha
  | cons x t => simp

theorem isEmpty_false_of_mem {α : Type} {l : List α} {a : α} (ha : a ∈ l) :
    l.isEmpty = false := by
  cases l with
  | nil => cases ha
  | cons x t => rfl

/-! ## Row/rank and no-man-on-far-rank facts -/

theorem squareRow_eq_zero_iff (sq : Fin 32) : squareRow sq = 0 ↔ sq.val ≤ 3 := by
  revert sq
  decide

theorem squareRow_eq_seven_iff (sq : Fin 32) : squareRow sq = 7 ↔ sq.val ≥ 28 := by
  revert sq
  decide

theorem finalPiece_eq_redMan_iff (prev : Piece) (to : Fin 32) :
    (finalPiece prev to).1 = .redMan ↔ prev = .redMan ∧ ¬ to.val ≤ 3 := by
  unfold finalPiece
  cases prev <;> by_cases h1 : to.val ≤ 3 <;> by_cases h2 : to.val ≥ 28 <;>
    simp [h1, h2]

theorem finalPiece_eq_blackMan_iff (prev : Piece) (to : Fin 32) :
    (finalPiece prev to).1 = .blackMan ↔ prev = .blackMan ∧ ¬ to.val ≥ 28 := by
  unfold finalPiece
  cases prev <;> by_cases h1 : to.val ≤ 3 <;> by_cases h2 : to.val ≥ 28 <;>
    simp [h1, h2]

theorem finalPiece_redMan_row {prev : Piece} {to : Fin 32}
    (h : (finalPiece prev to).1 = .redMan) : squareRow to ≠ 0 := by
  have hp := (finalPiece_eq_redMan_iff prev to).1 h
  intro hrow
  rw [squareRow_eq_zero_iff] at hrow
  omega

theorem finalPiece_blackMan_row {prev : Piece} {to : Fin 32}
    (h : (finalPiece prev to).1 = .blackMan) : squareRow to ≠ 7 := by
  have hp := (finalPiece_eq_blackMan_iff prev to).1 h
  intro hrow
  rw [squareRow_eq_seven_iff] at hrow
  omega

theorem set_preserves_noMan (b : Board) (sq : Fin 32) (x : Piece)
    (piece : Piece) (row : Nat)
    (h : ∀ s, b s = piece → squareRow s ≠ row)
    (hx : x = piece → squareRow sq ≠ row) :
    ∀ s, Board.set b sq x s = piece → squareRow s ≠ row := by
  intro s hs
  by_cases h_eq : s = sq
  · subst s
    rw [Board.set_self] at hs
    exact hx hs
  · rw [Board.set_of_ne b sq s x h_eq] at hs
    exact h s hs

theorem step_preserves_noMan {b : Board} {player : Player} {mv : Move}
    (hstep : IsStep b player mv) (piece : Piece) (row : Nat)
    (hempty : Piece.empty ≠ piece)
    (h : ∀ s, b s = piece → squareRow s ≠ row)
    (hfinal : (finalPiece (b mv.fromSq) mv.toSq).1 = piece → squareRow mv.toSq ≠ row) :
    ∀ s, (applyMoveInPlace b mv).1 s = piece → squareRow s ≠ row := by
  rw [applyMoveInPlace_step_board hstep]
  have h1 := set_preserves_noMan b mv.fromSq .empty piece row h (by intro he; exact fun _ => hempty he)
  exact set_preserves_noMan _ mv.toSq (finalPiece (b mv.fromSq) mv.toSq).1 piece row h1 hfinal

theorem jump_preserves_noMan {b : Board} {player : Player} {mv : Move} {cap : Fin 32}
    (hjump : IsJump b player mv) (hcapEq : mv.captured = some cap)
    (piece : Piece) (row : Nat)
    (hempty : Piece.empty ≠ piece)
    (h : ∀ s, b s = piece → squareRow s ≠ row)
    (hfinal : (finalPiece (b mv.fromSq) mv.toSq).1 = piece → squareRow mv.toSq ≠ row) :
    ∀ s, (applyMoveInPlace b mv).1 s = piece → squareRow s ≠ row := by
  rw [applyMoveInPlace_jump_board hjump hcapEq]
  have h1 := set_preserves_noMan b mv.fromSq .empty piece row h (by intro he; exact fun _ => hempty he)
  have h2 := set_preserves_noMan (Board.set b mv.fromSq .empty) cap .empty piece row h1
    (by intro he; exact fun _ => hempty he)
  exact set_preserves_noMan _ mv.toSq (finalPiece (b mv.fromSq) mv.toSq).1 piece row h2 hfinal

theorem legalMove_noRedMan {b : Board} {p : Player} {req : Option (Fin 32)} {mv : Move}
    (hl : IsLegalMove b p req mv)
    (h : ∀ s, b s = .redMan → squareRow s ≠ 0) :
    ∀ s, (applyMoveInPlace b mv).1 s = .redMan → squareRow s ≠ 0 := by
  rcases hl.jump_or_step with hj | hs
  · rcases hj.captured_some with ⟨cap, hcap⟩
    exact jump_preserves_noMan hj hcap .redMan 0 (by decide) h
      (fun he => finalPiece_redMan_row he)
  · exact step_preserves_noMan hs .redMan 0 (by decide) h (fun he => finalPiece_redMan_row he)

theorem legalMove_noBlackMan {b : Board} {p : Player} {req : Option (Fin 32)} {mv : Move}
    (hl : IsLegalMove b p req mv)
    (h : ∀ s, b s = .blackMan → squareRow s ≠ 7) :
    ∀ s, (applyMoveInPlace b mv).1 s = .blackMan → squareRow s ≠ 7 := by
  rcases hl.jump_or_step with hj | hs
  · rcases hj.captured_some with ⟨cap, hcap⟩
    exact jump_preserves_noMan hj hcap .blackMan 7 (by decide) h
      (fun he => finalPiece_blackMan_row he)
  · exact step_preserves_noMan hs .blackMan 7 (by decide) h (fun he => finalPiece_blackMan_row he)

theorem legalMove_counts_bound {b : Board} {p : Player} {req : Option (Fin 32)} {mv : Move}
    (hl : IsLegalMove b p req mv) (hred : b.redCount ≤ 12) (hblack : b.blackCount ≤ 12) :
    (applyMoveInPlace b mv).1.redCount ≤ 12 ∧ (applyMoveInPlace b mv).1.blackCount ≤ 12 := by
  rcases hl.jump_or_step with hj | hs
  · have hr := redCount_jump hj
    have hb := blackCount_jump hj
    rcases p with _ | _ <;> simp only [reduceCtorEq, ite_false, ite_true] at hr hb <;> omega
  · have hr := redCount_step hs
    have hb := blackCount_step hs
    omega

theorem moveBoard_counts_bound {s : State} {mv : Move}
    (hl : IsLegalMove s.board s.turn s.mustContinueFrom mv)
    (hred : s.board.redCount ≤ 12) (hblack : s.board.blackCount ≤ 12) :
    (moveBoard s mv).redCount ≤ 12 ∧ (moveBoard s mv).blackCount ≤ 12 :=
  legalMove_counts_bound hl hred hblack

/-! ## Reachability invariant -/

structure Inv (s : State) : Prop where
  red_le : s.board.redCount ≤ 12
  black_le : s.board.blackCount ≤ 12
  no_red_man_row0 : ∀ sq, s.board sq = .redMan → squareRow sq ≠ 0
  no_black_man_row7 : ∀ sq, s.board sq = .blackMan → squareRow sq ≠ 7
  half_bound : s.halfMovesNoProgress ≤ U16_MAX
  move_bound : s.moveCount ≤ U32_MAX
  winner_matches : s.winner = checkGameOver s.board s.turn s.halfMovesNoProgress
  pending_ok :
    match s.mustContinueFrom with
    | none => True
    | some sq =>
        s.winner = .ongoing ∧
        isPlayerPiece (s.board sq) s.turn = true ∧
        0 < (getPieceJumps s.board sq s.turn).length
  ongoing_half : s.winner = .ongoing → s.halfMovesNoProgress < DRAW_RULE_HALF_MOVES

/-! ## Initial-state facts -/

theorem initial_redCount : initialBoard.redCount = 12 := by decide
theorem initial_blackCount : initialBoard.blackCount = 12 := by decide
theorem initial_kingCounts : initialBoard.redKingCount = 0 ∧ initialBoard.blackKingCount = 0 := by
  constructor <;> decide
theorem initial_legalMoves_length : (getLegalMoves initialBoard .red none).length = 7 := by
  decide
theorem initial_noRedMan : ∀ sq, initialBoard sq = .redMan → squareRow sq ≠ 0 := by
  decide
theorem initial_noBlackMan : ∀ sq, initialBoard sq = .blackMan → squareRow sq ≠ 7 := by
  decide

theorem checkGameOver_initial : checkGameOver initialBoard .red 0 = .ongoing := by
  apply checkGameOver_eq_ongoing_of_conditions
  · decide
  · rw [initial_redCount]; decide
  · rw [initial_blackCount]; decide
  · have hne : getLegalMoves initialBoard .red none ≠ [] := by
      intro hnil
      have hlen := initial_legalMoves_length
      rw [hnil] at hlen
      simp at hlen
    cases h : (getLegalMoves initialBoard .red none).isEmpty
    · rfl
    · exact absurd (List.isEmpty_iff.mp h) hne

theorem State.new_inv : Inv State.new := by
  refine
    { red_le := by
        change initialBoard.redCount ≤ 12
        rw [initial_redCount]
        omega
      black_le := by
        change initialBoard.blackCount ≤ 12
        rw [initial_blackCount]
        omega
      no_red_man_row0 := initial_noRedMan
      no_black_man_row7 := initial_noBlackMan
      half_bound := by simp [State.new]
      move_bound := by simp [State.new]
      winner_matches := by
        change Winner.ongoing = checkGameOver initialBoard .red 0
        rw [checkGameOver_initial]
      pending_ok := by simp [State.new]
      ongoing_half := by
        intro _
        change 0 < DRAW_RULE_HALF_MOVES
        decide }



/-! ## Board-update facts -/

theorem finalPiece_own {piece : Piece} {player : Player} {to : Fin 32}
    (h : isPlayerPiece piece player = true) :
    isPlayerPiece (finalPiece piece to).1 player = true := by
  rcases player with _ | _
  · simpa [isPlayerPiece] using finalPiece_red_of_red (isRed_of_own_red h)
  · simpa [isPlayerPiece] using finalPiece_black_of_black (isBlack_of_own_black h)

theorem applyMoveInPlace_step_at_to {b : Board} {p : Player} {mv : Move}
    (h : IsStep b p mv) :
    (applyMoveInPlace b mv).1 mv.toSq = (finalPiece (b mv.fromSq) mv.toSq).1 := by
  rw [applyMoveInPlace_step_board h]
  exact Board.set_self _ _ _

theorem applyMoveInPlace_jump_at_to {b : Board} {p : Player} {mv : Move} {cap : Fin 32}
    (h : IsJump b p mv) (hcap : mv.captured = some cap) :
    (applyMoveInPlace b mv).1 mv.toSq = (finalPiece (b mv.fromSq) mv.toSq).1 := by
  rw [applyMoveInPlace_jump_board h hcap]
  exact Board.set_self _ _ _

theorem applyMoveInPlace_step_at_from {b : Board} {p : Player} {mv : Move}
    (h : IsStep b p mv) :
    (applyMoveInPlace b mv).1 mv.fromSq = .empty := by
  rw [applyMoveInPlace_step_board h]
  have hne : mv.fromSq ≠ mv.toSq := h.to_ne_from.symm
  rw [Board.set_of_ne (Board.set b mv.fromSq .empty) mv.toSq mv.fromSq
    (finalPiece (b mv.fromSq) mv.toSq).1 hne]
  exact Board.set_self _ _ _

theorem applyMoveInPlace_jump_at_from {b : Board} {p : Player} {mv : Move} {cap : Fin 32}
    (h : IsJump b p mv) (hcap : mv.captured = some cap) :
    (applyMoveInPlace b mv).1 mv.fromSq = .empty := by
  rw [applyMoveInPlace_jump_board h hcap]
  rcases h.shape with ⟨c, hcEq, htoFrom, hcapFrom, htoCap, hempty, hcapOpp⟩
  have hcapEq : c = cap := Option.some.inj (hcEq.symm.trans hcap)
  subst c
  have hfto : mv.fromSq ≠ mv.toSq := htoFrom.symm
  have hfc : mv.fromSq ≠ cap := hcapFrom.symm
  rw [Board.set_of_ne _ mv.toSq mv.fromSq _ hfto]
  rw [Board.set_of_ne _ cap mv.fromSq .empty hfc]
  exact Board.set_self _ _ _

theorem applyMoveInPlace_jump_at_cap {b : Board} {p : Player} {mv : Move} {cap : Fin 32}
    (h : IsJump b p mv) (hcap : mv.captured = some cap) :
    (applyMoveInPlace b mv).1 cap = .empty := by
  rw [applyMoveInPlace_jump_board h hcap]
  rcases h.shape with ⟨c, hcEq, htoFrom, hcapFrom, htoCap, hempty, hcapOpp⟩
  have hcapEq : c = cap := Option.some.inj (hcEq.symm.trans hcap)
  subst c
  rw [Board.set_of_ne _ mv.toSq cap _ htoCap.symm]
  exact Board.set_self _ _ _

theorem applyMoveInPlace_step_other {b : Board} {p : Player} {mv : Move}
    (h : IsStep b p mv) {sq : Fin 32} (hfrom : sq ≠ mv.fromSq)
    (hto : sq ≠ mv.toSq) :
    (applyMoveInPlace b mv).1 sq = b sq := by
  rw [applyMoveInPlace_step_board h]
  rw [Board.set_of_ne _ mv.toSq sq _ hto]
  rw [Board.set_of_ne b mv.fromSq sq .empty hfrom]

theorem applyMoveInPlace_jump_other {b : Board} {p : Player} {mv : Move} {cap : Fin 32}
    (h : IsJump b p mv) (hcap : mv.captured = some cap)
    {sq : Fin 32} (hfrom : sq ≠ mv.fromSq) (hcapne : sq ≠ cap)
    (hto : sq ≠ mv.toSq) :
    (applyMoveInPlace b mv).1 sq = b sq := by
  rw [applyMoveInPlace_jump_board h hcap]
  rw [Board.set_of_ne _ mv.toSq sq _ hto]
  rw [Board.set_of_ne _ cap sq .empty hcapne]
  rw [Board.set_of_ne b mv.fromSq sq .empty hfrom]

theorem canContinue_false_of_crowned {s : State} {mv : Move}
    (hcr : (moveUndo s mv).crowned = true) : canContinue s mv = false := by
  unfold canContinue
  simp [hcr]

theorem canContinue_false_of_not_jump {s : State} {mv : Move}
    (hj : mv.isJump = false) : canContinue s mv = false := by
  unfold canContinue
  simp [hj]

theorem canContinue_iff (s : State) (mv : Move) :
    canContinue s mv = true ↔
      mv.isJump = true ∧ (moveUndo s mv).crowned = false ∧
        (getPieceJumps (moveBoard s mv) mv.toSq s.turn).isEmpty = false := by
  unfold canContinue
  by_cases hj : mv.isJump = true
  · by_cases hc : (moveUndo s mv).crowned = false
    · by_cases hf : (getPieceJumps (moveBoard s mv) mv.toSq s.turn).isEmpty = false
      · simp [hj, hc, hf]
      · have hf' : (getPieceJumps (moveBoard s mv) mv.toSq s.turn).isEmpty = true := by
          cases h : (getPieceJumps (moveBoard s mv) mv.toSq s.turn).isEmpty <;> simp_all
        simp [hj, hc, hf']
    · have hc' : (moveUndo s mv).crowned = true := by
        cases h : (moveUndo s mv).crowned <;> simp_all
      simp [hj, hc']
  · have hj' : mv.isJump = false := by
      cases h : mv.isJump <;> simp_all
    simp [hj']

theorem continuation_landing_own {s : State} {mv : Move}
    (hcont : canContinue s mv = true) :
    isPlayerPiece (moveBoard s mv mv.toSq) s.turn = true := by
  obtain ⟨w, hw⟩ := exists_mem_of_isEmpty_false (canContinue_further_jumps hcont)
  have hmem := (mem_getPieceJumps_iff (moveBoard s mv) mv.toSq s.turn w).1 hw
  have hown := hmem.2.own
  rwa [hmem.1] at hown

theorem continuation_both_colors_pos {s : State} {mv : Move}
    (hcont : canContinue s mv = true) :
    0 < (moveBoard s mv).redCount ∧ 0 < (moveBoard s mv).blackCount := by
  obtain ⟨w, hw⟩ := exists_mem_of_isEmpty_false (canContinue_further_jumps hcont)
  have hmem := (mem_getPieceJumps_iff (moveBoard s mv) mv.toSq s.turn w).1 hw
  let b := moveBoard s mv
  have hownLanding : isPlayerPiece (b mv.toSq) s.turn = true := by
    have h := hmem.2.own
    rw [hmem.1] at h
    exact h
  rcases hmem.2.exists_cap with ⟨cap, d, hcap, hwOwn, ha, hjcoord, hempty, hcapOpp⟩
  cases ht : s.turn with
  | red =>
      have hownL := hownLanding
      have hcapR := hcapOpp
      rw [ht] at hownL hcapR
      constructor
      · apply boardCount_pos_of_piece (p := Piece.isRed) (sq := mv.toSq)
        exact isRed_of_own_red hownL
      · apply boardCount_pos_of_piece (p := Piece.isBlack) (sq := cap)
        exact isBlack_of_opponent_red hcapR
  | black =>
      have hownL := hownLanding
      have hcapR := hcapOpp
      rw [ht] at hownL hcapR
      constructor
      · apply boardCount_pos_of_piece (p := Piece.isRed) (sq := cap)
        exact isRed_of_opponent_black hcapR
      · apply boardCount_pos_of_piece (p := Piece.isBlack) (sq := mv.toSq)
        exact isBlack_of_own_black hownL

theorem playerCount_le_of_counts {b : Board} {p : Player}
    (hred : b.redCount ≤ 12) (hblack : b.blackCount ≤ 12) :
    Board.playerCount b p ≤ 12 := by
  rcases p with _ | _
  · change b.redCount ≤ 12
    exact hred
  · change b.blackCount ≤ 12
    exact hblack

theorem continuation_legal_nonempty {s : State} {mv : Move}
    (hcont : canContinue s mv = true)
    (hbound : Board.playerCount (moveBoard s mv) s.turn ≤ 12) :
    (getLegalMoves (moveBoard s mv) s.turn none).isEmpty = false := by
  obtain ⟨w, hw⟩ := exists_mem_of_isEmpty_false (canContinue_further_jumps hcont)
  have hwIsJump := ((mem_getPieceJumps_iff (moveBoard s mv) mv.toSq s.turn w).1 hw).2
  have hwLegal := (mem_getLegalMoves_none_iff (moveBoard s mv) s.turn hbound w).2
    (Or.inl hwIsJump)
  exact isEmpty_false_of_mem hwLegal

/-! ## Legal-move soundness corollaries -/

theorem mem_legalMoves_imp_isLegalMove {s : State} {mv : Move}
    (hmem : mv ∈ s.legalMoves) :
    IsLegalMove s.board s.turn s.mustContinueFrom mv := by
  unfold State.legalMoves at hmem
  unfold IsLegalMove
  cases hreq : s.mustContinueFrom with
  | some sq =>
      rw [hreq] at hmem
      exact (mem_getLegalMoves_some_iff s.board s.turn sq mv).1 hmem
  | none =>
      rw [hreq] at hmem
      exact mem_getLegalMoves_none_sound s.board s.turn mv hmem

theorem getLegalMoves_none_nonjump_implies_noJumps {b : Board} {p : Player} {mv : Move}
    (hmem : mv ∈ getLegalMoves b p none) (hnj : mv.isJump = false) : NoJumps b p := by
  rcases mem_getLegalMoves_none_sound b p mv hmem with hj | ⟨hs, hno⟩
  · have hj1 := hj.1
    rw [hnj] at hj1
    exact Bool.noConfusion hj1
  · exact hno

theorem getLegalMoves_none_jump_when_hasJump {b : Board} {p : Player} {mv : Move}
    (hex : ∃ w : Move, IsJump b p w)
    (hmem : mv ∈ getLegalMoves b p none) : mv.isJump = true := by
  rcases mem_getLegalMoves_none_sound b p mv hmem with hj | ⟨hs, hno⟩
  · exact hj.1
  · exact absurd hex ((noJumps_iff_noIsJump b p).1 hno)

theorem getLegalMoves_some_empty_iff_noJumps {b : Board} {p : Player} {sq : Fin 32} :
    getLegalMoves b p (some sq) = [] ↔ getPieceJumps b sq p = [] := by
  rfl

theorem IsStep.redMan_row {b : Board} {p : Player} {mv : Move}
    (h : IsStep b p mv) (hp : b mv.fromSq = .redMan) :
    squareRow mv.fromSq = squareRow mv.toSq + 1 := by
  rcases h with ⟨_, _, _, _, d, ha, hs⟩
  rw [hp] at ha
  exact redMan_step_row ha hs

theorem IsStep.blackMan_row {b : Board} {p : Player} {mv : Move}
    (h : IsStep b p mv) (hp : b mv.fromSq = .blackMan) :
    squareRow mv.toSq = squareRow mv.fromSq + 1 := by
  rcases h with ⟨_, _, _, _, d, ha, hs⟩
  rw [hp] at ha
  exact blackMan_step_row ha hs

theorem IsJump.redMan_rows {b : Board} {p : Player} {mv : Move} {cap : Fin 32}
    (h : IsJump b p mv) (hcap : mv.captured = some cap) (hp : b mv.fromSq = .redMan) :
    squareRow mv.fromSq = squareRow cap + 1 ∧ squareRow cap = squareRow mv.toSq + 1 := by
  rcases h.exists_cap with ⟨cap', d, hcap', hown, ha, hj, hempty, hcapOpp⟩
  have hcapEq : cap' = cap := Option.some.inj (hcap'.symm.trans hcap)
  subst cap'
  rw [hp] at ha
  exact redMan_jump_rows ha hj

theorem IsJump.blackMan_rows {b : Board} {p : Player} {mv : Move} {cap : Fin 32}
    (h : IsJump b p mv) (hcap : mv.captured = some cap) (hp : b mv.fromSq = .blackMan) :
    squareRow cap = squareRow mv.fromSq + 1 ∧ squareRow mv.toSq = squareRow cap + 1 := by
  rcases h.exists_cap with ⟨cap', d, hcap', hown, ha, hj, hempty, hcapOpp⟩
  have hcapEq : cap' = cap := Option.some.inj (hcap'.symm.trans hcap)
  subst cap'
  rw [hp] at ha
  exact blackMan_jump_rows ha hj

/-! ## Exact hop transitions and rejections -/

theorem applyHop_terminal {s : State} {fromIdx toIdx : Fin 32}
    (h : s.winner ≠ .ongoing) :
    applyHop s fromIdx toIdx = (s, invalidResult) := by
  unfold applyHop
  by_cases hw : s.winner = .ongoing
  · exact absurd hw h
  · simp [hw]

theorem findMove_eq_none_of_no_match {legal : List Move} {fromIdx toIdx : Fin 32}
    (h : ∀ mv ∈ legal, ¬(mv.fromSq = fromIdx ∧ mv.toSq = toIdx)) :
    findMove legal fromIdx toIdx = none := by
  cases hf : findMove legal fromIdx toIdx with
  | none => rfl
  | some mv =>
      have hmem := List.mem_of_find?_eq_some hf
      have hcond := List.find?_some hf
      unfold findMove at hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact absurd ⟨hcond.1, hcond.2⟩ (h mv hmem)

theorem findMove_some_mem {legal : List Move} {fromIdx toIdx : Fin 32} {mv : Move}
    (hf : findMove legal fromIdx toIdx = some mv) : mv ∈ legal :=
  List.mem_of_find?_eq_some hf

theorem applyHop_reject_of_no_match {s : State} {fromIdx toIdx : Fin 32}
    (h : ∀ mv ∈ s.legalMoves, ¬(mv.fromSq = fromIdx ∧ mv.toSq = toIdx)) :
    applyHop s fromIdx toIdx = (s, invalidResult) := by
  unfold applyHop
  by_cases hw : s.winner = .ongoing
  · simp only [hw, ite_true]
    have hfind : findMove s.legalMoves fromIdx toIdx = none :=
      findMove_eq_none_of_no_match h
    simp [hfind]
  · simp [hw]

theorem applyHop_valid_eq_chosen {s : State} {fromIdx toIdx : Fin 32} {mv : Move}
    (hwin : s.winner = .ongoing)
    (hfind : findMove s.legalMoves fromIdx toIdx = some mv) :
    applyHop s fromIdx toIdx = applyChosen s mv := by
  unfold applyHop
  simp [hwin, hfind]

theorem applyHopNat_out_of_range {s : State} {fromIdx toIdx : Nat}
    (h : ¬ (fromIdx < 32 ∧ toIdx < 32)) :
    applyHopNat s fromIdx toIdx = (s, invalidResult) := by
  unfold applyHopNat
  simp [h]

theorem applyChosen_continuation_props {s : State} {mv : Move}
    (hc : canContinue s mv = true) :
    (applyChosen s mv).2.canContinueJump = true ∧
    (applyChosen s mv).2.turnComplete = false ∧
    (applyChosen s mv).1.mustContinueFrom = some mv.toSq ∧
    (applyChosen s mv).1.turn = s.turn ∧
    (applyChosen s mv).1.halfMovesNoProgress = s.halfMovesNoProgress ∧
    (applyChosen s mv).1.moveCount = s.moveCount ∧
    (applyChosen s mv).1.winner = s.winner := by
  have hst := applyChosen_cont_state hc
  rw [hst]
  have hcres : (applyChosen s mv).2.canContinueJump = true := by
    rw [applyChosen_canContinue]; exact hc
  have htc : (applyChosen s mv).2.turnComplete = false := by
    rw [applyChosen_turnComplete, hcres]; rfl
  exact ⟨hcres, htc, rfl, rfl, rfl, rfl, rfl⟩

theorem applyChosen_terminal_complete_props {s : State} {mv : Move}
    (h : canContinue s mv = false) :
    (applyChosen s mv).2.canContinueJump = false ∧
    (applyChosen s mv).2.turnComplete = true ∧
    (applyChosen s mv).1.mustContinueFrom = none ∧
    (applyChosen s mv).1.turn = s.turn.opponent ∧
    (applyChosen s mv).1.halfMovesNoProgress = nextHalfMoves s mv ∧
    (applyChosen s mv).1.moveCount = wrapAddU32 s.moveCount := by
  have hst := applyChosen_complete_state h
  rw [hst]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · rw [applyChosen_canContinue]; exact h
  · rw [applyChosen_turnComplete, applyChosen_canContinue, h]; rfl

theorem applyChosen_crowned_terminates {s : State} {mv : Move}
    (hcr : (applyChosen s mv).2.crowned = true) :
    (applyChosen s mv).2.canContinueJump = false ∧
    (applyChosen s mv).2.turnComplete = true ∧
    (applyChosen s mv).1.mustContinueFrom = none ∧
    (applyChosen s mv).1.turn = s.turn.opponent := by
  have hundo : (moveUndo s mv).crowned = true := by
    rw [← applyChosen_crowned]; exact hcr
  have hcf : canContinue s mv = false := canContinue_false_of_crowned hundo
  have hprops := applyChosen_terminal_complete_props hcf
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1⟩

theorem applyChosen_not_jump_completes {s : State} {mv : Move}
    (hj : mv.isJump = false) :
    (applyChosen s mv).2.canContinueJump = false ∧
    (applyChosen s mv).2.turnComplete = true ∧
    (applyChosen s mv).2.isJump = false := by
  have hcf := canContinue_false_of_not_jump (s := s) hj
  have hprops := applyChosen_terminal_complete_props hcf
  refine ⟨hprops.1, hprops.2.1, ?_⟩
  rw [applyChosen_isJump]; exact hj



/-! ## Invariant preservation -/

theorem applyChosen_inv {s : State} {mv : Move}
    (hinv : Inv s) (hwin : s.winner = .ongoing)
    (hl : IsLegalMove s.board s.turn s.mustContinueFrom mv) :
    Inv (applyChosen s mv).1 := by
  have hcb := moveBoard_counts_bound (s := s) (mv := mv) hl hinv.red_le hinv.black_le
  have hnr := legalMove_noRedMan (b := s.board) (p := s.turn)
    (req := s.mustContinueFrom) (mv := mv) hl hinv.no_red_man_row0
  have hnb := legalMove_noBlackMan (b := s.board) (p := s.turn)
    (req := s.mustContinueFrom) (mv := mv) hl hinv.no_black_man_row7
  by_cases hc : canContinue s mv = true
  · have hst : (applyChosen s mv).1 = contState s mv := applyChosen_cont_state hc
    rw [hst]
    have hboth := continuation_both_colors_pos (s := s) (mv := mv) hc
    have hleghalf : s.halfMovesNoProgress < DRAW_RULE_HALF_MOVES :=
      hinv.ongoing_half hwin
    have hpcount : Board.playerCount (moveBoard s mv) s.turn ≤ 12 :=
      playerCount_le_of_counts hcb.1 hcb.2
    have hlegal := continuation_legal_nonempty (s := s) (mv := mv) hc hpcount
    have hcg : checkGameOver (moveBoard s mv) s.turn s.halfMovesNoProgress = .ongoing :=
      checkGameOver_eq_ongoing_of_conditions hleghalf (by omega) (by omega) hlegal
    refine
      { red_le := hcb.1
        black_le := hcb.2
        no_red_man_row0 := hnr
        no_black_man_row7 := hnb
        half_bound := hinv.half_bound
        move_bound := hinv.move_bound
        winner_matches := ?_
        pending_ok := ?_
        ongoing_half := ?_ }
    · change s.winner = checkGameOver (moveBoard s mv) s.turn s.halfMovesNoProgress
      exact hwin.trans hcg.symm
    · change (match some mv.toSq with
        | none => True
        | some sq => s.winner = .ongoing ∧
            isPlayerPiece (moveBoard s mv sq) s.turn = true ∧
            0 < (getPieceJumps (moveBoard s mv) sq s.turn).length)
      refine ⟨hwin, ?_, ?_⟩
      · exact continuation_landing_own hc
      · exact length_pos_of_isEmpty_false (canContinue_further_jumps hc)
    · intro hg
      have hg' : s.winner = .ongoing := by
        change s.winner = .ongoing at hg
        exact hg
      exact hinv.ongoing_half hg'
  · have hcf : canContinue s mv = false := by
      cases h : canContinue s mv with
      | false => rfl
      | true => exact absurd h hc
    have hst : (applyChosen s mv).1 = completeState s mv := applyChosen_complete_state hcf
    rw [hst]
    refine
      { red_le := hcb.1
        black_le := hcb.2
        no_red_man_row0 := hnr
        no_black_man_row7 := hnb
        half_bound := nextHalfMoves_le s mv
        move_bound := wrapAddU32_le s.moveCount
        winner_matches := ?_
        pending_ok := ?_
        ongoing_half := ?_ }
    · rfl
    · simp [completeState]
    · intro hg
      have hcg : checkGameOver (moveBoard s mv) s.turn.opponent (nextHalfMoves s mv) =
          .ongoing := by
        simpa [completeState] using hg
      exact checkGameOver_ongoing_half_lt hcg

theorem applyHop_inv {s : State} (hinv : Inv s) (fromIdx toIdx : Fin 32) :
    Inv (applyHop s fromIdx toIdx).1 := by
  unfold applyHop
  by_cases hwin : s.winner = .ongoing
  · simp only [hwin, ite_true]
    cases hfind : findMove s.legalMoves fromIdx toIdx with
    | none =>
        simp
        exact hinv
    | some mv =>
        simp
        have hmem := findMove_some_mem hfind
        have hl := mem_legalMoves_imp_isLegalMove hmem
        exact applyChosen_inv hinv hwin hl
  · simp [hwin]
    exact hinv

/-- States reachable from the initial position by any sequence of hops. -/
inductive Reachable : State → Prop
  | initial : Reachable State.new
  | hop {s s' : State} {fromIdx toIdx : Fin 32} {res : ApplyResult}
      (hr : Reachable s) (heq : applyHop s fromIdx toIdx = (s', res)) : Reachable s'

theorem Reachable.inv {s : State} (h : Reachable s) : Inv s := by
  induction h with
  | initial => exact State.new_inv
  | @hop s s' fromIdx toIdx res hr heq ih =>
      have hstep := applyHop_inv ih fromIdx toIdx
      rw [heq] at hstep
      exact hstep



/-! ## Additional transition and status corollaries -/

theorem applyHop_rejected_unchanged {s : State} {fromIdx toIdx : Fin 32}
    (h : (applyHop s fromIdx toIdx).2.valid = false) :
    (applyHop s fromIdx toIdx).1 = s := by
  unfold applyHop at h ⊢
  by_cases hwin : s.winner = .ongoing
  · simp only [hwin, ite_true] at h ⊢
    cases hfind : findMove s.legalMoves fromIdx toIdx with
    | none => rfl
    | some mv =>
        have hv := applyChosen_valid s mv
        simp only [hfind] at h
        rw [hv] at h
        exact Bool.noConfusion h
  · simp [hwin]

theorem applyChosen_complete_winner {s : State} {mv : Move}
    (h : canContinue s mv = false) :
    (applyChosen s mv).1.winner =
      checkGameOver (moveBoard s mv) s.turn.opponent (nextHalfMoves s mv) := by
  rw [applyChosen_complete_state h]
  rfl

theorem applyChosen_complete_turn {s : State} {mv : Move}
    (h : canContinue s mv = false) :
    (applyChosen s mv).1.turn = s.turn.opponent := by
  rw [applyChosen_complete_state h]
  rfl

theorem applyChosen_complete_half {s : State} {mv : Move}
    (h : canContinue s mv = false) :
    (applyChosen s mv).1.halfMovesNoProgress = nextHalfMoves s mv := by
  rw [applyChosen_complete_state h]
  rfl

theorem applyChosen_complete_moveCount {s : State} {mv : Move}
    (h : canContinue s mv = false) :
    (applyChosen s mv).1.moveCount = wrapAddU32 s.moveCount := by
  rw [applyChosen_complete_state h]
  rfl

theorem applyChosen_cont_turn {s : State} {mv : Move}
    (h : canContinue s mv = true) :
    (applyChosen s mv).1.turn = s.turn := by
  rw [applyChosen_cont_state h]; rfl

theorem applyChosen_cont_half {s : State} {mv : Move}
    (h : canContinue s mv = true) :
    (applyChosen s mv).1.halfMovesNoProgress = s.halfMovesNoProgress := by
  rw [applyChosen_cont_state h]; rfl

theorem applyChosen_cont_moveCount {s : State} {mv : Move}
    (h : canContinue s mv = true) :
    (applyChosen s mv).1.moveCount = s.moveCount := by
  rw [applyChosen_cont_state h]; rfl

theorem applyChosen_cont_winner {s : State} {mv : Move}
    (h : canContinue s mv = true) :
    (applyChosen s mv).1.winner = s.winner := by
  rw [applyChosen_cont_state h]; rfl

theorem applyChosen_cont_mustContinue {s : State} {mv : Move}
    (h : canContinue s mv = true) :
    (applyChosen s mv).1.mustContinueFrom = some mv.toSq := by
  rw [applyChosen_cont_state h]; rfl

theorem getLegalMoves_some_only_jumps_from {b : Board} {p : Player} {sq : Fin 32}
    {mv : Move} (hmem : mv ∈ getLegalMoves b p (some sq)) :
    mv.isJump = true ∧ mv.fromSq = sq := by
  have h := (mem_getLegalMoves_some_iff b p sq mv).1 hmem
  exact ⟨h.1.1, h.2⟩

theorem continuation_isJump {s : State} {mv : Move}
    (hl : IsLegalMove s.board s.turn s.mustContinueFrom mv)
    (hc : canContinue s mv = true) : IsJump s.board s.turn mv := by
  rcases hl.jump_or_step with hj | hs
  · exact hj
  · have hjump := canContinue_jump hc
    rw [hs.1] at hjump
    exact Bool.noConfusion hjump

theorem continuation_captures_enemy_count {s : State} {mv : Move}
    (hl : IsLegalMove s.board s.turn s.mustContinueFrom mv)
    (hc : canContinue s mv = true) :
    (s.turn = .red →
      (moveBoard s mv).redCount = s.board.redCount ∧
      (moveBoard s mv).blackCount = s.board.blackCount - 1) ∧
    (s.turn = .black →
      (moveBoard s mv).blackCount = s.board.blackCount ∧
      (moveBoard s mv).redCount = s.board.redCount - 1) := by
  have hj := continuation_isJump hl hc
  have hr := redCount_jump (b := s.board) (player := s.turn) (mv := mv) hj
  have hb := blackCount_jump (b := s.board) (player := s.turn) (mv := mv) hj
  change (applyMoveInPlace s.board mv).1.redCount = _ at hr
  change (applyMoveInPlace s.board mv).1.blackCount = _ at hb
  constructor
  · intro ht
    rw [ht] at hr hb
    simp only [reduceCtorEq, ite_false, ite_true] at hr hb
    exact ⟨hr, hb⟩
  · intro ht
    rw [ht] at hr hb
    simp only [reduceCtorEq, ite_false, ite_true] at hr hb
    exact ⟨hb, hr⟩

theorem totalPieces_step {b : Board} {p : Player} {mv : Move} (hs : IsStep b p mv) :
    (applyMoveInPlace b mv).1.redCount + (applyMoveInPlace b mv).1.blackCount =
      b.redCount + b.blackCount := by
  have hr := redCount_step hs
  have hb := blackCount_step hs
  omega

theorem totalPieces_jump {b : Board} {p : Player} {mv : Move} (hj : IsJump b p mv) :
    (applyMoveInPlace b mv).1.redCount + (applyMoveInPlace b mv).1.blackCount =
      b.redCount + b.blackCount - 1 := by
  have hr := redCount_jump hj
  have hb := blackCount_jump hj
  rcases p with _ | _ <;>
    simp only [reduceCtorEq, ite_false, ite_true] at hr hb
  · have hpos : 0 < b.blackCount := by
      rcases hj.exists_cap with ⟨cap, d, hcap, hown, ha, hcoord, hempty, hcapOpp⟩
      apply boardCount_pos_of_piece (p := Piece.isBlack) (sq := cap)
      exact isBlack_of_opponent_red hcapOpp
    omega
  · have hpos : 0 < b.redCount := by
      rcases hj.exists_cap with ⟨cap, d, hcap, hown, ha, hcoord, hempty, hcapOpp⟩
      apply boardCount_pos_of_piece (p := Piece.isRed) (sq := cap)
      exact isRed_of_opponent_black hcapOpp
    omega

theorem Reachable.mem_legalMoves_iff {s : State} (hr : Reachable s) (mv : Move) :
    mv ∈ s.legalMoves ↔ IsLegalMove s.board s.turn s.mustContinueFrom mv := by
  have hinv := Reachable.inv hr
  unfold State.legalMoves
  unfold IsLegalMove
  cases hreq : s.mustContinueFrom with
  | some sq =>
      exact mem_getLegalMoves_some_iff s.board s.turn sq mv
  | none =>
      exact mem_getLegalMoves_none_iff s.board s.turn
        (playerCount_le_of_counts (b := s.board) (p := s.turn) hinv.red_le hinv.black_le) mv

/-! ## Evaluation, difficulty, and state-hash facts -/

theorem evaluateBoard_black (b : Board) :
    evaluateBoard b .black = -evaluateBoard b .red := by
  unfold evaluateBoard
  dsimp only
  omega

theorem evaluateBoard_opponent (b : Board) (p : Player) :
    evaluateBoard b p.opponent = -evaluateBoard b p := by
  cases p
  · exact evaluateBoard_black b
  · have h := evaluateBoard_black b
    simpa [Player.opponent] using congrArg Neg.neg h.symm

theorem Difficulty.next_cycle (d : Difficulty) :
    d.next.next.next = d := by
  cases d <;> rfl

theorem stateHash_update_counters (s : State) (half mc : Nat) :
    stateHash { s with halfMovesNoProgress := half, moveCount := mc } = stateHash s := rfl

theorem stateHash_eq_of_fields {s t : State}
    (hb : s.board = t.board) (ht : s.turn = t.turn)
    (hm : s.mustContinueFrom = t.mustContinueFrom) (hw : s.winner = t.winner) :
    stateHash s = stateHash t := by
  unfold stateHash
  rw [hb, ht, hm, hw]

theorem stateHash_rejected_unchanged {s : State} {fromIdx toIdx : Fin 32}
    (h : (applyHop s fromIdx toIdx).2.valid = false) :
    stateHash (applyHop s fromIdx toIdx).1 = stateHash s := by
  rw [applyHop_rejected_unchanged h]



/-! ## Public initial-position corollaries -/

theorem Board.redCount_le_32 (b : Board) : b.redCount ≤ 32 := by
  unfold Board.redCount
  have h := List.countP_le_length (p := fun sq => (b sq).isRed) (l := List.finRange 32)
  simpa using h

theorem Board.blackCount_le_32 (b : Board) : b.blackCount ≤ 32 := by
  unfold Board.blackCount
  have h := List.countP_le_length (p := fun sq => (b sq).isBlack) (l := List.finRange 32)
  simpa using h

theorem State.new_pieceCounts : State.new.pieceCounts = (12, 12) := by
  apply Prod.ext
  · exact initial_redCount
  · exact initial_blackCount

theorem State.new_kingCounts : State.new.kingCounts = (0, 0) := by
  apply Prod.ext
  · exact initial_kingCounts.1
  · exact initial_kingCounts.2

theorem State.new_legalMoves_length : State.new.legalMoves.length = 7 :=
  initial_legalMoves_length

theorem initial_stateHash : stateHash State.new = 0x08f16feb := by
  decide


end LdltCheckers
