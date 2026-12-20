import Std
import Init.Omega
import LdltChess.Basic
import LdltChess.Rules
import LdltChess.Invariants
import LdltChess.MoveProofs
import LdltChess.AttackProofs

/-!
# Transition, history, status, and invariant proofs

Kernel-checked properties of `applyMoveUnchecked`, `updateStatus`, and
`applyMove`: exact rejected-move no-mutation, turn/history updates,
en-passant lifetime, castling-right clearing, status consistency, and
preservation of the reachable-state invariant.
-/

namespace LdltChess

-- ---------------------------------------------------------------------------
-- Exact field updates of applyMoveUnchecked
-- ---------------------------------------------------------------------------

theorem applyMoveUnchecked_turn (s : State) (m : ChessMove) :
    (applyMoveUnchecked s m).turn = s.turn.opponent := by
  unfold applyMoveUnchecked
  rfl

theorem applyMoveUnchecked_status (s : State) (m : ChessMove) :
    (applyMoveUnchecked s m).status = s.status := by
  unfold applyMoveUnchecked
  rfl

theorem applyMoveUnchecked_enPassant (s : State) (m : ChessMove) :
    (applyMoveUnchecked s m).enPassant = epAfter s m := by
  unfold applyMoveUnchecked
  rfl

theorem applyMoveUnchecked_halfmove (s : State) (m : ChessMove) :
    (applyMoveUnchecked s m).halfmoveClock =
      if (pieceKind? (s.board m.fromSq) == some .pawn) || m.isCapture
      then 0 else satSucc16 s.halfmoveClock := by
  unfold applyMoveUnchecked
  dsimp only

theorem applyMoveUnchecked_fullmove (s : State) (m : ChessMove) :
    (applyMoveUnchecked s m).fullmoveNumber =
      if (s.turn == .black) then satSucc16 s.fullmoveNumber else s.fullmoveNumber := by
  unfold applyMoveUnchecked
  dsimp only

theorem applyMoveUnchecked_board_of_castling (s : State) (m : ChessMove)
    (h : m.isCastling = true) :
    (applyMoveUnchecked s m).board =
      let pieceOpt := s.board m.fromSq
      let b0 := Board.set s.board m.fromSq none
      let b1 := Board.set b0 m.toSq pieceOpt
      if m.toSq.val == 6 then
        Board.set (Board.set b1 (7 : Square) none) (5 : Square) (some ⟨.white, .rook⟩)
      else if m.toSq.val == 2 then
        Board.set (Board.set b1 (0 : Square) none) (3 : Square) (some ⟨.white, .rook⟩)
      else if m.toSq.val == 62 then
        Board.set (Board.set b1 (63 : Square) none) (61 : Square) (some ⟨.black, .rook⟩)
      else if m.toSq.val == 58 then
        Board.set (Board.set b1 (56 : Square) none) (59 : Square) (some ⟨.black, .rook⟩)
      else b1 := by
  unfold applyMoveUnchecked
  simp only [h, ite_true]

theorem applyMoveUnchecked_board_of_normal (s : State) (m : ChessMove)
    (hc : m.isCastling = false) (he : m.isEnPassant = false) :
    (applyMoveUnchecked s m).board =
      let b0 := Board.set s.board m.fromSq none
      match m.promo with
      | some k => Board.set b0 m.toSq (some ⟨s.turn, k⟩)
      | none => Board.set b0 m.toSq (s.board m.fromSq) := by
  unfold applyMoveUnchecked
  simp only [hc, he, Bool.false_eq_true, ite_false]
  rfl

theorem applyMoveUnchecked_board_of_enPassant (s : State) (m : ChessMove)
    (hc : m.isCastling = false) (he : m.isEnPassant = true) :
    (applyMoveUnchecked s m).board =
      let pieceOpt := s.board m.fromSq
      let b0 := Board.set s.board m.fromSq none
      let b1 := Board.set b0 m.toSq pieceOpt
      let cap : Option Square :=
        let f : Int := Int.ofNat (squareFile m.toSq)
        let r : Int := Int.ofNat (squareRank m.toSq)
        if s.turn == .white then intCoordToSquare f (r - 1)
        else intCoordToSquare f (r + 1)
      match cap with
      | some c => Board.set b1 c none
      | none => b1 := by
  unfold applyMoveUnchecked
  simp only [hc, he, Bool.false_eq_true, ite_false]
  rfl

-- ---------------------------------------------------------------------------
-- En passant target characterization
-- ---------------------------------------------------------------------------

theorem epAfter_some_props {s : State} {m : ChessMove} {sq : Square}
    (h : epAfter s m = some sq) :
    m.isCastling = false ∧ m.isEnPassant = false ∧
      ∃ p : Piece, s.board m.fromSq = some p ∧ p.kind = .pawn ∧
        (squareRank m.fromSq + 2 = squareRank m.toSq ∨
          squareRank m.toSq + 2 = squareRank m.fromSq) ∧
        sq = squareOfFR (squareFile m.fromSq)
          ((squareRank m.fromSq + squareRank m.toSq) / 2) := by
  unfold epAfter at h
  by_cases hce : (m.isCastling || m.isEnPassant) = true
  · simp [hce] at h
  · have hcval : m.isCastling = false := by
      cases hc : m.isCastling <;> cases he : m.isEnPassant <;> simp_all
    have hval : m.isEnPassant = false := by
      cases hc : m.isCastling <;> cases he : m.isEnPassant <;> simp_all
    simp only [hce, Bool.false_eq_true, ite_false] at h
    cases hb : s.board m.fromSq with
    | none =>
        simp only [hb] at h
        cases h
    | some p =>
        simp only [hb] at h
        by_cases hp : p.kind = .pawn
        · have hpk : (p.kind == .pawn) = true := by simp [hp]
          simp only [hpk, ite_true] at h
          by_cases hdiff : (squareRank m.fromSq + 2 = squareRank m.toSq ∨
              squareRank m.toSq + 2 = squareRank m.fromSq)
          · simp [hdiff] at h
            have hcoord : coordToSquare (squareFile m.fromSq)
                ((squareRank m.fromSq + squareRank m.toSq) / 2) = some sq := h
            have hf := squareFile_lt m.fromSq
            have hr : (squareRank m.fromSq + squareRank m.toSq) / 2 < 8 := by
              have hr1 := squareRank_lt m.fromSq
              have hr2 := squareRank_lt m.toSq
              omega
            have hsame := coordToSquare_squareOfFR (squareFile m.fromSq)
              ((squareRank m.fromSq + squareRank m.toSq) / 2) hf hr
            rw [hsame] at hcoord
            injection hcoord with heq
            refine ⟨hcval, hval, p, ?_, hp, hdiff, ?_⟩
            · rfl
            exact heq.symm
          · simp [hdiff] at h
        · have hpk : (p.kind == .pawn) = false := by
            cases hk : p.kind <;> simp_all
          simp [hpk] at h


-- ---------------------------------------------------------------------------
-- Saturating history counters and status
-- ---------------------------------------------------------------------------

theorem satSucc16_le (n : Nat) : satSucc16 n ≤ 65535 := by
  unfold satSucc16
  exact Nat.min_le_left _ _

theorem satSucc16_pos (n : Nat) : 1 ≤ satSucc16 n := by
  unfold satSucc16
  exact Nat.le_min.mpr ⟨by decide, by omega⟩

theorem applyMoveUnchecked_history (s : State) (hs : HistoryInv s) (m : ChessMove) :
    HistoryInv (applyMoveUnchecked s m) := by
  unfold HistoryInv at hs ⊢
  constructor
  · rw [applyMoveUnchecked_halfmove]
    by_cases h : ((pieceKind? (s.board m.fromSq) == some .pawn) || m.isCapture) = true
    · simp [h]
    · simp [h]
      exact satSucc16_le _
  · constructor
    · rw [applyMoveUnchecked_fullmove]
      by_cases h : (s.turn == .black) = true
      · simp [h]
        exact satSucc16_le _
      · simp [h]
        exact hs.2.1
    · rw [applyMoveUnchecked_fullmove]
      by_cases h : (s.turn == .black) = true
      · simp [h]
        exact satSucc16_pos _
      · simp [h]
        exact hs.2.2

theorem updateStatus_board (s : State) : (updateStatus s).board = s.board := by
  unfold updateStatus
  rfl

theorem updateStatus_turn (s : State) : (updateStatus s).turn = s.turn := by
  unfold updateStatus
  rfl

theorem updateStatus_castling (s : State) : (updateStatus s).castling = s.castling := by
  unfold updateStatus
  rfl

theorem updateStatus_enPassant (s : State) : (updateStatus s).enPassant = s.enPassant := by
  unfold updateStatus
  rfl

theorem updateStatus_halfmove (s : State) : (updateStatus s).halfmoveClock = s.halfmoveClock := by
  unfold updateStatus
  rfl

theorem updateStatus_fullmove (s : State) : (updateStatus s).fullmoveNumber = s.fullmoveNumber := by
  unfold updateStatus
  rfl

theorem updateStatus_status_eq (s : State) :
    (updateStatus s).status =
      if (legalMoves s).isEmpty then
        (if isInCheck s s.turn then .checkmate else .stalemate)
      else if s.halfmoveClock ≥ 100 then .draw50
      else if isInCheck s s.turn then .check else .inPlay := by
  unfold updateStatus
  rfl

set_option linter.unusedSimpArgs false in
theorem updateStatus_checkmate_iff (s : State) :
    (updateStatus s).status = .checkmate ↔
      (legalMoves s).isEmpty ∧ isInCheck s s.turn = true := by
  unfold updateStatus
  cases hm : (legalMoves s).isEmpty <;>
    by_cases hf : s.halfmoveClock ≥ 100 <;>
      cases hc : isInCheck s s.turn <;>
        simp [hm, hf, hc]

set_option linter.unusedSimpArgs false in
theorem updateStatus_stalemate_iff (s : State) :
    (updateStatus s).status = .stalemate ↔
      (legalMoves s).isEmpty ∧ isInCheck s s.turn = false := by
  unfold updateStatus
  cases hm : (legalMoves s).isEmpty <;>
    by_cases hf : s.halfmoveClock ≥ 100 <;>
      cases hc : isInCheck s s.turn <;>
        simp [hm, hf, hc]

set_option linter.unusedSimpArgs false in
theorem updateStatus_draw50_iff (s : State) :
    (updateStatus s).status = .draw50 ↔
      ¬(legalMoves s).isEmpty ∧ s.halfmoveClock ≥ 100 := by
  unfold updateStatus
  cases hm : (legalMoves s).isEmpty
  · by_cases hf : s.halfmoveClock ≥ 100
    · cases hc : isInCheck s s.turn <;> simp [hm, hf, hc]
    · cases hc : isInCheck s s.turn <;> simp [hm, hf, hc]
  · by_cases hf : s.halfmoveClock ≥ 100 <;>
      (cases hc : isInCheck s s.turn <;> simp [hm, hf, hc])

set_option linter.unusedSimpArgs false in
theorem updateStatus_check_iff (s : State) :
    (updateStatus s).status = .check ↔
      ¬(legalMoves s).isEmpty ∧ ¬(s.halfmoveClock ≥ 100) ∧
        isInCheck s s.turn = true := by
  unfold updateStatus
  cases hm : (legalMoves s).isEmpty
  · by_cases hf : s.halfmoveClock ≥ 100
    · cases hc : isInCheck s s.turn <;> simp [hm, hf, hc]
    · cases hc : isInCheck s s.turn <;> simp [hm, hf, hc]
  · by_cases hf : s.halfmoveClock ≥ 100 <;>
      (cases hc : isInCheck s s.turn <;> simp [hm, hf, hc])

set_option linter.unusedSimpArgs false in
theorem updateStatus_inPlay_iff (s : State) :
    (updateStatus s).status = .inPlay ↔
      ¬(legalMoves s).isEmpty ∧ ¬(s.halfmoveClock ≥ 100) ∧
        isInCheck s s.turn = false := by
  unfold updateStatus
  cases hm : (legalMoves s).isEmpty
  · by_cases hf : s.halfmoveClock ≥ 100
    · cases hc : isInCheck s s.turn <;> simp [hm, hf, hc]
    · cases hc : isInCheck s s.turn <;> simp [hm, hf, hc]
  · by_cases hf : s.halfmoveClock ≥ 100 <;>
      (cases hc : isInCheck s s.turn <;> simp [hm, hf, hc])

-- ---------------------------------------------------------------------------
-- Checked applyMove: rejection, acceptance, and next-state shape
-- ---------------------------------------------------------------------------

theorem applyMove_false_unchanged (s : State) (m : ChessMove)
    (h : (applyMove s m).1 = false) : (applyMove s m).2 = s := by
  unfold applyMove at h ⊢
  by_cases hc : (legalMoves s).any (fun cand => moveMatches cand m) = true
  · simp [hc] at h
  · simp [hc]

theorem applyMove_accepted_iff (s : State) (m : ChessMove) :
    (applyMove s m).1 = true ↔
      ∃ cand ∈ legalMoves s, moveMatches cand m = true := by
  unfold applyMove
  by_cases hc : (legalMoves s).any (fun cand => moveMatches cand m) = true
  · simp only [hc, ite_true, true_iff]
    exact List.any_eq_true.mp hc
  · constructor
    · intro h; simp [hc] at h
    · rintro ⟨cand, hmem, hmatch⟩
      exact absurd (List.any_eq_true.mpr ⟨cand, hmem, hmatch⟩) hc

theorem applyMove_accepted_eq (s : State) (m : ChessMove)
    (h : (applyMove s m).1 = true) :
    (applyMove s m).2 = updateStatus (applyMoveUnchecked s m) := by
  unfold applyMove at h ⊢
  by_cases hc : (legalMoves s).any (fun cand => moveMatches cand m) = true
  · simp [hc]
  · simp [hc] at h

theorem applyMove_accepted_turn (s : State) (m : ChessMove)
    (h : (applyMove s m).1 = true) :
    (applyMove s m).2.turn = s.turn.opponent := by
  rw [applyMove_accepted_eq s m h]
  simp only [updateStatus, applyMoveUnchecked]

theorem legalMoves_eq_nil_iff_no_mem (s : State) :
    (∀ m, m ∉ legalMoves s) ↔ (legalMoves s).isEmpty := by
  constructor
  · intro h
    apply List.isEmpty_iff.mpr
    cases hm : legalMoves s with
    | nil => rfl
    | cons x xs =>
        exfalso
        exact h x (by simp [hm])
  · intro h m hm
    have hnil : legalMoves s = [] := List.isEmpty_iff.mp h
    have hlen : (legalMoves s).length = 0 := List.length_eq_zero_iff.mpr hnil
    have hpos : 0 < (legalMoves s).length := List.length_pos_of_mem hm
    omega


-- ---------------------------------------------------------------------------
-- Opponent king safety and non-capture
-- ---------------------------------------------------------------------------

theorem StateInv.opponent_king_not_attacked (s : State) (hs : StateInv s)
    (k : Square) (hk : IsKingAt s.board s.turn.opponent k) :
    isSquareAttacked s.board k s.turn = false := by
  have hnot := hs.opponentNotInCheck
  cases ht : s.turn with
  | white =>
      have hk' : IsKingAt s.board .black k := by simpa [ht, Color.opponent] using hk
      have hu := hs.blackKing
      have huniq : ∀ k', IsKingAt s.board .black k' → k' = k := by
        intro k' hk''
        have h1 := hu.choose_spec.2 k' hk''
        have h2 := hu.choose_spec.2 k hk'
        exact h1.trans h2.symm
      have hfind := findKing_eq_some_of_unique s.board .black k hk' huniq
      unfold isInCheck at hnot
      simp only [ht, Color.opponent] at hnot
      rw [hfind] at hnot
      simpa using hnot
  | black =>
      have hk' : IsKingAt s.board .white k := by simpa [ht, Color.opponent] using hk
      have hu := hs.whiteKing
      have huniq : ∀ k', IsKingAt s.board .white k' → k' = k := by
        intro k' hk''
        have h1 := hu.choose_spec.2 k' hk''
        have h2 := hu.choose_spec.2 k hk'
        exact h1.trans h2.symm
      have hfind := findKing_eq_some_of_unique s.board .white k hk' huniq
      unfold isInCheck at hnot
      simp only [ht, Color.opponent] at hnot
      rw [hfind] at hnot
      simpa using hnot

theorem legalMoves_not_capture_opponent_king (s : State) (hs : StateInv s)
    (m : ChessMove) (hm : m ∈ legalMoves s) :
    s.board m.toSq ≠ some ⟨s.turn.opponent, .king⟩ := by
  intro hking
  have hpseudo : m ∈ pseudoMoves s := ((mem_legalMoves_iff s m).mp hm).1
  have hraw : m ∈ pseudoMovesRaw s := mem_pseudoMoves_mem_raw s m hpseudo
  have htarget : ∃ q : Piece, s.board m.toSq = some q ∧ q.color = s.turn.opponent :=
    ⟨⟨s.turn.opponent, .king⟩, hking, rfl⟩
  have hatt := pseudoMove_target_opponent_attacked s m hraw htarget
  have hk : IsKingAt s.board s.turn.opponent m.toSq := hking
  have hnot := hs.opponent_king_not_attacked s m.toSq hk
  rw [hatt] at hnot
  cases hnot

theorem legalMoves_not_capture_king_square (s : State) (hs : StateInv s)
    (m : ChessMove) (hm : m ∈ legalMoves s) (c : Color)
    (hu : UniqueKing s.board c) :
    s.board m.toSq ≠ some ⟨c, .king⟩ ∨ c = s.turn := by
  by_cases hc : c = s.turn
  · exact Or.inr hc
  · left
    intro hk
    -- target king is opponent of side to move
    have hcopp : c = s.turn.opponent := by
      cases ht : s.turn <;> cases hc2 : c <;> simp_all [Color.opponent]
    subst hcopp
    exact legalMoves_not_capture_opponent_king s hs m hm hk


-- ---------------------------------------------------------------------------
-- Legal-move branch facts
-- ---------------------------------------------------------------------------

theorem legalMoves_source_branch (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    ∃ p : Piece, s.board m.fromSq = some p ∧ p.color = s.turn ∧
      match p.kind with
      | .pawn => m ∈ pawnMoves s m.fromSq
      | .knight => m ∈ knightMoves s m.fromSq
      | .bishop => m ∈ sliderMoves s m.fromSq .bishop
      | .rook => m ∈ sliderMoves s m.fromSq .rook
      | .queen => m ∈ sliderMoves s m.fromSq .queen
      | .king => m ∈ kingMoves s m.fromSq := by
  obtain ⟨p, hbp, hpc⟩ := legalMoves_source s m hm
  have hpseudo : m ∈ pseudoMoves s := ((mem_legalMoves_iff s m).mp hm).1
  have hraw : m ∈ pseudoMovesRaw s := mem_pseudoMoves_mem_raw s m hpseudo
  rcases (mem_pseudoMovesRaw_iff s m).mp hraw with ⟨sq, _, hmoves⟩
  have hfrom := movesAtSquare_from s sq m hmoves
  have hbpSq : s.board sq = some p := by
    rw [← hfrom]
    exact hbp
  have hpm := movesAtSquare_piece_mem s sq p m hbpSq hmoves
  have hpc' : p.color = s.turn := hpm.1
  refine ⟨p, ?_, hpc', ?_⟩
  · rw [hfrom]
    exact hbpSq
  · rw [hfrom]
    exact hpm.2

theorem legalMoves_target_props (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) (hep : m.isEnPassant = false) :
    (m.isCapture = false → s.board m.toSq = none) ∧
    (m.isCapture = true →
      ∃ tp : Piece, s.board m.toSq = some tp ∧ tp.color = s.turn.opponent) := by
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  constructor
  · intro hcap
    cases hk : p.kind with
    | pawn =>
        have hm' : m ∈ pawnMoves s m.fromSq := by simpa [hk] using hmem
        exact pawnMoves_noncapture_target_none s m.fromSq m hm' hcap
    | knight =>
        have hm' : m ∈ knightMoves s m.fromSq := by simpa [hk] using hmem
        exact ((knightMoves_forall s m.fromSq m hm').2.2.2.2.2) hcap
    | bishop =>
        have hm' : m ∈ sliderMoves s m.fromSq .bishop := by simpa [hk] using hmem
        exact ((sliderMoves_forall s m.fromSq .bishop m hm').2.2.2.2.2) hcap
    | rook =>
        have hm' : m ∈ sliderMoves s m.fromSq .rook := by simpa [hk] using hmem
        exact ((sliderMoves_forall s m.fromSq .rook m hm').2.2.2.2.2) hcap
    | queen =>
        have hm' : m ∈ sliderMoves s m.fromSq .queen := by simpa [hk] using hmem
        exact ((sliderMoves_forall s m.fromSq .queen m hm').2.2.2.2.2) hcap
    | king =>
        have hm' : m ∈ kingMoves s m.fromSq := by simpa [hk] using hmem
        exact (kingMoves_targets s m.fromSq m hm').2 hcap
  · intro hcap
    cases hk : p.kind with
    | pawn =>
        have hm' : m ∈ pawnMoves s m.fromSq := by simpa [hk] using hmem
        exact pawnMoves_capture_target s m.fromSq m hm' hcap hep
    | knight =>
        have hm' : m ∈ knightMoves s m.fromSq := by simpa [hk] using hmem
        exact ((knightMoves_forall s m.fromSq m hm').2.2.2.2.1) hcap
    | bishop =>
        have hm' : m ∈ sliderMoves s m.fromSq .bishop := by simpa [hk] using hmem
        exact ((sliderMoves_forall s m.fromSq .bishop m hm').2.2.2.2.1) hcap
    | rook =>
        have hm' : m ∈ sliderMoves s m.fromSq .rook := by simpa [hk] using hmem
        exact ((sliderMoves_forall s m.fromSq .rook m hm').2.2.2.2.1) hcap
    | queen =>
        have hm' : m ∈ sliderMoves s m.fromSq .queen := by simpa [hk] using hmem
        exact ((sliderMoves_forall s m.fromSq .queen m hm').2.2.2.2.1) hcap
    | king =>
        have hm' : m ∈ kingMoves s m.fromSq := by simpa [hk] using hmem
        exact (kingMoves_targets s m.fromSq m hm').1 hcap

theorem legalMoves_pawn_ep_target (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) (hep : m.isEnPassant = true) :
    m.isCastling = false ∧ m.promo = none ∧ m.isCapture = true ∧
      s.enPassant = some m.toSq := by
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  have hk : p.kind = .pawn := by
    cases hpk : p.kind with
    | pawn => rfl
    | knight =>
        have hm' : m ∈ knightMoves s m.fromSq := by simpa [hpk] using hmem
        have h := (knightMoves_forall s m.fromSq m hm').2.2.1
        rw [h] at hep; cases hep
    | bishop =>
        have hm' : m ∈ sliderMoves s m.fromSq .bishop := by simpa [hpk] using hmem
        have h := (sliderMoves_forall s m.fromSq .bishop m hm').2.2.1
        rw [h] at hep; cases hep
    | rook =>
        have hm' : m ∈ sliderMoves s m.fromSq .rook := by simpa [hpk] using hmem
        have h := (sliderMoves_forall s m.fromSq .rook m hm').2.2.1
        rw [h] at hep; cases hep
    | queen =>
        have hm' : m ∈ sliderMoves s m.fromSq .queen := by simpa [hpk] using hmem
        have h := (sliderMoves_forall s m.fromSq .queen m hm').2.2.1
        rw [h] at hep; cases hep
    | king =>
        have hm' : m ∈ kingMoves s m.fromSq := by simpa [hpk] using hmem
        have h := (kingMoves_flags s m.fromSq m hm').2
        rw [h] at hep; cases hep
  have hm' : m ∈ pawnMoves s m.fromSq := by simpa [hk] using hmem
  have hflags := pawnMoves_forall_flags s m.fromSq m hm'
  have hepProps := hflags.2 hep
  exact ⟨hflags.1, hepProps.1, hepProps.2.1, hepProps.2.2⟩


-- ---------------------------------------------------------------------------
-- Branch-specific board evaluation
-- ---------------------------------------------------------------------------

theorem applyMoveUnchecked_normal_board (s : State) (m : ChessMove)
    (hc : m.isCastling = false) (he : m.isEnPassant = false) (sq : Square) :
    (applyMoveUnchecked s m).board sq =
      if sq = m.toSq then
        (match m.promo with
         | some k => some ⟨s.turn, k⟩
         | none => s.board m.fromSq)
      else if sq = m.fromSq then none
      else s.board sq := by
  rw [applyMoveUnchecked_board_of_normal s m hc he]
  dsimp only
  cases hp : m.promo with
  | some k =>
      by_cases hto : sq = m.toSq <;> by_cases hfrom : sq = m.fromSq <;>
        simp [Board.set, hto, hfrom]
  | none =>
      by_cases hto : sq = m.toSq <;> by_cases hfrom : sq = m.fromSq <;>
        simp [Board.set, hto, hfrom]

theorem applyMoveUnchecked_board_of_enPassant' (s : State) (m : ChessMove)
    (hc : m.isCastling = false) (he : m.isEnPassant = true) :
    (applyMoveUnchecked s m).board =
      let pieceOpt := s.board m.fromSq
      let b0 := Board.set s.board m.fromSq none
      let b1 := Board.set b0 m.toSq pieceOpt
      match epCapturedSquare s.turn m.toSq with
      | some c => Board.set b1 c none
      | none => b1 := by
  rw [applyMoveUnchecked_board_of_enPassant s m hc he]
  dsimp only [epCapturedSquare]

theorem applyMoveUnchecked_enPassant_board (s : State) (m : ChessMove)
    (hc : m.isCastling = false) (he : m.isEnPassant = true) (sq : Square) :
    (applyMoveUnchecked s m).board sq =
      match epCapturedSquare s.turn m.toSq with
      | some c =>
          if sq = c then none
          else if sq = m.toSq then s.board m.fromSq
          else if sq = m.fromSq then none
          else s.board sq
      | none =>
          if sq = m.toSq then s.board m.fromSq
          else if sq = m.fromSq then none
          else s.board sq := by
  rw [applyMoveUnchecked_board_of_enPassant' s m hc he]
  dsimp only
  cases hcap : epCapturedSquare s.turn m.toSq with
  | none =>
      by_cases hto : sq = m.toSq <;> by_cases hfrom : sq = m.fromSq <;>
        simp [Board.set, hto, hfrom]
  | some c =>
      by_cases hct : sq = c <;> by_cases hto : sq = m.toSq <;>
        by_cases hfrom : sq = m.fromSq <;> simp [Board.set, hct, hto, hfrom]


theorem epCapturedSquare_white (sq : Square) :
    epCapturedSquare .white sq =
      intCoordToSquare (Int.ofNat (squareFile sq)) (Int.ofNat (squareRank sq) - 1) := by
  unfold epCapturedSquare
  rfl

theorem epCapturedSquare_black (sq : Square) :
    epCapturedSquare .black sq =
      intCoordToSquare (Int.ofNat (squareFile sq)) (Int.ofNat (squareRank sq) + 1) := by
  unfold epCapturedSquare
  simp

theorem legal_ep_facts (s : State) (m : ChessMove) (sq : Square)
    (_hs : StateInv s) (hm : m ∈ legalMoves s)
    (hepSome : epAfter s m = some sq) :
    m.isCastling = false ∧ m.isEnPassant = false ∧ m.promo = none ∧
    ∃ p : Piece, s.board m.fromSq = some p ∧ p.color = s.turn ∧ p.kind = .pawn ∧
      s.board sq = none ∧
      epCapturedSquare s.turn.opponent sq = some m.toSq ∧
      (applyMoveUnchecked s m).board sq = none ∧
      (applyMoveUnchecked s m).board m.toSq = some p := by
  have hepProps := epAfter_some_props hepSome
  obtain ⟨hc, hepFalse, p0, hp0, hk0, hdiffRanks, hsqDef⟩ := hepProps
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  have hpp : p0 = p := by
    rw [hp0] at hbp
    exact Option.some.inj hbp
  have hk : p.kind = .pawn := by
    rw [← hpp]
    exact hk0
  have hpmem : m ∈ pawnMoves s m.fromSq := by
    rw [hk] at hmem
    exact hmem
  have hdblAll := pawnMoves_double_props s m.fromSq m hpmem hdiffRanks
  obtain ⟨hfromSelf, hpromo, hcapFalse, hepFlagFalse, hstartRank,
    fwdSq, dblSq, hfwdCoord, hdblCoord, htoDbl, hbFwd, hbDbl,
    hfileFwd, hrankFwd⟩ := hdblAll
  have hstart : squareRank m.fromSq = (if (s.turn == .white) then 1 else 6) :=
    hstartRank
  have havgLt : (squareRank m.fromSq + squareRank m.toSq) / 2 < 8 := by
    have h1 := squareRank_lt m.fromSq
    have h2 := squareRank_lt m.toSq
    omega
  have hfileSq : squareFile sq = squareFile m.fromSq := by
    rw [hsqDef]
    exact squareFile_squareOfFR _ _ (squareFile_lt m.fromSq)
  have hrankSq : squareRank sq =
      (squareRank m.fromSq + squareRank m.toSq) / 2 := by
    rw [hsqDef]
    exact squareRank_squareOfFR _ _ havgLt
  have hsqFwd : sq = fwdSq := by
    apply square_eq_of_file_rank
    · rw [hfileSq, hfileFwd]
    · rw [hrankSq, hrankFwd, htoDbl]
  have hsqEmpty : s.board sq = none := by
    rw [hsqFwd]
    exact hbFwd
  have hrankTo : squareRank m.toSq = squareRank dblSq := by rw [htoDbl]
  have hcoordsDbl := intCoordToSquare_eq_file_rank hdblCoord
  have htoBe : squareRank m.toSq = if (s.turn == .white) then squareRank m.fromSq + 2
      else squareRank m.fromSq - 2 := by
    rw [hrankTo]
    cases ht : s.turn <;> simp [ht] at hcoordsDbl ⊢ <;> omega
  have hfileTo : squareFile m.toSq = squareFile m.fromSq := by
    rw [htoDbl]
    cases ht : s.turn <;> simp [ht] at hcoordsDbl ⊢ <;> omega
  have hnotTo : sq ≠ m.toSq := by
    intro hEq
    have hr1 : squareRank sq = squareRank m.toSq := by rw [hEq]
    rw [hrankSq] at hr1
    rcases hdiffRanks with h | h <;> omega
  have hnotFrom : sq ≠ m.fromSq := by
    intro hEq
    have hr1 : squareRank sq = squareRank m.fromSq := by rw [hEq]
    rw [hrankSq] at hr1
    rcases hdiffRanks with h | h <;> omega
  have hnextSq : (applyMoveUnchecked s m).board sq = none := by
    rw [applyMoveUnchecked_normal_board s m hc hepFalse sq]
    simp [hnotTo, hnotFrom, hsqEmpty]
  have hnextTo : (applyMoveUnchecked s m).board m.toSq = some p := by
    rw [applyMoveUnchecked_normal_board s m hc hepFalse m.toSq]
    simp [hpromo, hbp]
  have hcapCoord : epCapturedSquare s.turn.opponent sq = some m.toSq := by
    cases ht : s.turn with
    | white =>
        change epCapturedSquare .black sq = some m.toSq
        rw [epCapturedSquare_black]
        have hdblW : intCoordToSquare (Int.ofNat (squareFile m.fromSq))
            (Int.ofNat (squareRank m.fromSq) + 2) = some dblSq := by
          simpa [ht] using hdblCoord
        have hcoordEqFile : Int.ofNat (squareFile sq) =
            Int.ofNat (squareFile m.fromSq) := by rw [hfileSq]
        have hrankFrom : squareRank m.fromSq = 1 := by simpa [ht] using hstart
        have hrankTo3 : squareRank m.toSq = 3 := by
          have h := htoBe
          simpa [ht, hrankFrom] using h
        have hrankSq2 : squareRank sq = 2 := by
          rw [hrankSq, hrankFrom, hrankTo3]
        have hcoordRank : Int.ofNat (squareRank sq) + 1 =
            Int.ofNat (squareRank m.fromSq) + 2 := by
          rw [hrankSq2, hrankFrom]
          decide
        rw [hcoordEqFile, hcoordRank, htoDbl]
        exact hdblW
    | black =>
        change epCapturedSquare .white sq = some m.toSq
        rw [epCapturedSquare_white]
        have hdblB : intCoordToSquare (Int.ofNat (squareFile m.fromSq))
            (Int.ofNat (squareRank m.fromSq) - 2) = some dblSq := by
          simpa [ht] using hdblCoord
        have hcoordEqFile : Int.ofNat (squareFile sq) =
            Int.ofNat (squareFile m.fromSq) := by rw [hfileSq]
        have hrankFrom : squareRank m.fromSq = 6 := by simpa [ht] using hstart
        have hrankTo4 : squareRank m.toSq = 4 := by
          have h := htoBe
          simpa [ht, hrankFrom] using h
        have hrankSq5 : squareRank sq = 5 := by
          rw [hrankSq, hrankFrom, hrankTo4]
        have hcoordRank : Int.ofNat (squareRank sq) - 1 =
            Int.ofNat (squareRank m.fromSq) - 2 := by
          rw [hrankSq5, hrankFrom]
          decide
        rw [hcoordEqFile, hcoordRank, htoDbl]
        exact hdblB
  exact ⟨hc, hepFlagFalse, hpromo, p, hbp, hpc, hk, hsqEmpty,
    hcapCoord, hnextSq, hnextTo⟩


-- ---------------------------------------------------------------------------
-- Unique-king board update lemmas
-- ---------------------------------------------------------------------------

theorem uniqueKing_set_same_king {b : Board} {c : Color}
    {k sq : Square} {v : Option Piece}
    (hk : IsKingAt b c k) (huniq : ∀ k', IsKingAt b c k' → k' = k)
    (hsq : sq = k)
    (hv : ∃ q : Piece, v = some q ∧ q.color = c ∧ q.kind = .king) :
    UniqueKing (Board.set b sq v) c := by
  rcases hv with ⟨q, hvq, hqc, hqk⟩
  refine ⟨sq, ?_, ?_⟩
  · unfold IsKingAt
    rw [hsq, Board.set_same]
    cases q with
    | mk qc qk =>
        simp only at hqc hqk
        subst hqc; subst hqk
        exact hvq
  · intro k' hk'
    unfold IsKingAt at hk'
    by_cases h : k' = sq
    · exact h
    · have hother : k' ≠ sq := h
      simp only [Board.set, ite_eq_right hother] at hk'
      have hold := huniq k' hk'
      rw [← hsq] at hold
      exact absurd hold h

theorem uniqueKing_set_other_no_king {b : Board} {c : Color}
    {k sq : Square} {v : Option Piece}
    (hk : IsKingAt b c k) (huniq : ∀ k', IsKingAt b c k' → k' = k)
    (hneq : sq ≠ k)
    (hv : ∀ q : Piece, v = some q → q.color = c → q.kind = .king → False) :
    UniqueKing (Board.set b sq v) c := by
  have hkneq : k ≠ sq := fun h => hneq h.symm
  refine ⟨k, ?_, ?_⟩
  · unfold IsKingAt
    simp only [Board.set]
    rw [ite_eq_right hkneq]
    exact hk
  · intro k' hk'
    unfold IsKingAt at hk'
    by_cases h : k' = sq
    · subst h
      simp only [Board.set, ite_true] at hk'
      exact False.elim (hv ⟨c, .king⟩ hk' rfl rfl)
    · simp only [Board.set, ite_eq_right h] at hk'
      exact huniq k' hk'

theorem UniqueKing.parts {b : Board} {c : Color} (hu : UniqueKing b c) :
    ∃ k, IsKingAt b c k ∧ ∀ k', IsKingAt b c k' → k' = k := by
  unfold UniqueKing at hu
  exact hu


theorem legalMoves_kingMem_of_castling (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) (hc : m.isCastling = true) :
    m ∈ kingMoves s m.fromSq := by
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  cases hpk : p.kind with
  | king =>
      simpa [hpk] using hmem
  | pawn =>
      have h' : m ∈ pawnMoves s m.fromSq := by simpa [hpk] using hmem
      have hfalse := (pawnMoves_forall_flags s m.fromSq m h').1
      rw [hfalse] at hc
      cases hc
  | knight =>
      have h' : m ∈ knightMoves s m.fromSq := by simpa [hpk] using hmem
      have hfalse := (knightMoves_forall s m.fromSq m h').2.1
      rw [hfalse] at hc
      cases hc
  | bishop =>
      have h' : m ∈ sliderMoves s m.fromSq .bishop := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .bishop m h').2.1
      rw [hfalse] at hc
      cases hc
  | rook =>
      have h' : m ∈ sliderMoves s m.fromSq .rook := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .rook m h').2.1
      rw [hfalse] at hc
      cases hc
  | queen =>
      have h' : m ∈ sliderMoves s m.fromSq .queen := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .queen m h').2.1
      rw [hfalse] at hc
      cases hc

theorem legalMoves_castling_cases (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) (hc : m.isCastling = true) :
    (s.turn = .white ∧ m.fromSq.val = 4 ∧ m.fromSq = 4 ∧ m.toSq = 6 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.whiteKingside = true ∧ s.board 5 = none ∧ s.board 6 = none ∧
      isColoredKind (s.board 7) .white .rook = true ∧
      isSquareAttacked s.board 4 .black = false ∧
      isSquareAttacked s.board 5 .black = false ∧
      isSquareAttacked s.board 6 .black = false) ∨
    (s.turn = .white ∧ m.fromSq.val = 4 ∧ m.fromSq = 4 ∧ m.toSq = 2 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.whiteQueenside = true ∧ s.board 1 = none ∧
      s.board 2 = none ∧ s.board 3 = none ∧
      isColoredKind (s.board 0) .white .rook = true ∧
      isSquareAttacked s.board 4 .black = false ∧
      isSquareAttacked s.board 3 .black = false ∧
      isSquareAttacked s.board 2 .black = false) ∨
    (s.turn = .black ∧ m.fromSq.val = 60 ∧ m.fromSq = 60 ∧ m.toSq = 62 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.blackKingside = true ∧ s.board 61 = none ∧ s.board 62 = none ∧
      isColoredKind (s.board 63) .black .rook = true ∧
      isSquareAttacked s.board 60 .white = false ∧
      isSquareAttacked s.board 61 .white = false ∧
      isSquareAttacked s.board 62 .white = false) ∨
    (s.turn = .black ∧ m.fromSq.val = 60 ∧ m.fromSq = 60 ∧ m.toSq = 58 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.blackQueenside = true ∧ s.board 57 = none ∧
      s.board 58 = none ∧ s.board 59 = none ∧
      isColoredKind (s.board 56) .black .rook = true ∧
      isSquareAttacked s.board 60 .white = false ∧
      isSquareAttacked s.board 59 .white = false ∧
      isSquareAttacked s.board 58 .white = false) := by
  have hmk := legalMoves_kingMem_of_castling s m hm hc
  simpa using kingMoves_castling_cases s m.fromSq m hmk hc

theorem legalMoves_target_not_king (s : State) (hs : StateInv s)
    (m : ChessMove) (hm : m ∈ legalMoves s) (c : Color) :
    s.board m.toSq ≠ some ⟨c, .king⟩ := by
  intro hk
  by_cases hcopp : c = s.turn.opponent
  · subst hcopp
    exact legalMoves_not_capture_opponent_king s hs m hm hk
  · have hcs : c = s.turn := by
      cases ht : s.turn <;> cases hc : c <;> simp_all [Color.opponent]
    subst hcs
    by_cases hcast : m.isCastling = true
    · have hmk := legalMoves_kingMem_of_castling s m hm hcast
      have htargets := kingMoves_targets s m.fromSq m hmk
      cases hcap : m.isCapture
      · have hnone := htargets.2 hcap
        rw [hnone] at hk
        cases hk
      · obtain ⟨tp, hbp, hcolor⟩ := htargets.1 hcap
        rw [hbp] at hk
        injection hk with hp
        rw [hp] at hcolor
        exact Color.opponent_ne s.turn hcolor.symm
    · have hcastFalse : m.isCastling = false := by
        cases h : m.isCastling
        · rfl
        · exact absurd h hcast
      by_cases hep : m.isEnPassant = true
      · have hf := legalMoves_pawn_ep_target s m hm hep
        have hmem : s.enPassant = some m.toSq := hf.2.2.2
        have hempty := hs.enPassantEmpty m.toSq hmem
        rw [hempty] at hk
        cases hk
      · have hepFalse : m.isEnPassant = false := by
          cases h : m.isEnPassant
          · rfl
          · exact absurd h hep
        have htargets := legalMoves_target_props s m hm hepFalse
        cases hcap : m.isCapture
        · have hnone := htargets.1 hcap
          rw [hnone] at hk
          cases hk
        · obtain ⟨tp, hbp, hcolor⟩ := htargets.2 hcap
          rw [hbp] at hk
          injection hk with hp
          rw [hp] at hcolor
          exact Color.opponent_ne s.turn hcolor.symm


theorem legalMoves_promo_mem (s : State) (m : ChessMove) (hm : m ∈ legalMoves s)
    {k : PieceKind} (hp : m.promo = some k) : k ∈ promoKinds := by
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  cases hpk : p.kind with
  | pawn =>
      have hm' : m ∈ pawnMoves s m.fromSq := by simpa [hpk] using hmem
      exact (pawnMoves_forall_promo s m.fromSq m hm' k) hp
  | knight =>
      have hm' : m ∈ knightMoves s m.fromSq := by simpa [hpk] using hmem
      have hnone := (knightMoves_forall s m.fromSq m hm').2.2.2.1
      rw [hnone] at hp; cases hp
  | bishop =>
      have hm' : m ∈ sliderMoves s m.fromSq .bishop := by simpa [hpk] using hmem
      have hnone := (sliderMoves_forall s m.fromSq .bishop m hm').2.2.2.1
      rw [hnone] at hp; cases hp
  | rook =>
      have hm' : m ∈ sliderMoves s m.fromSq .rook := by simpa [hpk] using hmem
      have hnone := (sliderMoves_forall s m.fromSq .rook m hm').2.2.2.1
      rw [hnone] at hp; cases hp
  | queen =>
      have hm' : m ∈ sliderMoves s m.fromSq .queen := by simpa [hpk] using hmem
      have hnone := (sliderMoves_forall s m.fromSq .queen m hm').2.2.2.1
      rw [hnone] at hp; cases hp
  | king =>
      have hm' : m ∈ kingMoves s m.fromSq := by simpa [hpk] using hmem
      have hnone := (kingMoves_flags s m.fromSq m hm').1
      rw [hnone] at hp; cases hp

theorem promoKinds_not_king {k : PieceKind} (hk : k ∈ promoKinds) : k ≠ .king := by
  simp only [promoKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> decide

theorem legalMoves_castling_source_king (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) (hc : m.isCastling = true) :
    ∃ p : Piece, s.board m.fromSq = some p ∧ p.color = s.turn ∧ p.kind = .king := by
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  cases hpk : p.kind with
  | king => exact ⟨p, hbp, hpc, hpk⟩
  | pawn =>
      have h' : m ∈ pawnMoves s m.fromSq := by simpa [hpk] using hmem
      have hfalse := (pawnMoves_forall_flags s m.fromSq m h').1
      rw [hfalse] at hc; cases hc
  | knight =>
      have h' : m ∈ knightMoves s m.fromSq := by simpa [hpk] using hmem
      have hfalse := (knightMoves_forall s m.fromSq m h').2.1
      rw [hfalse] at hc; cases hc
  | bishop =>
      have h' : m ∈ sliderMoves s m.fromSq .bishop := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .bishop m h').2.1
      rw [hfalse] at hc; cases hc
  | rook =>
      have h' : m ∈ sliderMoves s m.fromSq .rook := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .rook m h').2.1
      rw [hfalse] at hc; cases hc
  | queen =>
      have h' : m ∈ sliderMoves s m.fromSq .queen := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .queen m h').2.1
      rw [hfalse] at hc; cases hc

theorem legalMoves_ep_source_pawn (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) (hep : m.isEnPassant = true) :
    ∃ p : Piece, s.board m.fromSq = some p ∧ p.color = s.turn ∧ p.kind = .pawn := by
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  cases hpk : p.kind with
  | pawn => exact ⟨p, hbp, hpc, hpk⟩
  | knight =>
      have h' : m ∈ knightMoves s m.fromSq := by simpa [hpk] using hmem
      have hfalse := (knightMoves_forall s m.fromSq m h').2.2.1
      rw [hfalse] at hep; cases hep
  | bishop =>
      have h' : m ∈ sliderMoves s m.fromSq .bishop := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .bishop m h').2.2.1
      rw [hfalse] at hep; cases hep
  | rook =>
      have h' : m ∈ sliderMoves s m.fromSq .rook := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .rook m h').2.2.1
      rw [hfalse] at hep; cases hep
  | queen =>
      have h' : m ∈ sliderMoves s m.fromSq .queen := by simpa [hpk] using hmem
      have hfalse := (sliderMoves_forall s m.fromSq .queen m h').2.2.1
      rw [hfalse] at hep; cases hep
  | king =>
      have h' : m ∈ kingMoves s m.fromSq := by simpa [hpk] using hmem
      have hfalse := (kingMoves_flags s m.fromSq m h').2
      rw [hfalse] at hep; cases hep


theorem castling_board_WK (s : State) (m : ChessMove)
    (hc : m.isCastling = true) (hto : m.toSq.val = 6) :
    (applyMoveUnchecked s m).board =
      Board.set (Board.set (Board.set (Board.set s.board m.fromSq none)
        m.toSq (s.board m.fromSq)) (7 : Square) none)
        (5 : Square) (some ⟨.white, .rook⟩) := by
  rw [applyMoveUnchecked_board_of_castling s m hc]
  dsimp only
  simp [hto]

theorem castling_board_WQ (s : State) (m : ChessMove)
    (hc : m.isCastling = true) (hto : m.toSq.val = 2) :
    (applyMoveUnchecked s m).board =
      Board.set (Board.set (Board.set (Board.set s.board m.fromSq none)
        m.toSq (s.board m.fromSq)) (0 : Square) none)
        (3 : Square) (some ⟨.white, .rook⟩) := by
  rw [applyMoveUnchecked_board_of_castling s m hc]
  dsimp only
  simp [hto]

theorem castling_board_BK (s : State) (m : ChessMove)
    (hc : m.isCastling = true) (hto : m.toSq.val = 62) :
    (applyMoveUnchecked s m).board =
      Board.set (Board.set (Board.set (Board.set s.board m.fromSq none)
        m.toSq (s.board m.fromSq)) (63 : Square) none)
        (61 : Square) (some ⟨.black, .rook⟩) := by
  rw [applyMoveUnchecked_board_of_castling s m hc]
  dsimp only
  simp [hto]

theorem castling_board_BQ (s : State) (m : ChessMove)
    (hc : m.isCastling = true) (hto : m.toSq.val = 58) :
    (applyMoveUnchecked s m).board =
      Board.set (Board.set (Board.set (Board.set s.board m.fromSq none)
        m.toSq (s.board m.fromSq)) (56 : Square) none)
        (59 : Square) (some ⟨.black, .rook⟩) := by
  rw [applyMoveUnchecked_board_of_castling s m hc]
  dsimp only
  simp [hto]


theorem uniqueKing_preserved_normal {s : State} {m : ChessMove} {c : Color}
    (hu : UniqueKing s.board c)
    (hc : m.isCastling = false) (he : m.isEnPassant = false)
    (hfromBoard : ∃ p : Piece, s.board m.fromSq = some p)
    (hsrcNotKing : ∀ p : Piece, s.board m.fromSq = some p →
      p.kind = .king → p.color = c → False)
    (htoNotKing : s.board m.toSq ≠ some ⟨c, .king⟩)
    (hpromoNoKing : ∀ k : PieceKind, m.promo = some k → k ≠ .king) :
    UniqueKing (applyMoveUnchecked s m).board c := by
  obtain ⟨k, hk, huniq⟩ := UniqueKing.parts hu
  have hfromNe : m.fromSq ≠ k := by
    intro hEq
    rcases hfromBoard with ⟨p, hp⟩
    have hsame : some p = some (⟨c, .king⟩ : Piece) := by
      calc
        some p = s.board m.fromSq := hp.symm
        _ = s.board k := by rw [hEq]
        _ = some ⟨c, .king⟩ := hk
    have hpEq : p = ⟨c, .king⟩ := Option.some.inj hsame
    exact hsrcNotKing p hp (by rw [hpEq]) (by rw [hpEq])
  have htoNe : m.toSq ≠ k := by
    intro hEq
    exact htoNotKing (by rw [hEq]; exact hk)
  refine ⟨k, ?_, ?_⟩
  · unfold IsKingAt
    rw [applyMoveUnchecked_normal_board s m hc he k]
    have h1 : k ≠ m.toSq := fun h => htoNe h.symm
    have h2 : k ≠ m.fromSq := fun h => hfromNe h.symm
    simp [h1, h2]
    simpa [IsKingAt] using hk
  · intro k' hk'
    unfold IsKingAt at hk'
    rw [applyMoveUnchecked_normal_board s m hc he k'] at hk'
    by_cases hto : k' = m.toSq
    · subst hto
      simp only [ite_true] at hk'
      cases hp : m.promo with
      | some pk =>
          simp only [hp] at hk'
          injection hk' with hpk
          have hkind : pk = .king := by
            have := congrArg Piece.kind hpk
            simpa using this
          exact absurd hkind (hpromoNoKing pk hp)
      | none =>
          simp only [hp] at hk'
          rcases hfromBoard with ⟨p, hbp⟩
          rw [hbp] at hk'
          injection hk' with hpk
          have hpkcolor : p.color = c := by rw [hpk]
          have hpkkind : p.kind = .king := by rw [hpk]
          exact False.elim (hsrcNotKing p hbp hpkkind hpkcolor)
    · by_cases hfrom : k' = m.fromSq
      · subst hfrom
        simp only [ite_eq_right hto, ite_true] at hk'
        cases hk'
      · simp only [ite_eq_right hto, ite_eq_right hfrom] at hk'
        exact huniq k' hk'


theorem uniqueKing_preserved_ep {s : State} {m : ChessMove} {c : Color}
    (hu : UniqueKing s.board c)
    (hc : m.isCastling = false) (he : m.isEnPassant = true)
    (hfromBoard : ∃ p : Piece, s.board m.fromSq = some p)
    (hsrcNotKing : ∀ p : Piece, s.board m.fromSq = some p →
      p.kind = .king → p.color = c → False)
    (htoNone : s.board m.toSq = none)
    (capSq : Square) (hcap : epCapturedSquare s.turn m.toSq = some capSq)
    (hcapNotKing : s.board capSq ≠ some ⟨c, .king⟩) :
    UniqueKing (applyMoveUnchecked s m).board c := by
  obtain ⟨k, hk, huniq⟩ := UniqueKing.parts hu
  unfold IsKingAt at hk
  have hfromNe : m.fromSq ≠ k := by
    intro hEq
    rcases hfromBoard with ⟨p, hp⟩
    have hsame : some p = some (⟨c, .king⟩ : Piece) := by
      calc
        some p = s.board m.fromSq := hp.symm
        _ = s.board k := by rw [hEq]
        _ = some ⟨c, .king⟩ := hk
    have hpEq : p = ⟨c, .king⟩ := Option.some.inj hsame
    exact hsrcNotKing p hp (by rw [hpEq]) (by rw [hpEq])
  have htoNe : m.toSq ≠ k := by
    intro hEq
    rw [hEq] at htoNone
    rw [htoNone] at hk
    cases hk
  have hcapNe : capSq ≠ k := by
    intro hEq
    apply hcapNotKing
    rw [hEq]
    exact hk
  refine ⟨k, ?_, ?_⟩
  · unfold IsKingAt
    rw [applyMoveUnchecked_enPassant_board s m hc he k, hcap]
    have h1 : k ≠ capSq := fun h => hcapNe h.symm
    have h2 : k ≠ m.toSq := fun h => htoNe h.symm
    have h3 : k ≠ m.fromSq := fun h => hfromNe h.symm
    simp [h1, h2, h3, hk]
  · intro k' hk'
    unfold IsKingAt at hk'
    rw [applyMoveUnchecked_enPassant_board s m hc he k', hcap] at hk'
    by_cases h1 : k' = capSq
    · subst h1
      simp only [ite_true] at hk'
      cases hk'
    · by_cases h2 : k' = m.toSq
      · subst h2
        simp only [ite_eq_right h1, ite_true] at hk'
        rcases hfromBoard with ⟨p, hbp⟩
        rw [hbp] at hk'
        injection hk' with hpk
        have hpkc : p.color = c := by rw [hpk]
        have hpkk : p.kind = .king := by rw [hpk]
        exact False.elim (hsrcNotKing p hbp hpkk hpkc)
      · by_cases h3 : k' = m.fromSq
        · subst h3
          simp only [ite_eq_right h1, ite_eq_right h2, ite_true] at hk'
          cases hk'
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hk'
          exact huniq k' hk'


theorem uniqueKing_preserved_castling_generic
    {b b' : Board} {c0 : Color} {fromSq toSq rookFrom rookTo : Square}
    (hu : UniqueKing b c0) (hopp : UniqueKing b c0.opponent)
    (hk_at : b fromSq = some (⟨c0, .king⟩ : Piece))
    (hrook_at : b rookFrom = some (⟨c0, .rook⟩ : Piece))
    (hto_none : b toSq = none) (hrook_to_none : b rookTo = none)
    (hboard : b' = Board.set (Board.set (Board.set (Board.set b fromSq none)
      toSq (b fromSq)) rookFrom none) rookTo (some ⟨c0, .rook⟩))
    (htrt : toSq ≠ rookTo) (htrf : toSq ≠ rookFrom) :
    UniqueKing b' c0 ∧ UniqueKing b' c0.opponent := by
  have eval : ∀ sq, b' sq =
      if sq = rookTo then some (⟨c0, .rook⟩ : Piece)
      else if sq = rookFrom then none
      else if sq = toSq then b fromSq
      else if sq = fromSq then none
      else b sq := by
    intro sq
    rw [hboard]
    simp only [Board.set]
  have hOldKingAt : ∀ k, IsKingAt b c0 k → k = fromSq := by
    intro k hk
    unfold IsKingAt at hk
    obtain ⟨k0, hk0, huniq⟩ := UniqueKing.parts hu
    unfold IsKingAt at hk0
    have h1 : k = k0 := huniq k (by unfold IsKingAt; exact hk)
    have h2 : fromSq = k0 := huniq fromSq (by unfold IsKingAt; exact hk_at)
    exact h1.trans h2.symm
  constructor
  · refine ⟨toSq, ?_, ?_⟩
    · unfold IsKingAt
      rw [eval toSq]
      simp [htrt, htrf, hk_at]
    · intro k' hk'
      unfold IsKingAt at hk'
      rw [eval k'] at hk'
      by_cases h1 : k' = rookTo
      · subst h1
        simp only [ite_true] at hk'
        injection hk' with hp
        have hkind := congrArg Piece.kind hp
        simp at hkind
      · by_cases h2 : k' = rookFrom
        · subst h2
          simp only [ite_eq_right h1, ite_true] at hk'
          cases hk'
        · by_cases h3 : k' = toSq
          · exact h3
          · by_cases h4 : k' = fromSq
            · subst h4
              simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_true] at hk'
              cases hk'
            · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at hk'
              have hold := hOldKingAt k' (by unfold IsKingAt; exact hk')
              exact absurd hold h4
  · obtain ⟨k0, hk0, huniq⟩ := UniqueKing.parts hopp
    unfold IsKingAt at hk0
    refine ⟨k0, ?_, ?_⟩
    · unfold IsKingAt
      have hneRT : k0 ≠ rookTo := by
        intro h; rw [h] at hk0; rw [hrook_to_none] at hk0; cases hk0
      have hneRF : k0 ≠ rookFrom := by
        intro h; rw [h] at hk0; rw [hrook_at] at hk0
        injection hk0 with hp
        have hcol : c0 = c0.opponent := by
          have := congrArg Piece.color hp
          simpa using this
        exact absurd hcol.symm (Color.opponent_ne c0)
      have hneTo : k0 ≠ toSq := by
        intro h; rw [h] at hk0; rw [hto_none] at hk0; cases hk0
      have hneFrom : k0 ≠ fromSq := by
        intro h; rw [h] at hk0; rw [hk_at] at hk0
        injection hk0 with hp
        have hcol : c0 = c0.opponent := by
          have := congrArg Piece.color hp
          simpa using this
        exact absurd hcol.symm (Color.opponent_ne c0)
      rw [eval k0]
      simp only [hneRT, hneRF, hneTo, hneFrom, ite_false]
      exact hk0
    · intro k' hk'
      unfold IsKingAt at hk'
      rw [eval k'] at hk'
      by_cases h1 : k' = rookTo
      · subst h1
        simp only [ite_true] at hk'
        injection hk' with hp
        have hkind := congrArg Piece.kind hp
        simp at hkind
      · by_cases h2 : k' = rookFrom
        · subst h2
          simp only [ite_eq_right h1, ite_true] at hk'
          cases hk'
        · by_cases h3 : k' = toSq
          · subst h3
            simp only [ite_eq_right h1, ite_eq_right h2, ite_true, hk_at] at hk'
            injection hk' with hp
            have hcol : c0 = c0.opponent := by
              have := congrArg Piece.color hp
              simpa using this
            exact absurd hcol.symm (Color.opponent_ne c0)
          · by_cases h4 : k' = fromSq
            · subst h4
              simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_true] at hk'
              cases hk'
            · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at hk'
              exact huniq k' (by unfold IsKingAt; exact hk')


theorem uniqueKing_preserved_king_normal_move {s : State} {m : ChessMove} {c : Color}
    (hu : UniqueKing s.board c)
    (hc : m.isCastling = false) (he : m.isEnPassant = false)
    (hfromKing : s.board m.fromSq = some (⟨c, .king⟩ : Piece))
    (htoNotKing : s.board m.toSq ≠ some (⟨c, .king⟩ : Piece))
    (hpromoNone : m.promo = none) :
    UniqueKing (applyMoveUnchecked s m).board c := by
  obtain ⟨k, hk, huniq⟩ := UniqueKing.parts hu
  unfold IsKingAt at hk
  have hfromEq : m.fromSq = k := huniq m.fromSq (by unfold IsKingAt; exact hfromKing)
  have htoNeFrom : m.toSq ≠ m.fromSq := by
    intro hEq
    apply htoNotKing
    rw [hEq]
    exact hfromKing
  refine ⟨m.toSq, ?_, ?_⟩
  · unfold IsKingAt
    rw [applyMoveUnchecked_normal_board s m hc he m.toSq]
    simp [hpromoNone, hfromKing]
  · intro k' hk'
    unfold IsKingAt at hk'
    rw [applyMoveUnchecked_normal_board s m hc he k'] at hk'
    by_cases hto : k' = m.toSq
    · exact hto
    · by_cases hfrom : k' = m.fromSq
      · subst hfrom
        simp only [ite_eq_right hto, ite_true] at hk'
        cases hk'
      · simp only [ite_eq_right hto, ite_eq_right hfrom] at hk'
        have hold := huniq k' (by unfold IsKingAt; exact hk')
        rw [← hfromEq] at hold
        exact absurd hold hfrom


theorem legal_move_preserves_uniqueKing_noncastling (s : State) (m : ChessMove)
    (hs : StateInv s) (hm : m ∈ legalMoves s) (c : Color)
    (hcast : m.isCastling = false) :
    UniqueKing (applyMoveUnchecked s m).board c := by
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  by_cases hep : m.isEnPassant = true
  · obtain ⟨pp, hbpp, hppc, hppk⟩ := legalMoves_ep_source_pawn s m hm hep
    have hppp : pp = p := by
      rw [hbpp] at hbp
      exact Option.some.inj hbp
    have hpk : p.kind = .pawn := by
      rw [← hppp]; exact hppk
    have hfromBoard : ∃ q : Piece, s.board m.fromSq = some q := ⟨p, hbp⟩
    have hsrcNotKing : ∀ q : Piece, s.board m.fromSq = some q →
        q.kind = .king → q.color = c → False := by
      intro q hq hqk _
      rw [hbp] at hq
      have hqp : q = p := (Option.some.inj hq).symm
      rw [hqp] at hqk
      rw [hpk] at hqk
      cases hqk
    have ht := legalMoves_pawn_ep_target s m hm hep
    have htoNone : s.board m.toSq = none := by
      have hmem' : s.enPassant = some m.toSq := ht.2.2.2
      exact hs.enPassantEmpty m.toSq hmem'
    have hbook := legalMoves_pawn_ep_target s m hm hep
    have htarget : s.enPassant = some m.toSq := hbook.2.2.2
    have hcapProps := hs.enPassantCaptured m.toSq htarget
    obtain ⟨capSq, qCap, hcapCoord, hcapBoard, hcapColor, hcapKind⟩ := hcapProps
    have hcapNotKing : s.board capSq ≠ some (⟨c, .king⟩ : Piece) := by
      intro hk
      rw [hcapBoard] at hk
      have hqEq := Option.some.inj hk
      rw [hqEq] at hcapKind
      cases hcapKind
    exact uniqueKing_preserved_ep (hu := by
        cases c with
        | white => exact hs.whiteKing
        | black => exact hs.blackKing)
      hcast hep hfromBoard hsrcNotKing htoNone capSq hcapCoord hcapNotKing
  · have hepFalse : m.isEnPassant = false := by
      cases h : m.isEnPassant
      · rfl
      · exact absurd h hep
    have hu : UniqueKing s.board c := by
      cases c with
      | white => exact hs.whiteKing
      | black => exact hs.blackKing
    have htoNotKing := legalMoves_target_not_king s hs m hm c
    by_cases hking : p.kind = .king ∧ p.color = c
    · have hfromKing : s.board m.fromSq = some (⟨c, .king⟩ : Piece) := by
        rw [hbp]
        cases p with
        | mk pc pk =>
            simp only at hking hbp
            rcases hking with ⟨hpk, hpcEq⟩
            subst hpk; subst hpcEq; rfl
      have hpromoNone : m.promo = none := by
        have hmemK : m ∈ kingMoves s m.fromSq := by
          rw [hking.1] at hmem; exact hmem
        exact (kingMoves_flags s m.fromSq m hmemK).1
      exact uniqueKing_preserved_king_normal_move hu hcast hepFalse
        hfromKing htoNotKing hpromoNone
    · have hsrcNotKing : ∀ q : Piece, s.board m.fromSq = some q →
          q.kind = .king → q.color = c → False := by
        intro q hq hqk hqc
        rw [hbp] at hq
        have hqp : q = p := (Option.some.inj hq).symm
        rw [hqp] at hqk hqc
        exact hking ⟨hqk, hqc⟩
      have hpromoNoKing : ∀ k : PieceKind, m.promo = some k → k ≠ .king := by
        intro k hp
        exact promoKinds_not_king (legalMoves_promo_mem s m hm hp)
      exact uniqueKing_preserved_normal hu hcast hepFalse ⟨p, hbp⟩
        hsrcNotKing htoNotKing hpromoNoKing

theorem legal_move_preserves_uniqueKings (s : State) (m : ChessMove)
    (hs : StateInv s) (hm : m ∈ legalMoves s) :
    UniqueKing (applyMoveUnchecked s m).board .white ∧
    UniqueKing (applyMoveUnchecked s m).board .black := by
  by_cases hcast : m.isCastling = true
  · rcases legalMoves_castling_cases s m hm hcast with hWK | hWQ | hBK | hBQ
    · rcases hWK with ⟨hturn, _, hfromEq, htoEq, _, _, _, _, hb5, hb6, hrook7,
        _, _, _⟩
      rcases legalMoves_castling_source_king s m hm hcast with ⟨pk, hpk, hpkc, hpkk⟩
      rw [hturn] at hpkc
      have hpkEq : pk = (⟨.white, .king⟩ : Piece) := by
        cases pk with
        | mk pc pkk => simp_all
      have hkingAt : s.board (4 : Square) = some (⟨.white, .king⟩ : Piece) := by
        have := hpk
        rw [hfromEq] at this
        rw [hpkEq] at this
        exact this
      rw [isColoredKind_eq_true_iff] at hrook7
      obtain ⟨q, hq, hqc, hqk⟩ := hrook7
      have hqEq : q = (⟨.white, .rook⟩ : Piece) := by
        cases q with
        | mk qc qk => simp_all
      have hrookAt : s.board (7 : Square) = some (⟨.white, .rook⟩ : Piece) := by
        rw [hqEq] at hq
        exact hq
      have htoVal : m.toSq.val = 6 := by rw [htoEq]; rfl
      have hboard := castling_board_WK s m hcast htoVal
      rw [hfromEq, htoEq] at hboard
      exact uniqueKing_preserved_castling_generic
        hs.whiteKing hs.blackKing hkingAt hrookAt hb6 hb5 hboard
        (by decide) (by decide)
    · rcases hWQ with ⟨hturn, _, hfromEq, htoEq, _, _, _, _, _, hb2, hb3, hrook0,
        _, _, _⟩
      rcases legalMoves_castling_source_king s m hm hcast with ⟨pk, hpk, hpkc, hpkk⟩
      rw [hturn] at hpkc
      have hpkEq : pk = (⟨.white, .king⟩ : Piece) := by
        cases pk with
        | mk pc pkk => simp_all
      have hkingAt : s.board (4 : Square) = some (⟨.white, .king⟩ : Piece) := by
        have := hpk
        rw [hfromEq] at this
        rw [hpkEq] at this
        exact this
      rw [isColoredKind_eq_true_iff] at hrook0
      obtain ⟨q, hq, hqc, hqk⟩ := hrook0
      have hqEq : q = (⟨.white, .rook⟩ : Piece) := by
        cases q with
        | mk qc qk => simp_all
      have hrookAt : s.board (0 : Square) = some (⟨.white, .rook⟩ : Piece) := by
        rw [hqEq] at hq
        exact hq
      have htoVal : m.toSq.val = 2 := by rw [htoEq]; rfl
      have hboard := castling_board_WQ s m hcast htoVal
      rw [hfromEq, htoEq] at hboard
      exact uniqueKing_preserved_castling_generic
        hs.whiteKing hs.blackKing hkingAt hrookAt hb2 hb3 hboard
        (by decide) (by decide)
    · rcases hBK with ⟨hturn, _, hfromEq, htoEq, _, _, _, _, hb61, hb62, hrook63,
        _, _, _⟩
      rcases legalMoves_castling_source_king s m hm hcast with ⟨pk, hpk, hpkc, hpkk⟩
      rw [hturn] at hpkc
      have hpkEq : pk = (⟨.black, .king⟩ : Piece) := by
        cases pk with
        | mk pc pkk => simp_all
      have hkingAt : s.board (60 : Square) = some (⟨.black, .king⟩ : Piece) := by
        have := hpk
        rw [hfromEq] at this
        rw [hpkEq] at this
        exact this
      rw [isColoredKind_eq_true_iff] at hrook63
      obtain ⟨q, hq, hqc, hqk⟩ := hrook63
      have hqEq : q = (⟨.black, .rook⟩ : Piece) := by
        cases q with
        | mk qc qk => simp_all
      have hrookAt : s.board (63 : Square) = some (⟨.black, .rook⟩ : Piece) := by
        rw [hqEq] at hq
        exact hq
      have htoVal : m.toSq.val = 62 := by rw [htoEq]; rfl
      have hboard := castling_board_BK s m hcast htoVal
      rw [hfromEq, htoEq] at hboard
      have hres := uniqueKing_preserved_castling_generic
        hs.blackKing hs.whiteKing hkingAt hrookAt hb62 hb61 hboard
        (by decide) (by decide)
      exact ⟨hres.2, hres.1⟩
    · rcases hBQ with ⟨hturn, _, hfromEq, htoEq, _, _, _, _, _, hb58, hb59, hrook56,
        _, _, _⟩
      rcases legalMoves_castling_source_king s m hm hcast with ⟨pk, hpk, hpkc, hpkk⟩
      rw [hturn] at hpkc
      have hpkEq : pk = (⟨.black, .king⟩ : Piece) := by
        cases pk with
        | mk pc pkk => simp_all
      have hkingAt : s.board (60 : Square) = some (⟨.black, .king⟩ : Piece) := by
        have := hpk
        rw [hfromEq] at this
        rw [hpkEq] at this
        exact this
      rw [isColoredKind_eq_true_iff] at hrook56
      obtain ⟨q, hq, hqc, hqk⟩ := hrook56
      have hqEq : q = (⟨.black, .rook⟩ : Piece) := by
        cases q with
        | mk qc qk => simp_all
      have hrookAt : s.board (56 : Square) = some (⟨.black, .rook⟩ : Piece) := by
        rw [hqEq] at hq
        exact hq
      have htoVal : m.toSq.val = 58 := by rw [htoEq]; rfl
      have hboard := castling_board_BQ s m hcast htoVal
      rw [hfromEq, htoEq] at hboard
      have hres := uniqueKing_preserved_castling_generic
        hs.blackKing hs.whiteKing hkingAt hrookAt hb58 hb59 hboard
        (by decide) (by decide)
      exact ⟨hres.2, hres.1⟩
  · have hcastFalse : m.isCastling = false := by
      cases h : m.isCastling
      · rfl
      · exact absurd h hcast
    exact ⟨legal_move_preserves_uniqueKing_noncastling s m hs hm .white hcastFalse,
      legal_move_preserves_uniqueKing_noncastling s m hs hm .black hcastFalse⟩


theorem isInCheck_congr_board {s1 s2 : State} {c : Color}
    (h : s1.board = s2.board) : isInCheck s1 c = isInCheck s2 c := by
  unfold isInCheck
  rw [h]

theorem applyMoveUnchecked_updateStatus_preserves_stateInv
    (s : State) (m : ChessMove) (hs : StateInv s) (hm : m ∈ legalMoves s) :
    StateInv (updateStatus (applyMoveUnchecked s m)) := by
  have huniq := legal_move_preserves_uniqueKings s m hs hm
  have hsafe := legalMoves_own_king_safe s m hm
  have hhist := applyMoveUnchecked_history s hs.history m
  have hturnNext : (updateStatus (applyMoveUnchecked s m)).turn = s.turn.opponent := by
    rw [updateStatus_turn, applyMoveUnchecked_turn]
  have hboardNext : (updateStatus (applyMoveUnchecked s m)).board =
      (applyMoveUnchecked s m).board := updateStatus_board _
  have hhistNext : HistoryInv (updateStatus (applyMoveUnchecked s m)) := by
    unfold HistoryInv at hhist ⊢
    rw [updateStatus_halfmove, updateStatus_fullmove]
    exact hhist
  have hoppNext : isInCheck (updateStatus (applyMoveUnchecked s m))
      (updateStatus (applyMoveUnchecked s m)).turn.opponent = false := by
    have hc := isInCheck_congr_board
      (s1 := updateStatus (applyMoveUnchecked s m))
      (s2 := applyMoveUnchecked s m) (c := s.turn) hboardNext
    rw [hturnNext, Color.opponent_opponent]
    rw [hc]
    exact hsafe
  have hepNext : EnPassantEmptyInv (updateStatus (applyMoveUnchecked s m)) ∧
      EnPassantCapturedInv (updateStatus (applyMoveUnchecked s m)) := by
    constructor
    · intro sq hsq
      have hepEq : (updateStatus (applyMoveUnchecked s m)).enPassant =
          epAfter s m := by
        rw [updateStatus_enPassant, applyMoveUnchecked_enPassant]
      rw [hepEq] at hsq
      obtain ⟨hc, hepF, hpromo, p, hbp, hpc, hpk, hsqEmpty,
        hcapCoord, hbSq, hbTo⟩ := legal_ep_facts s m sq hs hm hsq
      rw [updateStatus_board]
      exact hbSq
    · intro sq hsq
      have hepEq : (updateStatus (applyMoveUnchecked s m)).enPassant =
          epAfter s m := by
        rw [updateStatus_enPassant, applyMoveUnchecked_enPassant]
      rw [hepEq] at hsq
      obtain ⟨hc, hepF, hpromo, p, hbp, hpc, hpk, hsqEmpty,
        hcapCoord, hbSq, hbTo⟩ := legal_ep_facts s m sq hs hm hsq
      refine ⟨m.toSq, p, ?_, ?_, ?_, hpk⟩
      · rw [hturnNext]
        exact hcapCoord
      · rw [updateStatus_board]
        exact hbTo
      · rw [hturnNext, Color.opponent_opponent]
        exact hpc
  refine ⟨?_, ?_, hoppNext, hhistNext, hepNext.1, hepNext.2⟩
  · rw [updateStatus_board]
    exact huniq.1
  · rw [updateStatus_board]
    exact huniq.2

theorem applyMove_of_mem (s : State) (m : ChessMove) (hm : m ∈ legalMoves s) :
    (applyMove s m).1 = true ∧
    (applyMove s m).2 = updateStatus (applyMoveUnchecked s m) := by
  have htrue : (applyMove s m).1 = true := by
    apply (applyMove_accepted_iff s m).mpr
    refine ⟨m, hm, ?_⟩
    simp [moveMatches]
  exact ⟨htrue, applyMove_accepted_eq s m htrue⟩

theorem applyMove_of_mem_preserves_stateInv (s : State) (m : ChessMove)
    (hs : StateInv s) (hm : m ∈ legalMoves s) :
    StateInv (applyMove s m).2 := by
  rw [(applyMove_of_mem s m hm).2]
  exact applyMoveUnchecked_updateStatus_preserves_stateInv s m hs hm

inductive Reachable : State → Prop
  | new : Reachable State.new
  | step : ∀ s m, Reachable s → m ∈ legalMoves s →
      Reachable (updateStatus (applyMoveUnchecked s m))

theorem Reachable.stateInv {s : State} (h : Reachable s) : StateInv s := by
  induction h with
  | new => exact State.new_inv
  | step s m _ hm ih => exact applyMoveUnchecked_updateStatus_preserves_stateInv s m ih hm

theorem Reachable.apply_move_stateInv {s : State} (h : Reachable s)
    (m : ChessMove) (hm : m ∈ legalMoves s) :
    StateInv (applyMove s m).2 :=
  applyMove_of_mem_preserves_stateInv s m h.stateInv hm


theorem legalMoves_from_ne_to (s : State) (hs : StateInv s) (m : ChessMove)
    (hm : m ∈ legalMoves s) : m.fromSq ≠ m.toSq := by
  intro hEq
  obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
  by_cases hcast : m.isCastling = true
  · rcases legalMoves_castling_cases s m hm hcast with h | h | h | h
    · rcases h with ⟨_, _, hfrom, hto, _⟩
      rw [hfrom, hto] at hEq; exact absurd hEq (by decide)
    · rcases h with ⟨_, _, hfrom, hto, _⟩
      rw [hfrom, hto] at hEq; exact absurd hEq (by decide)
    · rcases h with ⟨_, _, hfrom, hto, _⟩
      rw [hfrom, hto] at hEq; exact absurd hEq (by decide)
    · rcases h with ⟨_, _, hfrom, hto, _⟩
      rw [hfrom, hto] at hEq; exact absurd hEq (by decide)
  · have hcastFalse : m.isCastling = false := by
      cases h : m.isCastling
      · rfl
      · exact absurd h hcast
    by_cases hep : m.isEnPassant = true
    · have hpt := legalMoves_pawn_ep_target s m hm hep
      have htoNone := hs.enPassantEmpty m.toSq hpt.2.2.2
      rw [← hEq] at htoNone
      rw [htoNone] at hbp
      cases hbp
    · have hepFalse : m.isEnPassant = false := by
        cases h : m.isEnPassant
        · rfl
        · exact absurd h hep
      have htargets := legalMoves_target_props s m hm hepFalse
      cases hcap : m.isCapture
      · have hnone := htargets.1 hcap
        rw [← hEq] at hnone
        rw [hnone] at hbp
        cases hbp
      · obtain ⟨tp, hbtp, hcolor⟩ := htargets.2 hcap
        rw [← hEq] at hbtp
        rw [hbtp] at hbp
        have hpeq : tp = p := Option.some.inj hbp
        rw [hpeq] at hcolor
        have hcontra : s.turn = s.turn.opponent := hpc.symm.trans hcolor
        exact (Color.opponent_ne s.turn) hcontra.symm

theorem epAfter_none_of_not_double (s : State) (m : ChessMove)
    (hnot : ¬ ∃ p : Piece, s.board m.fromSq = some p ∧ p.kind = .pawn ∧
      (squareRank m.fromSq + 2 = squareRank m.toSq ∨
        squareRank m.toSq + 2 = squareRank m.fromSq)) :
    epAfter s m = none := by
  cases h : epAfter s m with
  | none => rfl
  | some sq =>
      exfalso
      obtain ⟨_, _, p, hp, hpk, hdiff, _⟩ := epAfter_some_props h
      exact hnot ⟨p, hp, hpk, hdiff⟩

theorem enPassant_only_from_current_double (s : State) (m : ChessMove)
    {sq : Square} (h : (applyMoveUnchecked s m).enPassant = some sq) :
    m.isCastling = false ∧ m.isEnPassant = false ∧
      ∃ p : Piece, s.board m.fromSq = some p ∧ p.kind = .pawn ∧
        (squareRank m.fromSq + 2 = squareRank m.toSq ∨
          squareRank m.toSq + 2 = squareRank m.fromSq) ∧
        sq = squareOfFR (squareFile m.fromSq)
          ((squareRank m.fromSq + squareRank m.toSq) / 2) := by
  rw [applyMoveUnchecked_enPassant] at h
  exact epAfter_some_props h

theorem applyMoveUnchecked_enPassant_cleared_or_double (s : State) (m : ChessMove) :
    (applyMoveUnchecked s m).enPassant = none ∨
      (m.isCastling = false ∧ m.isEnPassant = false ∧
        ∃ p : Piece, s.board m.fromSq = some p ∧ p.kind = .pawn ∧
          (squareRank m.fromSq + 2 = squareRank m.toSq ∨
            squareRank m.toSq + 2 = squareRank m.fromSq)) := by
  rw [applyMoveUnchecked_enPassant]
  cases h : epAfter s m with
  | none => left; rfl
  | some sq =>
      right
      obtain ⟨hc, he, p, hp, hpk, hdiff, _⟩ := epAfter_some_props h
      exact ⟨hc, he, p, hp, hpk, hdiff⟩

theorem legal_promotion_handling (s : State) (m : ChessMove) (hm : m ∈ legalMoves s)
    {k : PieceKind} (hp : m.promo = some k) :
    k ∈ promoKinds ∧ k ≠ .king ∧ m.isCastling = false ∧ m.isEnPassant = false ∧
      (applyMoveUnchecked s m).board m.toSq = some ⟨s.turn, k⟩ := by
  have hkpromo : k ∈ promoKinds := legalMoves_promo_mem s m hm hp
  have hkne : k ≠ .king := promoKinds_not_king hkpromo
  have hcast : m.isCastling = false := by
    cases h : m.isCastling
    · rfl
    · have hmk := legalMoves_kingMem_of_castling s m hm h
      have hnone := (kingMoves_flags s m.fromSq m hmk).1
      rw [hnone] at hp; cases hp
  have hep : m.isEnPassant = false := by
    cases h : m.isEnPassant
    · rfl
    · have hpt := legalMoves_pawn_ep_target s m hm h
      rw [hpt.2.1] at hp; cases hp
  refine ⟨hkpromo, hkne, hcast, hep, ?_⟩
  rw [applyMoveUnchecked_normal_board s m hcast hep m.toSq]
  simp [hp]

theorem legal_capture_resets_halfmove (s : State) (m : ChessMove)
    (hcap : m.isCapture = true) :
    (applyMoveUnchecked s m).halfmoveClock = 0 := by
  rw [applyMoveUnchecked_halfmove]
  simp [hcap]

theorem legal_pawn_resets_halfmove (s : State) (m : ChessMove) (_hm : m ∈ legalMoves s)
    (hpawn : ∃ p : Piece, s.board m.fromSq = some p ∧ p.kind = .pawn) :
    (applyMoveUnchecked s m).halfmoveClock = 0 := by
  rcases hpawn with ⟨p, hp, hpk⟩
  rw [applyMoveUnchecked_halfmove]
  have hpiece : pieceKind? (s.board m.fromSq) = some .pawn := by
    rw [hp]; simp [pieceKind?, hpk]
  simp [hpiece]

theorem legal_normal_capture_board (s : State) (m : ChessMove) (hs : StateInv s)
    (hm : m ∈ legalMoves s) (hcast : m.isCastling = false)
    (hep : m.isEnPassant = false) (hcap : m.isCapture = true) :
    m.fromSq ≠ m.toSq ∧
      (∃ tp : Piece, s.board m.toSq = some tp ∧ tp.color = s.turn.opponent) ∧
      (applyMoveUnchecked s m).board m.fromSq = none ∧
      (applyMoveUnchecked s m).board m.toSq =
        (match m.promo with
         | some k => some ⟨s.turn, k⟩
         | none => s.board m.fromSq) := by
  have hne := legalMoves_from_ne_to s hs m hm
  have htargets := legalMoves_target_props s m hm hep
  obtain ⟨tp, htp, hcolor⟩ := htargets.2 hcap
  refine ⟨hne, ⟨tp, htp, hcolor⟩, ?_, ?_⟩
  · rw [applyMoveUnchecked_normal_board s m hcast hep m.fromSq]
    simp only [ite_eq_right hne, ite_true]
  · rw [applyMoveUnchecked_normal_board s m hcast hep m.toSq]
    simp

theorem legal_ep_capture_board (s : State) (m : ChessMove) (hs : StateInv s)
    (hm : m ∈ legalMoves s) (hc : m.isCastling = false)
    (he : m.isEnPassant = true) :
    s.enPassant = some m.toSq ∧
      m.isCapture = true ∧ m.promo = none ∧
      m.fromSq ≠ m.toSq ∧
      s.board m.toSq = none ∧
      ∃ capSq : Square, ∃ q : Piece,
        epCapturedSquare s.turn m.toSq = some capSq ∧
        s.board capSq = some q ∧ q.color = s.turn.opponent ∧ q.kind = .pawn ∧
        (applyMoveUnchecked s m).board capSq = none ∧
        (applyMoveUnchecked s m).board m.toSq = s.board m.fromSq := by
  have hfacts := legalMoves_pawn_ep_target s m hm he
  have hne := legalMoves_from_ne_to s hs m hm
  have htoNone := hs.enPassantEmpty m.toSq hfacts.2.2.2
  obtain ⟨capSq, q, hcapCoord, hcapBoard, hcapColor, hcapKind⟩ :=
    hs.enPassantCaptured m.toSq hfacts.2.2.2
  have hcapneTo : capSq ≠ m.toSq := by
    intro hEq
    rw [← hEq] at htoNone
    rw [htoNone] at hcapBoard
    cases hcapBoard
  have hcapneFrom : capSq ≠ m.fromSq := by
    intro hEq
    obtain ⟨p, hbp, hpc, hmem⟩ := legalMoves_source_branch s m hm
    rw [← hEq] at hbp
    rw [hbp] at hcapBoard
    have hpq : q = p := (Option.some.inj hcapBoard).symm
    rw [hpq] at hcapColor
    have hcontra : s.turn = s.turn.opponent := hpc.symm.trans hcapColor
    exact (Color.opponent_ne s.turn) hcontra.symm
  refine ⟨hfacts.2.2.2, hfacts.2.2.1, hfacts.2.1, hne, htoNone,
    capSq, q, hcapCoord, hcapBoard, hcapColor, hcapKind, ?_, ?_⟩
  · rw [applyMoveUnchecked_enPassant_board s m hc he capSq, hcapCoord]
    simp
  · rw [applyMoveUnchecked_enPassant_board s m hc he m.toSq, hcapCoord]
    have htoCap : m.toSq ≠ capSq := fun h => hcapneTo h.symm
    simp [htoCap]


theorem applyMove_of_mem_status_checkmate_iff (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    (applyMove s m).2.status = .checkmate ↔
      (legalMoves (applyMoveUnchecked s m)).isEmpty ∧
      isInCheck (applyMoveUnchecked s m) (applyMoveUnchecked s m).turn = true := by
  rw [(applyMove_of_mem s m hm).2]
  exact updateStatus_checkmate_iff _

theorem applyMove_of_mem_status_stalemate_iff (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    (applyMove s m).2.status = .stalemate ↔
      (legalMoves (applyMoveUnchecked s m)).isEmpty ∧
      isInCheck (applyMoveUnchecked s m) (applyMoveUnchecked s m).turn = false := by
  rw [(applyMove_of_mem s m hm).2]
  exact updateStatus_stalemate_iff _

theorem applyMove_of_mem_status_draw50_iff (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    (applyMove s m).2.status = .draw50 ↔
      ¬(legalMoves (applyMoveUnchecked s m)).isEmpty ∧
      (applyMoveUnchecked s m).halfmoveClock ≥ 100 := by
  rw [(applyMove_of_mem s m hm).2]
  exact updateStatus_draw50_iff _

theorem applyMove_of_mem_status_check_iff (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    (applyMove s m).2.status = .check ↔
      ¬(legalMoves (applyMoveUnchecked s m)).isEmpty ∧
      ¬((applyMoveUnchecked s m).halfmoveClock ≥ 100) ∧
      isInCheck (applyMoveUnchecked s m) (applyMoveUnchecked s m).turn = true := by
  rw [(applyMove_of_mem s m hm).2]
  exact updateStatus_check_iff _

theorem applyMove_of_mem_status_inPlay_iff (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    (applyMove s m).2.status = .inPlay ↔
      ¬(legalMoves (applyMoveUnchecked s m)).isEmpty ∧
      ¬((applyMoveUnchecked s m).halfmoveClock ≥ 100) ∧
      isInCheck (applyMoveUnchecked s m) (applyMoveUnchecked s m).turn = false := by
  rw [(applyMove_of_mem s m hm).2]
  exact updateStatus_inPlay_iff _

end LdltChess
