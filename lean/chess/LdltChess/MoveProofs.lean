import Std
import Init.Omega
import LdltChess.Basic
import LdltChess.Rules
import LdltChess.Invariants

/-!
# Move-generation membership and soundness lemmas

This module proves structural properties of the executable pseudo-legal
generators: source squares and colors, flag exclusivity, capture/empty target
discharges, promotion choices, castling preconditions, and ray geometry.
-/

namespace LdltChess

-- ---------------------------------------------------------------------------
-- Generic list universal-membership lemmas
-- ---------------------------------------------------------------------------

@[simp] theorem forall_mem_ite_list {α : Type _} (P : α → Prop) (c : Prop)
    [Decidable c] (a b : List α) :
    (∀ x ∈ (if c then a else b), P x) ↔
      (c → ∀ x ∈ a, P x) ∧ (¬c → ∀ x ∈ b, P x) := by
  by_cases h : c <;> simp [h]

@[simp] theorem forall_mem_optionCasesList {α β : Type _} (P : β → Prop)
    (d : List β) (o : Option α) (f : α → List β) :
    (∀ x ∈ optionCasesList d o f, P x) ↔
      (o = none → ∀ x ∈ d, P x) ∧
      (∀ a, o = some a → ∀ x ∈ f a, P x) := by
  cases o with
  | none => simp [optionCasesList]
  | some val => simp [optionCasesList]

@[simp] theorem forall_mem_map_iff {α β : Type _} (P : β → Prop)
    (f : α → β) (l : List α) :
    (∀ x ∈ l.map f, P x) ↔ ∀ a ∈ l, P (f a) := by
  constructor
  · intro h a ha
    exact h (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

-- ---------------------------------------------------------------------------
-- Coordinate lemmas
-- ---------------------------------------------------------------------------

theorem coordToSquare_eq_some_iff (f r : Nat) (sq : Square) :
    coordToSquare f r = some sq ↔ f < 8 ∧ r < 8 ∧ sq.val = r * 8 + f := by
  unfold coordToSquare
  rw [intCoordToSquare_eq_some_iff]
  constructor
  · rintro ⟨_, hf8, _, hr8, hv⟩
    exact ⟨Int.ofNat_lt.mp hf8, Int.ofNat_lt.mp hr8, by simpa using hv⟩
  · rintro ⟨hf, hr, hv⟩
    exact ⟨Int.ofNat_le.mpr (Nat.zero_le f), Int.ofNat_lt.mpr hf,
      Int.ofNat_le.mpr (Nat.zero_le r), Int.ofNat_lt.mpr hr,
      by simpa using hv⟩

theorem coordToSquare_some_file {f r : Nat} {sq : Square}
    (h : coordToSquare f r = some sq) : squareFile sq = f := by
  have h' := (coordToSquare_eq_some_iff f r sq).mp h
  unfold squareFile
  rw [h'.2.2]
  have hf := h'.1
  omega

theorem coordToSquare_some_rank {f r : Nat} {sq : Square}
    (h : coordToSquare f r = some sq) : squareRank sq = r := by
  have h' := (coordToSquare_eq_some_iff f r sq).mp h
  unfold squareRank
  rw [h'.2.2]
  have hf := h'.1
  omega

theorem coordToSquare_some_bounds {f r : Nat} {sq : Square}
    (h : coordToSquare f r = some sq) : f < 8 ∧ r < 8 := by
  have h' := (coordToSquare_eq_some_iff f r sq).mp h
  exact ⟨h'.1, h'.2.1⟩

theorem coordToSquare_squareOfFR (f r : Nat) (hf : f < 8) (hr : r < 8) :
    coordToSquare f r = some (squareOfFR f r) := by
  rw [coordToSquare_eq_some_iff]
  exact ⟨hf, hr, squareOfFR_val f r hf hr⟩

theorem square_eq_squareOfFR (sq : Square) :
    squareOfFR (squareFile sq) (squareRank sq) = sq := by
  apply square_eq_of_file_rank
  · rw [squareFile_squareOfFR _ _ (squareFile_lt sq)]
  · rw [squareRank_squareOfFR _ _ (squareRank_lt sq)]

theorem coordToSquare_file_rank (sq : Square) :
    coordToSquare (squareFile sq) (squareRank sq) = some sq := by
  have h := coordToSquare_squareOfFR (squareFile sq) (squareRank sq)
    (squareFile_lt sq) (squareRank_lt sq)
  simpa [square_eq_squareOfFR sq] using h

theorem square_ne_of_rank_ne (sq sq' : Square)
    (h : squareRank sq' ≠ squareRank sq) : sq' ≠ sq := by
  intro heq
  subst heq
  exact h rfl

-- ---------------------------------------------------------------------------
-- Pseudo-legal move generator structural properties
-- ---------------------------------------------------------------------------

theorem pawnMoves_forall_from (s : State) (sq : Square) :
    ∀ m ∈ pawnMoves s sq, m.fromSq = sq := by
  unfold pawnMoves
  simp only [List.forall_mem_append, forall_mem_map_iff,
    List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp [mkMove]

theorem pawnMoves_forall_flags (s : State) (sq : Square) :
    ∀ m ∈ pawnMoves s sq,
      m.isCastling = false ∧
      (m.isEnPassant = true →
        m.promo = none ∧ m.isCapture = true ∧ s.enPassant = some m.toSq) := by
  unfold pawnMoves
  simp only [List.forall_mem_append, forall_mem_map_iff,
    List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp [mkMove]

theorem pawnMoves_forall_promo (s : State) (sq : Square) :
    ∀ m ∈ pawnMoves s sq, ∀ k, m.promo = some k → k ∈ promoKinds := by
  unfold pawnMoves
  simp only [List.forall_mem_append, forall_mem_map_iff,
    List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp [mkMove]
  all_goals
    intro hmem
    exact hmem

theorem knightMoves_forall (s : State) (sq : Square) :
    ∀ m ∈ knightMoves s sq,
      m.fromSq = sq ∧ m.isCastling = false ∧ m.isEnPassant = false ∧
      m.promo = none ∧
      (m.isCapture = true →
        ∃ tp : Piece, s.board m.toSq = some tp ∧ tp.color = s.turn.opponent) ∧
      (m.isCapture = false → s.board m.toSq = none) := by
  unfold knightMoves
  simp only [List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList, List.not_mem_nil]
  simp_all [mkMove]

theorem rayStep_forall (s : State) (fromSq dest : Square)
    (tail : List ChessMove) (P : ChessMove → Prop)
    (hstep : ∀ m, m = mkMove fromSq dest ∨ m ∈ tail → P m)
    (hcap : ∀ tp, s.board dest = some tp → tp.color = s.turn.opponent →
      P (mkMove fromSq dest none true false false)) :
    ∀ m ∈ rayStep s fromSq dest tail, P m := by
  unfold rayStep
  cases hb : s.board dest with
  | none =>
      intro m hm
      simp only [List.mem_cons] at hm
      exact hstep m hm
  | some tp =>
      by_cases hcolor : (tp.color == s.turn.opponent) = true
      · simp only [hcolor, ite_true, List.mem_cons, List.not_mem_nil, or_false]
        intro m hm
        subst hm
        have hc : tp.color = s.turn.opponent := color_beq_true_iff _ _ |>.mp hcolor
        exact hcap tp hb hc
      · simp only [hcolor, Bool.false_eq_true, ite_false, List.not_mem_nil]
        intro m hm
        cases hm

theorem mem_rayStep_iff (s : State) (fromSq dest : Square)
    (tail : List ChessMove) (m : ChessMove) :
    m ∈ rayStep s fromSq dest tail ↔
      (s.board dest = none ∧ (m = mkMove fromSq dest ∨ m ∈ tail)) ∨
      ∃ tp : Piece, s.board dest = some tp ∧
        tp.color = s.turn.opponent ∧
        m = mkMove fromSq dest none true false false := by
  unfold rayStep
  cases hb : s.board dest with
  | none =>
      simp only [List.mem_cons]
      constructor
      · intro h
        exact Or.inl ⟨trivial, h⟩
      · rintro (⟨_, h⟩ | ⟨tp, hs, _⟩)
        · exact h
        · cases hs
  | some tp =>
      by_cases hc : tp.color = s.turn.opponent
      · have hbeq : (tp.color == s.turn.opponent) = true :=
          (color_beq_true_iff _ _).mpr hc
        simp only [hbeq, ite_true, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro hm
          exact Or.inr ⟨tp, rfl, hc, hm⟩
        · rintro (⟨hn, _⟩ | ⟨tp', hs, hc', hm⟩)
          · cases hn
          · exact hm
      · have hbeq : (tp.color == s.turn.opponent) = false := by
          cases h : (tp.color == s.turn.opponent)
          · rfl
          · exact absurd ((color_beq_true_iff _ _).mp h) hc
        simp only [hbeq, Bool.false_eq_true, ite_false, List.not_mem_nil]
        constructor
        · intro hm; cases hm
        · rintro (⟨hn, _⟩ | ⟨tp', hs, hc', hm⟩)
          · cases hn
          · cases hs
            exact absurd hc' hc

theorem rayMoves_forall (s : State) (fromSq : Square) :
    ∀ (f r df dr : Int) (fuel : Nat) (m : ChessMove),
      m ∈ rayMoves s fromSq f r df dr fuel →
      m.fromSq = fromSq ∧ m.isCastling = false ∧ m.isEnPassant = false ∧
      m.promo = none ∧
      (m.isCapture = true →
        ∃ tp : Piece, s.board m.toSq = some tp ∧ tp.color = s.turn.opponent) ∧
      (m.isCapture = false → s.board m.toSq = none) := by
  intro f r df dr fuel
  induction fuel generalizing f r with
  | zero =>
      intro m hm
      change m ∈ ([] : List ChessMove) at hm
      cases hm
  | succ fuel ih =>
      intro m hm
      unfold rayMoves at hm
      simp only [mem_optionCasesList] at hm
      rcases hm with ⟨_, hnil⟩ | ⟨dest, hcoord, hmstep⟩
      · cases hnil
      · rw [mem_rayStep_iff] at hmstep
        rcases hmstep with ⟨hb, hnow | htail⟩ | ⟨tp, hb, hc, rfl⟩
        · subst hnow
          simp [mkMove, hb]
        · obtain ⟨hfrom, hcast, hep, hpromo, hcapT, hcapF⟩ :=
            ih (f + df) (r + dr) m htail
          refine ⟨hfrom, hcast, hep, hpromo, ?_, ?_⟩
          · intro hcap
            exact hcapT hcap
          · intro hnocap
            exact hcapF hnocap
        · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
          · intro _
            exact ⟨tp, hb, hc⟩
          · intro hfalse; cases hfalse

theorem sliderMoves_forall (s : State) (sq : Square) (kind : PieceKind) :
    ∀ m ∈ sliderMoves s sq kind,
      m.fromSq = sq ∧ m.isCastling = false ∧ m.isEnPassant = false ∧
      m.promo = none ∧
      (m.isCapture = true →
        ∃ tp : Piece, s.board m.toSq = some tp ∧ tp.color = s.turn.opponent) ∧
      (m.isCapture = false → s.board m.toSq = none) := by
  intro m hm
  unfold sliderMoves at hm
  simp only [List.mem_append] at hm
  rcases hm with hm | hm
  · by_cases hcheck : (kind == .rook || kind == .queen) = true
    · simp only [hcheck, ite_true] at hm
      obtain ⟨dir, hdir, hmray⟩ := List.mem_flatMap.mp hm
      exact rayMoves_forall s sq
        (Int.ofNat (squareFile sq)) (Int.ofNat (squareRank sq))
        dir.1 dir.2 7 m hmray
    · simp only [hcheck, Bool.false_eq_true, ite_false, List.not_mem_nil] at hm
  · by_cases hcheck : (kind == .bishop || kind == .queen) = true
    · simp only [hcheck, ite_true] at hm
      obtain ⟨dir, hdir, hmray⟩ := List.mem_flatMap.mp hm
      exact rayMoves_forall s sq
        (Int.ofNat (squareFile sq)) (Int.ofNat (squareRank sq))
        dir.1 dir.2 7 m hmray
    · simp only [hcheck, Bool.false_eq_true, ite_false, List.not_mem_nil] at hm


theorem kingMoves_from (s : State) (sq : Square) :
    ∀ m ∈ kingMoves s sq, m.fromSq = sq := by
  unfold kingMoves
  simp only [List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_cons, forall_mem_ite_list, forall_mem_optionCasesList]
  simp [mkMove]
  refine ⟨fun _ hsq => ?_, fun _ _ hsq => ?_⟩
  · constructor <;> (intros; apply Fin.ext; change 4 = sq.val; exact hsq.symm)
  · constructor <;> (intros; apply Fin.ext; change 60 = sq.val; exact hsq.symm)

theorem kingMoves_flags (s : State) (sq : Square) :
    ∀ m ∈ kingMoves s sq, m.promo = none ∧ m.isEnPassant = false := by
  unfold kingMoves
  simp only [List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_cons, forall_mem_ite_list, forall_mem_optionCasesList]
  simp [mkMove]

theorem kingMoves_targets (s : State) (sq : Square) :
    ∀ m ∈ kingMoves s sq,
      (m.isCapture = true →
        ∃ tp : Piece, s.board m.toSq = some tp ∧ tp.color = s.turn.opponent) ∧
      (m.isCapture = false → s.board m.toSq = none) := by
  unfold kingMoves
  simp only [List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_cons, forall_mem_ite_list, forall_mem_optionCasesList]
  simp_all [mkMove]

theorem movesAtSquare_source (s : State) (sq : Square) (m : ChessMove)
    (hm : m ∈ movesAtSquare s sq) :
    ∃ p : Piece, s.board sq = some p ∧ p.color = s.turn := by
  unfold movesAtSquare at hm
  simp only [mem_optionCasesList, mem_ite_list] at hm
  rcases hm with ⟨_, hnil⟩ | ⟨p, hbp, hm⟩
  · cases hnil
  · by_cases hc : p.color = s.turn
    · exact ⟨p, hbp, hc⟩
    · have hbeq : (p.color == s.turn) = false := by
        cases h : (p.color == s.turn)
        · rfl
        · exact absurd ((color_beq_true_iff _ _).mp h) hc
      simp [hbeq] at hm

theorem movesAtSquare_from (s : State) (sq : Square) (m : ChessMove)
    (hm : m ∈ movesAtSquare s sq) : m.fromSq = sq := by
  unfold movesAtSquare at hm
  simp only [mem_optionCasesList, mem_ite_list] at hm
  rcases hm with ⟨_, hnil⟩ | ⟨p, hbp, hm⟩
  · cases hnil
  · by_cases hc : p.color = s.turn
    · have hbeq : (p.color == s.turn) = true :=
        (color_beq_true_iff _ _).mpr hc
      simp only [hbeq] at hm
      cases hk : p.kind with
      | pawn =>
          have hm' : m ∈ pawnMoves s sq := by simpa [hk] using hm
          exact pawnMoves_forall_from s sq m hm'
      | knight =>
          have hm' : m ∈ knightMoves s sq := by simpa [hk] using hm
          exact (knightMoves_forall s sq m hm').1
      | bishop =>
          have hm' : m ∈ sliderMoves s sq .bishop := by simpa [hk] using hm
          exact (sliderMoves_forall s sq .bishop m hm').1
      | rook =>
          have hm' : m ∈ sliderMoves s sq .rook := by simpa [hk] using hm
          exact (sliderMoves_forall s sq .rook m hm').1
      | queen =>
          have hm' : m ∈ sliderMoves s sq .queen := by simpa [hk] using hm
          exact (sliderMoves_forall s sq .queen m hm').1
      | king =>
          have hm' : m ∈ kingMoves s sq := by simpa [hk] using hm
          exact kingMoves_from s sq m hm'
    · have hbeq : (p.color == s.turn) = false := by
        cases h : (p.color == s.turn)
        · rfl
        · exact absurd ((color_beq_true_iff _ _).mp h) hc
      simp [hbeq] at hm


theorem mem_pseudoMovesRaw_iff (s : State) (m : ChessMove) :
    m ∈ pseudoMovesRaw s ↔
      ∃ sq ∈ List.finRange 64, m ∈ movesAtSquare s sq :=
  List.mem_flatMap

theorem mem_pseudoMoves_mem_raw (s : State) (m : ChessMove)
    (hm : m ∈ pseudoMoves s) : m ∈ pseudoMovesRaw s :=
  List.mem_of_mem_take hm

theorem mem_pseudoMoves_of_length_le (s : State) (m : ChessMove)
    (hlen : (pseudoMovesRaw s).length ≤ 128)
    (hm : m ∈ pseudoMovesRaw s) : m ∈ pseudoMoves s := by
  unfold pseudoMoves
  rw [List.take_of_length_le hlen]
  exact hm

theorem mem_legalMoves_iff (s : State) (m : ChessMove) :
    m ∈ legalMoves s ↔
      m ∈ pseudoMoves s ∧ isInCheck (applyMoveUnchecked s m) s.turn = false := by
  unfold legalMoves
  rw [List.mem_filter]
  simp

theorem legalMoves_length_le_128 (s : State) :
    (legalMoves s).length ≤ 128 := by
  unfold legalMoves
  exact Nat.le_trans (List.length_filter_le _ _)
    (List.length_take_le 128 _)

theorem legalMoves_source (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    ∃ p : Piece, s.board m.fromSq = some p ∧ p.color = s.turn := by
  have hpseudo : m ∈ pseudoMoves s := ((mem_legalMoves_iff s m).mp hm).1
  have hraw : m ∈ pseudoMovesRaw s := mem_pseudoMoves_mem_raw s m hpseudo
  rcases (mem_pseudoMovesRaw_iff s m).mp hraw with ⟨sq, _, hmoves⟩
  obtain ⟨p, hbp, hc⟩ := movesAtSquare_source s sq m hmoves
  have hfrom := movesAtSquare_from s sq m hmoves
  refine ⟨p, ?_, hc⟩
  rw [← hfrom] at hbp
  exact hbp

theorem legalMoves_own_king_safe (s : State) (m : ChessMove)
    (hm : m ∈ legalMoves s) :
    isInCheck (applyMoveUnchecked s m) s.turn = false :=
  ((mem_legalMoves_iff s m).mp hm).2


theorem movesAtSquare_piece_mem (s : State) (sq : Square) (p : Piece)
    (m : ChessMove) (hboard : s.board sq = some p)
    (hm : m ∈ movesAtSquare s sq) :
    p.color = s.turn ∧
    match p.kind with
    | .pawn => m ∈ pawnMoves s sq
    | .knight => m ∈ knightMoves s sq
    | .bishop => m ∈ sliderMoves s sq .bishop
    | .rook => m ∈ sliderMoves s sq .rook
    | .queen => m ∈ sliderMoves s sq .queen
    | .king => m ∈ kingMoves s sq := by
  unfold movesAtSquare at hm
  simp only [optionCasesList, hboard] at hm
  by_cases hc : p.color = s.turn
  · have hbeq : (p.color == s.turn) = true :=
      (color_beq_true_iff p.color s.turn).mpr hc
    simp only [hbeq, ite_true] at hm
    refine ⟨hc, ?_⟩
    cases hk : p.kind <;> simp only [hk] at hm <;> simpa using hm
  · have hbeq : (p.color == s.turn) = false := by
      cases h : (p.color == s.turn)
      · rfl
      · exact absurd ((color_beq_true_iff _ _).mp h) hc
    simp [hbeq] at hm

end LdltChess
