import Std
import Init.Omega
import LdltChess.Basic
import LdltChess.Rules
import LdltChess.Wire

/-!
# Representation invariants, piece counts, and reachable-state invariants

The Lean model stores squares as `Fin 64` and pieces as typed `Color ×
PieceKind` values, so malformed byte encodings cannot be represented.  This
module records the raw-byte well-formedness theorem, board count lemmas,
king uniqueness, history bounds, and the reachable-state invariant.
-/

namespace LdltChess

/-- The 13 valid encoded piece bytes used by the Rust crate. -/
def validPieceBytes : List UInt8 :=
  [0, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22]

theorem encodedPiece_valid (p : Option Piece) : pieceByte p ∈ validPieceBytes := by
  cases p with
  | none => decide
  | some pt =>
      cases pt with
      | mk c k =>
          cases c <;> cases k <;> decide

/-- Every generated move endpoint is a bounded board square. -/
theorem move_endpoints_in_bounds (m : ChessMove) :
    m.fromSq.val < 64 ∧ m.toSq.val < 64 :=
  ⟨m.fromSq.isLt, m.toSq.isLt⟩

-- ---------------------------------------------------------------------------
-- Counting pieces on a board
-- ---------------------------------------------------------------------------

/-- Count squares satisfying a predicate on their occupant. -/
def countPieces (p : Option Piece → Bool) (b : Board) : Nat :=
  (List.finRange 64).countP (fun sq => p (b sq))

def countColor (b : Board) (c : Color) : Nat :=
  countPieces (fun x => isPieceColor x c) b

def countColoredKind (b : Board) (c : Color) (k : PieceKind) : Nat :=
  countPieces (fun x => isColoredKind x c k) b

def totalPieces (b : Board) : Nat :=
  countPieces (fun x => x.isSome) b

def kingCount (b : Board) (c : Color) : Nat :=
  countColoredKind b c .king

theorem countP_update_aux {α : Type _} [DecidableEq α] (l : List α) (a : α)
    (nd : l.Nodup) (hm : a ∈ l) (f : α → Bool) (newVal : Bool) :
    l.countP (fun x => if x = a then newVal else f x) =
      (if newVal then 1 else 0) +
      l.countP (fun x => if x = a then false else f x) := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp nd
      have hxnot := hnd.1
      have ndxs := hnd.2
      rw [List.countP_cons, List.countP_cons]
      by_cases hx : x = a
      · subst hx
        have h1 : xs.countP (fun y => if y = x then newVal else f y) =
            xs.countP f := by
          apply List.countP_congr
          intro y hy
          have hyx : y ≠ x := fun h => hxnot (h ▸ hy)
          simp [hyx]
        have h2 : xs.countP (fun y => if y = x then false else f y) =
            xs.countP f := by
          apply List.countP_congr
          intro y hy
          have hyx : y ≠ x := fun h => hxnot (h ▸ hy)
          simp [hyx]
        rw [h1, h2]
        simp
        omega
      · have hmemxs : a ∈ xs := by
          cases List.mem_cons.mp hm with
          | inl h => exact absurd h.symm hx
          | inr h => exact h
        have ih' := ih ndxs hmemxs
        rw [ih']
        simp [hx]
        omega

theorem countPieces_set (b : Board) (sq : Square) (v : Option Piece)
    (p : Option Piece → Bool) :
    countPieces p (Board.set b sq v) =
      (if p v then 1 else 0) +
      (List.finRange 64).countP (fun s => if s = sq then false else p (b s)) := by
  unfold countPieces
  have hpred : (fun s => p (Board.set b sq v s)) =
      (fun s => if s = sq then p v else p (b s)) := by
    funext s
    unfold Board.set
    by_cases h : s = sq <;> simp [h]
  rw [hpred]
  exact countP_update_aux (List.finRange 64) sq (List.nodup_finRange 64)
    (List.mem_finRange sq) (fun s => p (b s)) (p v)

theorem countPieces_at_add_remove (b : Board) (sq : Square)
    (p : Option Piece → Bool) :
    countPieces p b =
      (if p (b sq) then 1 else 0) +
      (List.finRange 64).countP (fun s => if s = sq then false else p (b s)) := by
  unfold countPieces
  have hpred : (fun s => p (b s)) =
      (fun s => if s = sq then p (b sq) else p (b s)) := by
    funext s
    by_cases h : s = sq <;> simp [h]
  rw [hpred]
  exact countP_update_aux (List.finRange 64) sq (List.nodup_finRange 64)
    (List.mem_finRange sq) (fun s => p (b s)) (p (b sq))

theorem initial_white_pieces : countColor initialBoard .white = 16 := by
  decide

theorem initial_black_pieces : countColor initialBoard .black = 16 := by
  decide

theorem initial_total_pieces : totalPieces initialBoard = 32 := by
  decide

theorem initial_white_king_count : kingCount initialBoard .white = 1 := by
  decide

theorem initial_black_king_count : kingCount initialBoard .black = 1 := by
  decide

-- ---------------------------------------------------------------------------
-- Boolean equality helpers and king uniqueness
-- ---------------------------------------------------------------------------

theorem color_beq_true_iff (a b : Color) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem pieceKind_beq_true_iff (a b : PieceKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

@[simp] theorem isColoredKind_self (c : Color) (k : PieceKind) :
    isColoredKind (some ⟨c, k⟩) c k = true := by
  simp [isColoredKind]

@[simp] theorem isPieceColor_self (c : Color) :
    isPieceColor (some ⟨c, .king⟩) c = true := by
  simp [isPieceColor]

theorem isColoredKind_eq_true_iff (p : Option Piece) (c : Color) (k : PieceKind) :
    isColoredKind p c k = true ↔
      ∃ q : Piece, p = some q ∧ q.color = c ∧ q.kind = k := by
  cases p with
  | none => simp [isColoredKind]
  | some q =>
      simp only [isColoredKind, Bool.and_eq_true, color_beq_true_iff,
        pieceKind_beq_true_iff]
      constructor
      · rintro ⟨hc, hk⟩
        exact ⟨q, rfl, hc, hk⟩
      · rintro ⟨q', hq, hc, hk⟩
        injection hq with hq
        subst hq
        exact ⟨hc, hk⟩

theorem isPieceColor_eq_true_iff (p : Option Piece) (c : Color) :
    isPieceColor p c = true ↔ ∃ q : Piece, p = some q ∧ q.color = c := by
  cases p with
  | none => simp [isPieceColor]
  | some q =>
      simp only [isPieceColor, color_beq_true_iff]
      constructor
      · intro h; exact ⟨q, rfl, h⟩
      · rintro ⟨q', hq, hc⟩; injection hq with hq; subst hq; exact hc

theorem isColoredKind_eq_true_king (b : Board) (c : Color) (sq : Square) :
    isColoredKind (b sq) c .king = true ↔ b sq = some ⟨c, .king⟩ := by
  rw [isColoredKind_eq_true_iff]
  constructor
  · rintro ⟨q, hq, hc, hk⟩
    cases q with
    | mk qc qk =>
        simp only at hc hk
        rw [hq, hc, hk]
  · intro h
    exact ⟨⟨c, .king⟩, h, rfl, rfl⟩

def IsKingAt (b : Board) (c : Color) (sq : Square) : Prop :=
  b sq = some ⟨c, .king⟩

def UniqueKing (b : Board) (c : Color) : Prop :=
  ∃ k, IsKingAt b c k ∧ ∀ k', IsKingAt b c k' → k' = k

theorem findKingAux_spec (b : Board) (c : Color) :
    ∀ l : List Square,
      findKingAux b c l = none ∨
        ∃ k, findKingAux b c l = some k ∧ IsKingAt b c k
  | [] => Or.inl rfl
  | sq :: rest => by
      unfold findKingAux
      by_cases h : isColoredKind (b sq) c .king = true
      · have hk := (isColoredKind_eq_true_king b c sq).mp h
        simp [hk]
        exact hk
      · simp [h]
        exact findKingAux_spec b c rest

theorem findKing_spec (b : Board) (c : Color) :
    findKing b c = none ∨ ∃ k, findKing b c = some k ∧ IsKingAt b c k :=
  findKingAux_spec b c (List.finRange 64)

theorem findKingAux_eq_some_of_unique (b : Board) (c : Color) (k : Square)
    (hking : IsKingAt b c k) (huniq : ∀ k', IsKingAt b c k' → k' = k) :
    ∀ l : List Square, k ∈ l → findKingAux b c l = some k
  | [], hmem => by cases hmem
  | x :: xs, hmem => by
      unfold findKingAux
      by_cases hx : x = k
      · subst hx
        have hk : isColoredKind (b x) c .king = true :=
          (isColoredKind_eq_true_king b c x).mpr hking
        simp [hk]
      · have hxNotKing : isColoredKind (b x) c .king = false := by
          cases hval : isColoredKind (b x) c .king
          · rfl
          · have hk' : IsKingAt b c x :=
              (isColoredKind_eq_true_king b c x).mp hval
            exact absurd (huniq x hk') hx
        simp [hxNotKing]
        have hmemxs : k ∈ xs := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm hx
          | inr h => exact h
        exact findKingAux_eq_some_of_unique b c k hking huniq xs hmemxs

theorem findKing_eq_some_of_unique (b : Board) (c : Color) (k : Square)
    (hking : IsKingAt b c k) (huniq : ∀ k', IsKingAt b c k' → k' = k) :
    findKing b c = some k :=
  findKingAux_eq_some_of_unique b c k hking huniq (List.finRange 64)
    (List.mem_finRange k)

theorem uniqueKing_findKing (b : Board) (c : Color) (hu : UniqueKing b c) :
    findKing b c = some hu.choose :=
  findKing_eq_some_of_unique b c hu.choose hu.choose_spec.1 hu.choose_spec.2

theorem uniqueKing_kingAt (b : Board) (c : Color) (hu : UniqueKing b c) :
    IsKingAt b c hu.choose := hu.choose_spec.1

-- ---------------------------------------------------------------------------
-- Reachable-state invariant
-- ---------------------------------------------------------------------------

/-- History counters stay within the Rust `u16` saturation bound. -/
def HistoryInv (s : State) : Prop :=
  s.halfmoveClock ≤ 65535 ∧ s.fullmoveNumber ≤ 65535 ∧ 1 ≤ s.fullmoveNumber

/-- Captured-pawn square for an en-passant target on `sq` and side to move. -/
def epCapturedSquare (turn : Color) (sq : Square) : Option Square :=
  let f : Int := Int.ofNat (squareFile sq)
  let r : Int := Int.ofNat (squareRank sq)
  if turn == .white then intCoordToSquare f (r - 1)
  else intCoordToSquare f (r + 1)

/-- En-passant target square is empty. -/
def EnPassantEmptyInv (s : State) : Prop :=
  ∀ sq, s.enPassant = some sq → s.board sq = none

/-- En-passant target has an opponent pawn on the captured square. -/
def EnPassantCapturedInv (s : State) : Prop :=
  ∀ sq, s.enPassant = some sq →
    ∃ cSq : Square, ∃ p : Piece,
      epCapturedSquare s.turn sq = some cSq ∧
      s.board cSq = some p ∧ p.color = s.turn.opponent ∧ p.kind = .pawn

/-- Reachable states have unique kings, safe non-moving king, bounded history,
and well-formed en-passant target/captured-pawn invariants. -/
structure StateInv (s : State) : Prop where
  whiteKing : UniqueKing s.board .white
  blackKing : UniqueKing s.board .black
  opponentNotInCheck : isInCheck s s.turn.opponent = false
  history : HistoryInv s
  enPassantEmpty : EnPassantEmptyInv s
  enPassantCaptured : EnPassantCapturedInv s

theorem State.new_history : HistoryInv State.new := by
  unfold HistoryInv State.new
  decide

theorem State.new_enPassantEmpty : EnPassantEmptyInv State.new := by
  unfold EnPassantEmptyInv State.new
  intro sq h
  cases h

theorem State.new_enPassantCaptured : EnPassantCapturedInv State.new := by
  unfold EnPassantCapturedInv State.new
  intro sq h
  cases h

theorem initial_white_king_at : IsKingAt initialBoard .white 4 := by
  unfold IsKingAt
  decide

theorem initial_black_king_at : IsKingAt initialBoard .black 60 := by
  unfold IsKingAt
  decide

theorem initial_white_king_unique :
    ∀ k' : Square, IsKingAt initialBoard .white k' → k' = 4 := by
  intro k' hk'
  have hkbool : isColoredKind (initialBoard k') .white .king = true :=
    (isColoredKind_eq_true_king initialBoard .white k').mpr hk'
  have hAll :
      (List.finRange 64).all
        (fun s => !isColoredKind (initialBoard s) .white .king || (s == 4)) = true := by
    decide
  have htrue := (List.all_eq_true.mp hAll) k' (List.mem_finRange k')
  simp [hkbool] at htrue
  simpa using htrue

theorem initial_black_king_unique :
    ∀ k' : Square, IsKingAt initialBoard .black k' → k' = 60 := by
  intro k' hk'
  have hkbool : isColoredKind (initialBoard k') .black .king = true :=
    (isColoredKind_eq_true_king initialBoard .black k').mpr hk'
  have hAll :
      (List.finRange 64).all
        (fun s => !isColoredKind (initialBoard s) .black .king || (s == 60)) = true := by
    decide
  have htrue := (List.all_eq_true.mp hAll) k' (List.mem_finRange k')
  simp [hkbool] at htrue
  simpa using htrue

theorem State.new_whiteKing : UniqueKing State.new.board .white :=
  ⟨4, initial_white_king_at, initial_white_king_unique⟩

theorem State.new_blackKing : UniqueKing State.new.board .black :=
  ⟨60, initial_black_king_at, initial_black_king_unique⟩

theorem State.new_opponentNotInCheck :
    isInCheck State.new State.new.turn.opponent = false := by
  decide

theorem State.new_inv : StateInv State.new where
  whiteKing := State.new_whiteKing
  blackKing := State.new_blackKing
  opponentNotInCheck := State.new_opponentNotInCheck
  history := State.new_history
  enPassantEmpty := State.new_enPassantEmpty
  enPassantCaptured := State.new_enPassantCaptured

end LdltChess
