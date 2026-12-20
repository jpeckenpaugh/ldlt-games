import Std
import Init.Omega
import LdltChess.Basic
import LdltChess.Rules
import LdltChess.Invariants
import LdltChess.MoveProofs

/-!
# Attack correspondence proofs

This module connects pseudo-legal move generation back to the executable
`isSquareAttacked` predicate: any pseudo-legal move that targets an opponent
piece must originate from a piece that attacks the destination square.  The
slider case gives an explicit reverse-ray proof; pawn, knight, and king cases
are direct coordinate constructions.
-/

namespace LdltChess

-- ---------------------------------------------------------------------------
-- Ray coordinates
-- ---------------------------------------------------------------------------

/-- Coordinates reached after `n` steps from `(f, r)` in direction `(df, dr)`. -/
def rayCoord (f r df dr : Int) : Nat → Int × Int
  | 0 => (f, r)
  | n + 1 =>
      let p := rayCoord f r df dr n
      (p.1 + df, p.2 + dr)

theorem rayCoord_zero (f r df dr : Int) :
    rayCoord f r df dr 0 = (f, r) := rfl

theorem rayCoord_succ (f r df dr : Int) (n : Nat) :
    rayCoord f r df dr (n + 1) =
      let p := rayCoord f r df dr n
      (p.1 + df, p.2 + dr) := rfl

theorem rayCoord_shift_start (f r df dr : Int) (n : Nat) :
    rayCoord (f + df) (r + dr) df dr n = rayCoord f r df dr (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [rayCoord_succ, rayCoord_succ]
      rw [ih]

theorem rayCoord_back (f r df dr : Int) (k : Nat) :
    let p := rayCoord f r df dr (k + 1)
    (p.1 - df, p.2 - dr) = rayCoord f r df dr k := by
  have h : rayCoord f r df dr (k + 1) =
      let q := rayCoord f r df dr k
      (q.1 + df, q.2 + dr) := rfl
  rw [h]
  simp only
  cases hq : rayCoord f r df dr k with
  | mk x y =>
      simp only [Prod.mk.injEq]
      constructor <;> omega

theorem intCoordToSquare_eq_file_rank {f r : Int} {sq : Square}
    (h : intCoordToSquare f r = some sq) :
    f = Int.ofNat (squareFile sq) ∧ r = Int.ofNat (squareRank sq) := by
  have hb := intCoordToSquare_some_bounds h
  have hf := intCoordToSquare_some_file h
  have hr := intCoordToSquare_some_rank h
  constructor
  · rw [hf]
    exact (Int.toNat_of_nonneg hb.1).symm
  · rw [hr]
    exact (Int.toNat_of_nonneg hb.2.2.1).symm

theorem intCoordToSquare_back {src dest : Square} {df dr : Int}
    (h : intCoordToSquare (Int.ofNat (squareFile src) + df)
      (Int.ofNat (squareRank src) + dr) = some dest) :
    intCoordToSquare (Int.ofNat (squareFile dest) + (-df))
      (Int.ofNat (squareRank dest) + (-dr)) = some src := by
  have hfr := intCoordToSquare_eq_file_rank h
  have hsrcI : intCoordToSquare (Int.ofNat (squareFile src))
      (Int.ofNat (squareRank src)) = some src := by
    simpa [coordToSquare] using coordToSquare_file_rank src
  have hfEq := (intCoordToSquare_eq_file_rank hsrcI).1
  have hrEq := (intCoordToSquare_eq_file_rank hsrcI).2
  have hf : Int.ofNat (squareFile dest) + (-df) = Int.ofNat (squareFile src) := by
    have := hfr.1
    omega
  have hr : Int.ofNat (squareRank dest) + (-dr) = Int.ofNat (squareRank src) := by
    have := hfr.2
    omega
  rw [hf, hr]
  exact hsrcI

-- ---------------------------------------------------------------------------
-- Path extraction from rayMoves membership
-- ---------------------------------------------------------------------------

theorem rayMoves_mem_path (s : State) (fromSq : Square) :
    ∀ (f r df dr : Int) (fuel : Nat) (m : ChessMove),
      m ∈ rayMoves s fromSq f r df dr fuel →
      ∃ k, 1 ≤ k ∧ k ≤ fuel ∧
        intCoordToSquare (rayCoord f r df dr k).1
          (rayCoord f r df dr k).2 = some m.toSq ∧
        (∀ j, 1 ≤ j → j < k →
          ∃ sq : Square,
            intCoordToSquare (rayCoord f r df dr j).1
              (rayCoord f r df dr j).2 = some sq ∧
            s.board sq = none) := by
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
        rcases hmstep with ⟨hb, hnow | htail⟩ | ⟨tp, hb, hc, hmcap⟩
        · subst hnow
          refine ⟨1, by decide, by omega, ?_, ?_⟩
          · simpa [rayCoord, mkMove] using hcoord
          · intro j hj hjlt
            omega
        · obtain ⟨k, hk1, hkfuel, hkcoord, hkclear⟩ :=
            ih (f + df) (r + dr) m htail
          refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
          · rw [← rayCoord_shift_start f r df dr k]
            exact hkcoord
          · intro j hj1 hjlt
            cases j with
            | zero => omega
            | succ j' =>
                cases j' with
                | zero =>
                    refine ⟨dest, ?_, hb⟩
                    simpa [rayCoord] using hcoord
                | succ j'' =>
                    have hj'1 : 1 ≤ j'' + 1 := by omega
                    have hj'lt : j'' + 1 < k := by omega
                    obtain ⟨sq, hsq, hnone⟩ := hkclear (j'' + 1) hj'1 hj'lt
                    refine ⟨sq, ?_, hnone⟩
                    have hidx : j'' + 2 = (j'' + 1) + 1 := by omega
                    rw [hidx, ← rayCoord_shift_start f r df dr (j'' + 1)]
                    exact hsq
        · subst hmcap
          refine ⟨1, by decide, by omega, ?_, ?_⟩
          · simpa [rayCoord, mkMove] using hcoord
          · intro j hj hjlt
            omega


theorem slideAttackedAux_succ (board : Board) (f r df dr : Int)
    (attacker : Color) (diagonal : Bool) (fuel : Nat) :
    slideAttackedAux board f r df dr attacker diagonal (fuel + 1) =
      match intCoordToSquare (f + df) (r + dr) with
      | none => false
      | some sq =>
          match board sq with
          | none => slideAttackedAux board (f + df) (r + dr) df dr attacker diagonal fuel
          | some _ =>
              if diagonal then isDiagSlider (board sq) attacker
              else isOrthoSlider (board sq) attacker := rfl

theorem slideAttackedAux_extend_back (board : Board) (f r df dr : Int)
    (attacker : Color) (diagonal : Bool) (fuel : Nat) (next : Square)
    (hcoord : intCoordToSquare (f + df) (r + dr) = some next)
    (hempty : board next = none)
    (hrec : slideAttackedAux board (f + df) (r + dr) df dr attacker diagonal fuel = true) :
    slideAttackedAux board f r df dr attacker diagonal (fuel + 1) = true := by
  rw [slideAttackedAux_succ, hcoord]
  simp [hempty, hrec]

theorem slideAttackedAux_back_slider (board : Board) (f r df dr : Int)
    (attacker : Color) (diagonal : Bool) (src : Square)
    (hsrcCoord : intCoordToSquare f r = some src)
    (hslider : (if diagonal then isDiagSlider (board src) attacker
                else isOrthoSlider (board src) attacker) = true) :
    ∀ k extra, 1 ≤ k →
      (∀ j, 1 ≤ j → j < k →
        ∃ sq : Square,
          intCoordToSquare (rayCoord f r df dr j).1
            (rayCoord f r df dr j).2 = some sq ∧
          board sq = none) →
      slideAttackedAux board (rayCoord f r df dr k).1
        (rayCoord f r df dr k).2 (-df) (-dr) attacker diagonal (extra + k) = true := by
  intro k
  induction k with
  | zero =>
      intro extra hk1 _
      omega
  | succ k ih =>
      intro extra hk1 hclear
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : rayCoord f r df dr 1 = (f + df, r + dr) := rfl
        rw [h1]
        have hnext : intCoordToSquare ((f + df) + (-df)) ((r + dr) + (-dr)) =
            some src := by
          have hf : (f + df) + (-df) = f := by omega
          have hr : (r + dr) + (-dr) = r := by omega
          rw [hf, hr, hsrcCoord]
        have hfuel : extra + 1 = extra + 1 := rfl
        change slideAttackedAux board (f + df) (r + dr) (-df) (-dr) attacker diagonal
          (extra + 1) = true
        rw [show extra + 1 = extra + 1 from rfl]
        rw [slideAttackedAux_succ, hnext]
        cases hb : board src with
        | none =>
            rw [hb] at hslider
            cases hd : diagonal <;> simp [isDiagSlider, isOrthoSlider, hd] at hslider
        | some q =>
            rw [hb] at hslider
            simpa [hb] using hslider
      · have hkpos : 1 ≤ k := by omega
        have hclearPrev : ∀ j, 1 ≤ j → j < k →
            ∃ sq : Square,
              intCoordToSquare (rayCoord f r df dr j).1
                (rayCoord f r df dr j).2 = some sq ∧
              board sq = none := by
          intro j hj1 hjlt
          exact hclear j hj1 (by omega)
        have hprev := ih extra hkpos hclearPrev
        have hstep := hclear k hkpos (by omega)
        obtain ⟨sqk, hsqkCoord, hsqkEmpty⟩ := hstep
        have hback := rayCoord_back f r df dr k
        have hcur : rayCoord f r df dr (k + 1) =
            let q := rayCoord f r df dr k
            (q.1 + df, q.2 + dr) := rfl
        have hf : (rayCoord f r df dr (k + 1)).1 + (-df) =
            (rayCoord f r df dr k).1 := by
          rw [hcur]; simp only; omega
        have hr : (rayCoord f r df dr (k + 1)).2 + (-dr) =
            (rayCoord f r df dr k).2 := by
          rw [hcur]; simp only; omega
        have hcoord : intCoordToSquare
            ((rayCoord f r df dr (k + 1)).1 + (-df))
            ((rayCoord f r df dr (k + 1)).2 + (-dr)) = some sqk := by
          rw [hf, hr]
          exact hsqkCoord
        have hprev' : slideAttackedAux board
            ((rayCoord f r df dr (k + 1)).1 + (-df))
            ((rayCoord f r df dr (k + 1)).2 + (-dr))
            (-df) (-dr) attacker diagonal (extra + k) = true := by
          rw [hf, hr]
          exact hprev
        have hrec := slideAttackedAux_extend_back board
          (rayCoord f r df dr (k + 1)).1 (rayCoord f r df dr (k + 1)).2
          (-df) (-dr) attacker diagonal (extra + k) sqk hcoord hsqkEmpty hprev'
        have hfuel : extra + (k + 1) = (extra + k) + 1 := by omega
        rw [hfuel]
        exact hrec


-- ---------------------------------------------------------------------------
-- Direction list symmetry
-- ---------------------------------------------------------------------------

theorem orthoDirs_neg_mem {d : Int × Int} (hd : d ∈ orthoDirs) :
    (-d.1, -d.2) ∈ orthoDirs := by
  have hall : orthoDirs.all (fun e => decide ((-e.1, -e.2) ∈ orthoDirs)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) d hd)

theorem diagDirs_neg_mem {d : Int × Int} (hd : d ∈ diagDirs) :
    (-d.1, -d.2) ∈ diagDirs := by
  have hall : diagDirs.all (fun e => decide ((-e.1, -e.2) ∈ diagDirs)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) d hd)

theorem isOrthoSlider_some_true {p : Piece} {c : Color}
    (hc : p.color = c) (hk : p.kind = .rook ∨ p.kind = .queen) :
    isOrthoSlider (some p) c = true := by
  rcases hk with hk | hk <;> simp [isOrthoSlider, hc, hk]

theorem isDiagSlider_some_true {p : Piece} {c : Color}
    (hc : p.color = c) (hk : p.kind = .bishop ∨ p.kind = .queen) :
    isDiagSlider (some p) c = true := by
  rcases hk with hk | hk <;> simp [isDiagSlider, hc, hk]

theorem isSquareAttacked_of_ortho (board : Board) (sq : Square) (attacker : Color)
    (df dr : Int) (hd : (df, dr) ∈ orthoDirs)
    (hslide : slideAttackedAux board (Int.ofNat (squareFile sq))
      (Int.ofNat (squareRank sq)) df dr attacker false 7 = true) :
    isSquareAttacked board sq attacker = true := by
  have hortho : orthoAttacks board sq attacker = true := by
    unfold orthoAttacks
    exact List.any_eq_true.mpr ⟨(df, dr), hd, hslide⟩
  unfold isSquareAttacked
  simp [hortho]

theorem isSquareAttacked_of_diag (board : Board) (sq : Square) (attacker : Color)
    (df dr : Int) (hd : (df, dr) ∈ diagDirs)
    (hslide : slideAttackedAux board (Int.ofNat (squareFile sq))
      (Int.ofNat (squareRank sq)) df dr attacker true 7 = true) :
    isSquareAttacked board sq attacker = true := by
  have hdiag : diagAttacks board sq attacker = true := by
    unfold diagAttacks
    exact List.any_eq_true.mpr ⟨(df, dr), hd, hslide⟩
  unfold isSquareAttacked
  simp [hdiag]

theorem rayMoves_ortho_capture_attacked (s : State) (fromSq : Square) (p : Piece)
    (hsrc : s.board fromSq = some p)
    (hkind : p.kind = .rook ∨ p.kind = .queen)
    (dir : Int × Int) (hdir : dir ∈ orthoDirs) (m : ChessMove)
    (hm : m ∈ rayMoves s fromSq
      (Int.ofNat (squareFile fromSq)) (Int.ofNat (squareRank fromSq))
      dir.1 dir.2 7) :
    isSquareAttacked s.board m.toSq p.color = true := by
  obtain ⟨k, hk1, hk7, hkcoord, hkclear⟩ :=
    rayMoves_mem_path s fromSq _ _ dir.1 dir.2 7 m hm
  have hsrcCoord : intCoordToSquare (Int.ofNat (squareFile fromSq))
      (Int.ofNat (squareRank fromSq)) = some fromSq := by
    simpa [coordToSquare] using coordToSquare_file_rank fromSq
  have hslider : (if false then isDiagSlider (s.board fromSq) p.color
      else isOrthoSlider (s.board fromSq) p.color) = true := by
    simp only [Bool.false_eq_true, ite_false]
    rw [hsrc]
    exact isOrthoSlider_some_true rfl hkind
  have hback := slideAttackedAux_back_slider s.board
    (Int.ofNat (squareFile fromSq)) (Int.ofNat (squareRank fromSq))
    dir.1 dir.2 p.color false fromSq hsrcCoord hslider k (7 - k) hk1 hkclear
  have hfuel : (7 - k) + k = 7 := by omega
  have hcoordEq := intCoordToSquare_eq_file_rank hkcoord
  rw [hcoordEq.1, hcoordEq.2, hfuel] at hback
  have hdir' : (-dir.1, -dir.2) ∈ orthoDirs := orthoDirs_neg_mem hdir
  exact isSquareAttacked_of_ortho s.board m.toSq p.color
    (-dir.1) (-dir.2) hdir' hback

theorem rayMoves_diag_capture_attacked (s : State) (fromSq : Square) (p : Piece)
    (hsrc : s.board fromSq = some p)
    (hkind : p.kind = .bishop ∨ p.kind = .queen)
    (dir : Int × Int) (hdir : dir ∈ diagDirs) (m : ChessMove)
    (hm : m ∈ rayMoves s fromSq
      (Int.ofNat (squareFile fromSq)) (Int.ofNat (squareRank fromSq))
      dir.1 dir.2 7) :
    isSquareAttacked s.board m.toSq p.color = true := by
  obtain ⟨k, hk1, hk7, hkcoord, hkclear⟩ :=
    rayMoves_mem_path s fromSq _ _ dir.1 dir.2 7 m hm
  have hsrcCoord : intCoordToSquare (Int.ofNat (squareFile fromSq))
      (Int.ofNat (squareRank fromSq)) = some fromSq := by
    simpa [coordToSquare] using coordToSquare_file_rank fromSq
  have hslider : (if true then isDiagSlider (s.board fromSq) p.color
      else isOrthoSlider (s.board fromSq) p.color) = true := by
    simp only [ite_true]
    rw [hsrc]
    exact isDiagSlider_some_true rfl hkind
  have hback := slideAttackedAux_back_slider s.board
    (Int.ofNat (squareFile fromSq)) (Int.ofNat (squareRank fromSq))
    dir.1 dir.2 p.color true fromSq hsrcCoord hslider k (7 - k) hk1 hkclear
  have hfuel : (7 - k) + k = 7 := by omega
  have hcoordEq := intCoordToSquare_eq_file_rank hkcoord
  rw [hcoordEq.1, hcoordEq.2, hfuel] at hback
  have hdir' : (-dir.1, -dir.2) ∈ diagDirs := diagDirs_neg_mem hdir
  exact isSquareAttacked_of_diag s.board m.toSq p.color
    (-dir.1) (-dir.2) hdir' hback


theorem knightDeltas_neg_mem {d : Int × Int} (hd : d ∈ knightDeltas) :
    (-d.1, -d.2) ∈ knightDeltas := by
  have hall : knightDeltas.all (fun e => decide ((-e.1, -e.2) ∈ knightDeltas)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) d hd)

theorem kingDeltas_neg_mem {d : Int × Int} (hd : d ∈ kingDeltas) :
    (-d.1, -d.2) ∈ kingDeltas := by
  have hall : kingDeltas.all (fun e => decide ((-e.1, -e.2) ∈ kingDeltas)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) d hd)

theorem isSquareAttacked_of_knight_back (board : Board) (dest : Square)
    (attacker : Color) (df dr : Int) (hd : (df, dr) ∈ knightDeltas)
    (src : Square)
    (hsrc : isColoredKind (board src) attacker .knight = true)
    (hback : intCoordToSquare (Int.ofNat (squareFile dest) + df)
      (Int.ofNat (squareRank dest) + dr) = some src) :
    isSquareAttacked board dest attacker = true := by
  have hknight : knightAttacks board dest attacker = true := by
    unfold knightAttacks
    apply List.any_eq_true.mpr
    refine ⟨(df, dr), hd, ?_⟩
    dsimp only
    rw [hback]
    exact hsrc
  unfold isSquareAttacked
  simp [hknight]

theorem isSquareAttacked_of_king_back (board : Board) (dest : Square)
    (attacker : Color) (df dr : Int) (hd : (df, dr) ∈ kingDeltas)
    (src : Square)
    (hsrc : isColoredKind (board src) attacker .king = true)
    (hback : intCoordToSquare (Int.ofNat (squareFile dest) + df)
      (Int.ofNat (squareRank dest) + dr) = some src) :
    isSquareAttacked board dest attacker = true := by
  have hking : kingAttacks board dest attacker = true := by
    unfold kingAttacks
    apply List.any_eq_true.mpr
    refine ⟨(df, dr), hd, ?_⟩
    dsimp only
    rw [hback]
    exact hsrc
  unfold isSquareAttacked
  simp [hking]

theorem pawnAttacks_of_back (board : Board) (dest : Square) (attacker : Color)
    (df : Int) (hdf : df = -1 ∨ df = 1) (src : Square)
    (hsrc : isColoredKind (board src) attacker .pawn = true)
    (hback : intCoordToSquare (Int.ofNat (squareFile dest) + df)
      (if attacker = .white then Int.ofNat (squareRank dest) - 1
       else Int.ofNat (squareRank dest) + 1) = some src) :
    pawnAttacks board dest attacker = true := by
  unfold pawnAttacks
  cases attacker with
  | white =>
      have hbeq : (Color.white == Color.white) = true := by decide
      simp only [hbeq, ite_true]
      have hbackW : intCoordToSquare (Int.ofNat (squareFile dest) + df)
          (Int.ofNat (squareRank dest) - 1) = some src := by
        simpa using hback
      rcases hdf with rfl | rfl
      · have hbackl : intCoordToSquare (Int.ofNat (squareFile dest) - 1)
            (Int.ofNat (squareRank dest) - 1) = some src := by
          rw [show Int.ofNat (squareFile dest) - 1 =
              Int.ofNat (squareFile dest) + (-1 : Int) by omega]
          exact hbackW
        have hb := intCoordToSquare_some_bounds hbackl
        have hpos : (0 : Int) < Int.ofNat (squareFile dest) := by omega
        have hcond : (decide ((0 : Int) ≤ Int.ofNat (squareRank dest) - 1) &&
            decide (Int.ofNat (squareRank dest) - 1 < 8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        have hkind : isColoredKind
            (match intCoordToSquare (Int.ofNat (squareFile dest) - 1)
                (Int.ofNat (squareRank dest) - 1) with
             | some s => board s | none => none) Color.white .pawn = true := by
          rw [hbackl]
          exact hsrc
        simp only [hcond, ite_true, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl ⟨hpos, hkind⟩
      · have hbackr : intCoordToSquare (Int.ofNat (squareFile dest) + 1)
            (Int.ofNat (squareRank dest) - 1) = some src := by
          simpa using hbackW
        have hb := intCoordToSquare_some_bounds hbackr
        have hflt : Int.ofNat (squareFile dest) < 7 := by omega
        have hcond : (decide ((0 : Int) ≤ Int.ofNat (squareRank dest) - 1) &&
            decide (Int.ofNat (squareRank dest) - 1 < 8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        have hkind : isColoredKind
            (match intCoordToSquare (Int.ofNat (squareFile dest) + 1)
                (Int.ofNat (squareRank dest) - 1) with
             | some s => board s | none => none) Color.white .pawn = true := by
          rw [hbackr]
          exact hsrc
        simp only [hcond, ite_true, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inr ⟨hflt, hkind⟩
  | black =>
      have hbeq : (Color.black == Color.white) = false := by decide
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have hbackB : intCoordToSquare (Int.ofNat (squareFile dest) + df)
          (Int.ofNat (squareRank dest) + 1) = some src := by
        simpa using hback
      rcases hdf with rfl | rfl
      · have hbackl : intCoordToSquare (Int.ofNat (squareFile dest) - 1)
            (Int.ofNat (squareRank dest) + 1) = some src := by
          rw [show Int.ofNat (squareFile dest) - 1 =
              Int.ofNat (squareFile dest) + (-1 : Int) by omega]
          exact hbackB
        have hb := intCoordToSquare_some_bounds hbackl
        have hpos : (0 : Int) < Int.ofNat (squareFile dest) := by omega
        have hcond : (decide ((0 : Int) ≤ Int.ofNat (squareRank dest) + 1) &&
            decide (Int.ofNat (squareRank dest) + 1 < 8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        have hkind : isColoredKind
            (match intCoordToSquare (Int.ofNat (squareFile dest) - 1)
                (Int.ofNat (squareRank dest) + 1) with
             | some s => board s | none => none) Color.black .pawn = true := by
          rw [hbackl]
          exact hsrc
        simp only [hcond, ite_true, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl ⟨hpos, hkind⟩
      · have hbackr : intCoordToSquare (Int.ofNat (squareFile dest) + 1)
            (Int.ofNat (squareRank dest) + 1) = some src := by
          simpa using hbackB
        have hb := intCoordToSquare_some_bounds hbackr
        have hflt : Int.ofNat (squareFile dest) < 7 := by omega
        have hcond : (decide ((0 : Int) ≤ Int.ofNat (squareRank dest) + 1) &&
            decide (Int.ofNat (squareRank dest) + 1 < 8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        have hkind : isColoredKind
            (match intCoordToSquare (Int.ofNat (squareFile dest) + 1)
                (Int.ofNat (squareRank dest) + 1) with
             | some s => board s | none => none) Color.black .pawn = true := by
          rw [hbackr]
          exact hsrc
        simp only [hcond, ite_true, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inr ⟨hflt, hkind⟩

theorem isSquareAttacked_of_pawn_back (board : Board) (dest : Square)
    (attacker : Color) (df : Int) (hdf : df = -1 ∨ df = 1)
    (src : Square)
    (hsrc : isColoredKind (board src) attacker .pawn = true)
    (hback : intCoordToSquare (Int.ofNat (squareFile dest) + df)
      (if attacker = .white then Int.ofNat (squareRank dest) - 1
       else Int.ofNat (squareRank dest) + 1) = some src) :
    isSquareAttacked board dest attacker = true := by
  have hpawn := pawnAttacks_of_back board dest attacker df hdf src hsrc hback
  unfold isSquareAttacked
  simp [hpawn]


theorem pawnMoves_noncapture_target_none (s : State) (sq : Square) :
    ∀ m ∈ pawnMoves s sq, m.isCapture = false → s.board m.toSq = none := by
  unfold pawnMoves
  simp only [List.forall_mem_append, forall_mem_map_iff,
    List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp_all [mkMove]

theorem pawnMoves_capture_step (s : State) (sq : Square) :
    ∀ m ∈ pawnMoves s sq, m.isCapture = true → m.isEnPassant = false →
      ∃ df : Int, (df = -1 ∨ df = 1) ∧
        intCoordToSquare (Int.ofNat (squareFile sq) + df)
          (if (s.turn == .white) then Int.ofNat (squareRank sq) + 1
           else Int.ofNat (squareRank sq) - 1) = some m.toSq := by
  unfold pawnMoves
  simp only [List.forall_mem_append, forall_mem_map_iff,
    List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp_all [mkMove]
  constructor
  · intro a hcoord _ hpromo _ _
    left
    rwa [hpromo] at hcoord
  · intro a hcoord _ hpromo _ _
    right
    rwa [hpromo] at hcoord

theorem pawnMoves_target_ep_false (s : State) (sq : Square) :
    ∀ m ∈ pawnMoves s sq,
      (∃ q : Piece, s.board m.toSq = some q ∧ q.color = s.turn.opponent) →
      m.isEnPassant = false := by
  unfold pawnMoves
  simp only [List.forall_mem_append, forall_mem_map_iff,
    List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp_all [mkMove]
  constructor
  · intro a _ hpc _ x hbx hxc
    have htrue : isPieceColor (s.board a) s.turn.opponent = true := by
      rw [isPieceColor_eq_true_iff]
      exact ⟨x, hbx, hxc⟩
    rw [htrue] at hpc
    cases hpc
  · intro a _ hpc _ x hbx hxc
    have htrue : isPieceColor (s.board a) s.turn.opponent = true := by
      rw [isPieceColor_eq_true_iff]
      exact ⟨x, hbx, hxc⟩
    rw [htrue] at hpc
    cases hpc

theorem knightMoves_capture_step (s : State) (sq : Square) :
    ∀ m ∈ knightMoves s sq, m.isCapture = true →
      ∃ df dr : Int, (df, dr) ∈ knightDeltas ∧
        intCoordToSquare (Int.ofNat (squareFile sq) + df)
          (Int.ofNat (squareRank sq) + dr) = some m.toSq := by
  unfold knightMoves
  simp only [List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp_all [mkMove]
  intro a b hab a1 hcoord tp htp hcol
  exact ⟨a, b, hab, hcoord⟩

theorem kingMoves_capture_step (s : State) (sq : Square) :
    ∀ m ∈ kingMoves s sq, m.isCapture = true →
      ∃ df dr : Int, (df, dr) ∈ kingDeltas ∧
        intCoordToSquare (Int.ofNat (squareFile sq) + df)
          (Int.ofNat (squareRank sq) + dr) = some m.toSq := by
  unfold kingMoves
  simp only [List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_cons, forall_mem_ite_list, forall_mem_optionCasesList]
  simp_all [mkMove]
  intro a b hab a1 hcoord tp htp hcol
  exact ⟨a, b, hab, hcoord⟩

theorem sliderMoves_mem_ray (s : State) (sq : Square) (kind : PieceKind)
    (m : ChessMove) (hm : m ∈ sliderMoves s sq kind) :
    ((kind = .rook ∨ kind = .queen) ∧
      ∃ dir, dir ∈ orthoDirs ∧
        m ∈ rayMoves s sq (Int.ofNat (squareFile sq)) (Int.ofNat (squareRank sq))
          dir.1 dir.2 7) ∨
    ((kind = .bishop ∨ kind = .queen) ∧
      ∃ dir, dir ∈ diagDirs ∧
        m ∈ rayMoves s sq (Int.ofNat (squareFile sq)) (Int.ofNat (squareRank sq))
          dir.1 dir.2 7) := by
  unfold sliderMoves at hm
  simp only [List.mem_append] at hm
  rcases hm with hm | hm
  · left
    by_cases hk : kind = .rook ∨ kind = .queen
    · refine ⟨hk, ?_⟩
      have hc : (kind == .rook || kind == .queen) = true := by
        rcases hk with rfl | rfl <;> decide
      simp only [hc, ite_true] at hm
      obtain ⟨dir, hdir, hmr⟩ := List.mem_flatMap.mp hm
      exact ⟨dir, hdir, hmr⟩
    · have hc : (kind == .rook || kind == .queen) = false := by
        cases kind <;> simp_all
      simp [hc] at hm
  · right
    by_cases hk : kind = .bishop ∨ kind = .queen
    · refine ⟨hk, ?_⟩
      have hc : (kind == .bishop || kind == .queen) = true := by
        rcases hk with rfl | rfl <;> decide
      simp only [hc, ite_true] at hm
      obtain ⟨dir, hdir, hmr⟩ := List.mem_flatMap.mp hm
      exact ⟨dir, hdir, hmr⟩
    · have hc : (kind == .bishop || kind == .queen) = false := by
        cases kind <;> simp_all
      simp [hc] at hm


theorem pseudoMove_target_opponent_attacked (s : State) (m : ChessMove)
    (hm : m ∈ pseudoMovesRaw s)
    (htarget : ∃ q : Piece, s.board m.toSq = some q ∧ q.color = s.turn.opponent) :
    isSquareAttacked s.board m.toSq s.turn = true := by
  rcases (mem_pseudoMovesRaw_iff s m).mp hm with ⟨sq, _, hmoves⟩
  obtain ⟨p, hboard, hcolor⟩ := movesAtSquare_source s sq m hmoves
  have hpm := movesAtSquare_piece_mem s sq p m hboard hmoves
  have hcolor' : p.color = s.turn := hpm.1
  rcases htarget with ⟨q, hq, hqc⟩
  have hsrcKindOf : ∀ (k : PieceKind), p.kind = k →
      isColoredKind (s.board sq) s.turn k = true := by
    intro k hk
    rw [isColoredKind_eq_true_iff]
    exact ⟨p, hboard, hcolor', hk⟩
  cases hkind : p.kind with
  | pawn =>
      have hmem : m ∈ pawnMoves s sq := by simpa [hkind] using hpm.2
      have hcapture : m.isCapture = true := by
        cases hc : m.isCapture
        · have hnone := pawnMoves_noncapture_target_none s sq m hmem hc
          rw [hnone] at hq
          cases hq
        · rfl
      have hepFalse : m.isEnPassant = false :=
        pawnMoves_target_ep_false s sq m hmem ⟨q, hq, hqc⟩
      rcases pawnMoves_capture_step s sq m hmem hcapture hepFalse with
        ⟨df, hdf, hcoord⟩
      have hdf' : (-df) = -1 ∨ (-df) = 1 := by
        rcases hdf with h | h <;> rw [h] <;> decide
      have hsrcKind : isColoredKind (s.board sq) s.turn .pawn = true :=
        hsrcKindOf .pawn hkind
      cases hturn : s.turn with
      | white =>
          have hcoordW : intCoordToSquare (Int.ofNat (squareFile sq) + df)
              (Int.ofNat (squareRank sq) + 1) = some m.toSq := by
            simpa [hturn] using hcoord
          have hb := intCoordToSquare_back hcoordW
          have hback : intCoordToSquare (Int.ofNat (squareFile m.toSq) + (-df))
              (if s.turn = .white then Int.ofNat (squareRank m.toSq) - 1
               else Int.ofNat (squareRank m.toSq) + 1) = some sq := by
            have hneg : Int.ofNat (squareRank m.toSq) + (-1) =
                Int.ofNat (squareRank m.toSq) - 1 := by omega
            simp only [hturn, ite_true]
            rw [← hneg]
            exact hb
          simpa [hturn] using isSquareAttacked_of_pawn_back s.board m.toSq s.turn
            (-df) hdf' sq hsrcKind hback
      | black =>
          have hcoordB : intCoordToSquare (Int.ofNat (squareFile sq) + df)
              (Int.ofNat (squareRank sq) + (-1)) = some m.toSq := by
            rw [show Int.ofNat (squareRank sq) + (-1) =
                Int.ofNat (squareRank sq) - 1 by omega]
            simpa [hturn] using hcoord
          have hb := intCoordToSquare_back hcoordB
          have hback : intCoordToSquare (Int.ofNat (squareFile m.toSq) + (-df))
              (if s.turn = .white then Int.ofNat (squareRank m.toSq) - 1
               else Int.ofNat (squareRank m.toSq) + 1) = some sq := by
            have hneg : -(-1 : Int) = 1 := by omega
            simp only [hturn]
            rw [← hneg]
            exact hb
          simpa [hturn] using isSquareAttacked_of_pawn_back s.board m.toSq s.turn
            (-df) hdf' sq hsrcKind hback
  | knight =>
      have hmem : m ∈ knightMoves s sq := by simpa [hkind] using hpm.2
      have hcapture : m.isCapture = true := by
        cases hc : m.isCapture
        · have hnone := (knightMoves_forall s sq m hmem).2.2.2.2.2 hc
          rw [hnone] at hq
          cases hq
        · rfl
      rcases knightMoves_capture_step s sq m hmem hcapture with
        ⟨df, dr, hd, hcoord⟩
      have hback := intCoordToSquare_back hcoord
      have hsrcKind : isColoredKind (s.board sq) s.turn .knight = true :=
        hsrcKindOf .knight hkind
      exact isSquareAttacked_of_knight_back s.board m.toSq s.turn
        (-df) (-dr) (knightDeltas_neg_mem hd) sq hsrcKind hback
  | bishop =>
      have hmem : m ∈ sliderMoves s sq .bishop := by simpa [hkind] using hpm.2
      rcases (sliderMoves_mem_ray s sq .bishop m hmem) with
        ⟨hk, _⟩ | ⟨hk, dir, hdir, hmray⟩
      · rcases hk with h | h
        · cases h
        · cases h
      · have hsrcKind : isColoredKind (s.board sq) s.turn .bishop = true :=
          hsrcKindOf .bishop hkind
        have hkindB : p.kind = .bishop ∨ p.kind = .queen := Or.inl hkind
        have hres := rayMoves_diag_capture_attacked s sq p hboard
          hkindB dir hdir m hmray
        simpa [hcolor'] using hres
  | rook =>
      have hmem : m ∈ sliderMoves s sq .rook := by simpa [hkind] using hpm.2
      rcases (sliderMoves_mem_ray s sq .rook m hmem) with
        ⟨hk, dir, hdir, hmray⟩ | ⟨hk, _⟩
      · have hsrcKind : isColoredKind (s.board sq) s.turn .rook = true :=
          hsrcKindOf .rook hkind
        have hkindR : p.kind = .rook ∨ p.kind = .queen := Or.inl hkind
        have hres := rayMoves_ortho_capture_attacked s sq p hboard
          hkindR dir hdir m hmray
        simpa [hcolor'] using hres
      · rcases hk with h | h
        · cases h
        · cases h
  | queen =>
      have hmem : m ∈ sliderMoves s sq .queen := by simpa [hkind] using hpm.2
      rcases (sliderMoves_mem_ray s sq .queen m hmem) with
        ⟨_, dir, hdir, hmray⟩ | ⟨_, dir, hdir, hmray⟩
      · have hkindQ : p.kind = .rook ∨ p.kind = .queen := Or.inr hkind
        have hres := rayMoves_ortho_capture_attacked s sq p hboard
          hkindQ dir hdir m hmray
        simpa [hcolor'] using hres
      · have hkindQ : p.kind = .bishop ∨ p.kind = .queen := Or.inr hkind
        have hres := rayMoves_diag_capture_attacked s sq p hboard
          hkindQ dir hdir m hmray
        simpa [hcolor'] using hres
  | king =>
      have hmem : m ∈ kingMoves s sq := by simpa [hkind] using hpm.2
      have hcapture : m.isCapture = true := by
        cases hc : m.isCapture
        · have hnone := (kingMoves_targets s sq m hmem).2 hc
          rw [hnone] at hq
          cases hq
        · rfl
      rcases kingMoves_capture_step s sq m hmem hcapture with
        ⟨df, dr, hd, hcoord⟩
      have hback := intCoordToSquare_back hcoord
      have hsrcKind : isColoredKind (s.board sq) s.turn .king = true :=
        hsrcKindOf .king hkind
      exact isSquareAttacked_of_king_back s.board m.toSq s.turn
        (-df) (-dr) (kingDeltas_neg_mem hd) sq hsrcKind hback


theorem kingMoves_castling_cases (s : State) (sq : Square) (m : ChessMove)
    (hm : m ∈ kingMoves s sq) (hc : m.isCastling = true) :
    (s.turn = .white ∧ sq.val = 4 ∧ m.fromSq = 4 ∧ m.toSq = 6 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.whiteKingside = true ∧ s.board 5 = none ∧ s.board 6 = none ∧
      isColoredKind (s.board 7) .white .rook = true ∧
      isSquareAttacked s.board 4 .black = false ∧
      isSquareAttacked s.board 5 .black = false ∧
      isSquareAttacked s.board 6 .black = false) ∨
    (s.turn = .white ∧ sq.val = 4 ∧ m.fromSq = 4 ∧ m.toSq = 2 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.whiteQueenside = true ∧ s.board 1 = none ∧
      s.board 2 = none ∧ s.board 3 = none ∧
      isColoredKind (s.board 0) .white .rook = true ∧
      isSquareAttacked s.board 4 .black = false ∧
      isSquareAttacked s.board 3 .black = false ∧
      isSquareAttacked s.board 2 .black = false) ∨
    (s.turn = .black ∧ sq.val = 60 ∧ m.fromSq = 60 ∧ m.toSq = 62 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.blackKingside = true ∧ s.board 61 = none ∧ s.board 62 = none ∧
      isColoredKind (s.board 63) .black .rook = true ∧
      isSquareAttacked s.board 60 .white = false ∧
      isSquareAttacked s.board 61 .white = false ∧
      isSquareAttacked s.board 62 .white = false) ∨
    (s.turn = .black ∧ sq.val = 60 ∧ m.fromSq = 60 ∧ m.toSq = 58 ∧
      m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
      s.castling.blackQueenside = true ∧ s.board 57 = none ∧
      s.board 58 = none ∧ s.board 59 = none ∧
      isColoredKind (s.board 56) .black .rook = true ∧
      isSquareAttacked s.board 60 .white = false ∧
      isSquareAttacked s.board 59 .white = false ∧
      isSquareAttacked s.board 58 .white = false) := by
  unfold kingMoves at hm
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
    mem_ite_list, mem_optionCasesList, List.not_mem_nil, or_false] at hm
  simp_all [mkMove]
  rcases hm with hm | hm | hm
  · rcases hm with ⟨a, b, hab, a1, hcoord, hbranch⟩
    rcases hbranch with ⟨_, hmv⟩ | ⟨tp, htp, hcol, hmv⟩
    · rw [hmv] at hc; simp at hc
    · rw [hmv] at hc; simp at hc
  · rcases hm with ⟨⟨hturn, hsq⟩, hmv | hmv⟩
    · rcases hmv with ⟨hcond, rfl⟩
      left
      obtain ⟨⟨⟨⟨⟨⟨hcastle, hb6⟩, hb5⟩, hrook⟩, ha4⟩, ha5⟩, ha6⟩ := hcond
      exact ⟨hturn, hsq, rfl, rfl, rfl, rfl, rfl, hcastle, hb5, hb6,
        hrook, ha4, ha5, ha6⟩
    · rcases hmv with ⟨hcond, rfl⟩
      right; left
      obtain ⟨⟨⟨⟨⟨⟨⟨hcast, hb1⟩, hb2⟩, hb3⟩, hrook⟩, ha4⟩, ha3⟩, ha2⟩ := hcond
      exact ⟨hturn, hsq, rfl, rfl, rfl, rfl, rfl, hcast, hb1, hb2, hb3,
        hrook, ha4, ha3, ha2⟩
  · rcases hm with ⟨hnotW, ⟨hturn, hsq⟩, hmv | hmv⟩
    · rcases hmv with ⟨hcond, rfl⟩
      right; right; left
      obtain ⟨⟨⟨⟨⟨⟨hcastle, hb61⟩, hb62⟩, hrook⟩, ha60⟩, ha61⟩, ha62⟩ := hcond
      exact ⟨hturn, hsq, rfl, rfl, rfl, rfl, rfl, hcastle, hb61, hb62,
        hrook, ha60, ha61, ha62⟩
    · rcases hmv with ⟨hcond, rfl⟩
      right; right; right
      obtain ⟨⟨⟨⟨⟨⟨⟨hcast, hb57⟩, hb58⟩, hb59⟩, hrook⟩, ha60⟩, ha59⟩, ha58⟩ := hcond
      exact ⟨hturn, hsq, rfl, rfl, rfl, rfl, rfl, hcast, hb57, hb58, hb59,
        hrook, ha60, ha59, ha58⟩


theorem coord_forward_rank (s : State) (sq a : Square) (fileCoord : Int)
    (h : intCoordToSquare fileCoord
      (if (s.turn == .white) then Int.ofNat (squareRank sq) + 1
       else Int.ofNat (squareRank sq) - 1) = some a) :
    squareRank a = (if (s.turn == .white) then squareRank sq + 1
       else squareRank sq - 1) := by
  have hfr := intCoordToSquare_eq_file_rank h
  cases ht : s.turn <;> simp [ht] at hfr ⊢ <;> omega

theorem pawnMoves_double_props (s : State) (sq : Square) (m : ChessMove)
    (hm : m ∈ pawnMoves s sq)
    (hdiff : squareRank m.fromSq + 2 = squareRank m.toSq ∨
             squareRank m.toSq + 2 = squareRank m.fromSq) :
    m.fromSq = sq ∧
    m.promo = none ∧ m.isCapture = false ∧ m.isEnPassant = false ∧
    squareRank sq = (if (s.turn == .white) then 1 else 6) ∧
    ∃ fwdSq dblSq : Square,
      intCoordToSquare (Int.ofNat (squareFile sq))
        (if (s.turn == .white) then Int.ofNat (squareRank sq) + 1
         else Int.ofNat (squareRank sq) - 1) = some fwdSq ∧
      intCoordToSquare (Int.ofNat (squareFile sq))
        (if (s.turn == .white) then Int.ofNat (squareRank sq) + 2
         else Int.ofNat (squareRank sq) - 2) = some dblSq ∧
      m.toSq = dblSq ∧ s.board fwdSq = none ∧ s.board dblSq = none ∧
      squareFile fwdSq = squareFile sq ∧
      squareRank fwdSq = (squareRank sq + squareRank dblSq) / 2 := by
  unfold pawnMoves at hm
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, false_or, and_false, exists_eq_or_imp,
    mem_ite_list, mem_optionCasesList] at hm
  rcases hm with hm | hm | hm
  · rcases hm with ⟨a, hfwd, hbA, hrest⟩
    have hrankA := coord_forward_rank s sq a _ hfwd
    have hbAn : s.board a = none := by simpa using hbA
    rcases hrest with ⟨hpromo, k, hk, hmv⟩ | ⟨hnpromo, hdeg⟩
    · subst hmv
      exfalso
      cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
    · rcases hdeg with ⟨hstart, hdeg2⟩ | ⟨hnotstart, hmv⟩
      · rcases hdeg2 with ⟨hcoordNone, hmv⟩ | ⟨a1, hdbl, hdeg3⟩
        · subst hmv
          exfalso
          cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
        · rcases hdeg3 with ⟨hbA1, hmvOr⟩ | ⟨hnbA1, hmv⟩
          · rcases hmvOr with hmv | hmv
            · subst hmv
              exfalso
              cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
            · subst hmv
              have hstartN : squareRank sq = (if s.turn == .white then 1 else 6) := by
                cases ht : s.turn <;> simp [ht] at hstart ⊢ <;> omega
              have hfileA := intCoordToSquare_eq_file_rank hfwd
              have hfileA1 := intCoordToSquare_eq_file_rank hdbl
              have hbA1n : s.board a1 = none := by simpa using hbA1
              refine ⟨rfl, rfl, rfl, rfl, hstartN, a, a1, ?_, ?_, rfl, hbAn, hbA1n, ?_, ?_⟩
              · simpa using hfwd
              · simpa using hdbl
              · cases ht : s.turn <;> simp [ht] at hfileA ⊢ <;> omega
              · cases ht : s.turn <;> simp [ht, hstartN] at hrankA hfileA1 ⊢ <;> omega
          · subst hmv
            exfalso
            cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
      · subst hmv
        exfalso
        cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
  · rcases hm with ⟨a, hcap, hrest⟩
    have hrankA := coord_forward_rank s sq a _ hcap
    rcases hrest with ⟨hc, hinner⟩ | ⟨hnc, hep⟩
    · rcases hinner with ⟨_, k, _, hmv⟩ | ⟨_, hmv⟩
      · subst hmv
        exfalso
        cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
      · subst hmv
        exfalso
        cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
    · rcases hep with ⟨_, hmv⟩
      subst hmv
      exfalso
      cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
  · rcases hm with ⟨a, ha1, a1, hcap, hrest⟩
    subst ha1
    have hrankA := coord_forward_rank s sq a1 _ hcap
    rcases hrest with ⟨hc, hinner⟩ | ⟨hnc, hep⟩
    · rcases hinner with ⟨_, k, _, hmv⟩ | ⟨_, hmv⟩
      · subst hmv
        exfalso
        cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
      · subst hmv
        exfalso
        cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega
    · rcases hep with ⟨_, hmv⟩
      subst hmv
      exfalso
      cases ht : s.turn <;> simp [ht, mkMove] at hrankA hdiff <;> omega

theorem pawnMoves_capture_target (s : State) (sq : Square) :
    ∀ m ∈ pawnMoves s sq, m.isCapture = true → m.isEnPassant = false →
      ∃ tp : Piece, s.board m.toSq = some tp ∧ tp.color = s.turn.opponent := by
  unfold pawnMoves
  simp only [List.forall_mem_append, forall_mem_map_iff,
    List.forall_mem_flatMap, List.forall_mem_cons,
    forall_mem_ite_list, forall_mem_optionCasesList]
  simp_all [mkMove, isPieceColor_eq_true_iff]

end LdltChess
