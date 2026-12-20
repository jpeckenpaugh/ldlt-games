import LdltColorCube.RngProofs

/-!
# Seeded-state and scramble proofs

Proves validity of `from_seed` results (conditional on the bounded retry loop
returning a non-solved state), deterministic structural properties of
`from_scramble` (length, canonical pruning, replay equality, validity, and
non-solved status), and canonical-mask semantic characterization.
-/

namespace LdltColorCube

theorem fromSeedFuel_spec (seed : UInt64) : ∀ (fuel : Nat) (offset : UInt64) (c : Cube),
    fromSeedFuel seed fuel offset = some c →
      Valid c ∧ isSolved c = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro offset c h
    simp [fromSeedFuel] at h
  | succ fuel ih =>
    intro offset c h
    unfold fromSeedFuel at h
    by_cases hs : isSolved (uniformState (seed + offset)) = true
    · simp [hs] at h
      exact ih (offset + 1) c h
    · have hs' : isSolved (uniformState (seed + offset)) = false := by
        cases hb : isSolved (uniformState (seed + offset)) <;> simp [hb] at hs ⊢
      simp only [hs', Bool.not_false, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨uniformState_valid (seed + offset), hs'⟩

theorem fromSeedOpt_spec {seed : UInt64} {c : Cube}
    (h : fromSeedOpt seed = some c) : Valid c ∧ isSolved c = false :=
  fromSeedFuel_spec seed MAX_WALK_ATTEMPTS 0 c h

theorem nextAcceptedFuel_accept : ∀ (fuel : Nat) (rng : SplitMix64) (last : Option Move)
    (cand : Move) (rng' : SplitMix64),
    nextAcceptedFuel fuel rng last = some (cand, rng') →
      isAcceptable last cand = true := by
  intro fuel
  induction fuel with
  | zero => intro rng last cand rng' h; simp [nextAcceptedFuel] at h
  | succ fuel ih =>
    intro rng last cand rng' h
    unfold nextAcceptedFuel at h
    dsimp only at h
    split at h
    · rename_i hacc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hacc
    · exact ih _ _ _ _ h

theorem getLast?_append_single : ∀ (ms : List Move) (c : Move),
    (ms ++ [c]).getLast? = some c
  | [], c => rfl
  | [_], c => rfl
  | a :: b :: rest, c => by
      simp only [List.cons_append]
      rw [List.getLast?_cons_cons]
      exact getLast?_append_single (b :: rest) c

theorem dropLast_append_single (ms : List Move) (c : Move) :
    (ms ++ [c]).dropLast = ms := by
  simp

theorem replaceLast_eq_dropLast_append : ∀ (ms : List Move) (c : Move),
    ms ≠ [] → replaceLast ms c = ms.dropLast ++ [c]
  | [], _, h => absurd rfl h
  | [a], c, _ => rfl
  | a :: b :: rest, c, _ => by
      simp only [replaceLast, List.dropLast_cons_cons]
      rw [replaceLast_eq_dropLast_append (b :: rest) c (by simp)]
      rfl

theorem replaceLast_length : ∀ (ms : List Move) (c : Move),
    (replaceLast ms c).length = ms.length
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, c => by
      simp only [replaceLast, List.length_cons]
      rw [replaceLast_length (b :: rest) c]
      simp only [List.length_cons]

theorem replaceLast_nonempty_getLast? : ∀ (ms : List Move) (c : Move),
    ms ≠ [] → (replaceLast ms c).getLast? = some c
  | [], _, h => absurd rfl h
  | [_], c, _ => rfl
  | a :: b :: rest, c, _ => by
      have ih := replaceLast_nonempty_getLast? (b :: rest) c (by simp)
      simp only [replaceLast, List.getLast?_cons, ih, Option.getD_some]

/-- Adjacent-pair canonicality of a move list in application order. -/
def CanonicalList : List Move → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => isAcceptable (some a) b = true ∧ CanonicalList (b :: rest)

theorem CanonicalList_tail {a : Move} {ms : List Move}
    (h : CanonicalList (a :: ms)) : CanonicalList ms := by
  cases ms with
  | nil => trivial
  | cons b rest => exact h.2

theorem CanonicalList_append_single {ms : List Move} {c : Move}
    (hcan : CanonicalList ms)
    (hacc : ms = [] ∨ isAcceptable ms.getLast? c = true) :
    CanonicalList (ms ++ [c]) := by
  induction ms with
  | nil => simp [CanonicalList]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [CanonicalList, List.singleton_append] at hcan ⊢
      rcases hacc with hnil | hacc
      · simp at hnil
      · simpa using hacc
    | cons b rest2 =>
      simp only [List.cons_append, CanonicalList] at hcan ⊢
      refine ⟨hcan.1, ?_⟩
      apply ih hcan.2
      rcases hacc with hnil | hacc
      · simp at hnil
      · right
        simpa [List.getLast?_cons_cons] using hacc

theorem CanonicalList_dropLast : ∀ (ms : List Move), CanonicalList ms → CanonicalList ms.dropLast
  | [], _ => trivial
  | [_], _ => trivial
  | [a, b], _ => by simp [CanonicalList]
  | a :: b :: c :: rest, h => by
      simp only [CanonicalList] at h
      rw [List.dropLast_cons_cons]
      have ih := CanonicalList_dropLast (b :: c :: rest) h.2
      rw [List.dropLast_cons_cons] at ih
      exact ⟨h.1, ih⟩

theorem CanonicalList_replaceLast {ms : List Move} {c : Move}
    (hcan : CanonicalList ms) (hne : ms ≠ [])
    (hacc : ms.dropLast = [] ∨ isAcceptable (ms.dropLast.getLast?) c = true) :
    CanonicalList (replaceLast ms c) := by
  rw [replaceLast_eq_dropLast_append ms c hne]
  exact CanonicalList_append_single (CanonicalList_dropLast ms hcan) hacc

theorem applyAll_append_single (c : Cube) (ms : List Move) (m : Move) :
    applyAll c (ms ++ [m]) = apply (applyAll c ms) m := by
  rw [applyAll_append]
  rfl


theorem walkLoop_spec (fuel : Nat) : ∀ (remaining : Nat) (rng : SplitMix64)
    (last : Option Move) (cube : Cube) (ms : List Move)
    (prevCube : Cube) (prevLast : Option Move),
    cube = applyAll Cube.solved ms →
    last = ms.getLast? →
    CanonicalList ms →
    prevCube = applyAll Cube.solved ms.dropLast →
    prevLast = ms.dropLast.getLast? →
    match walkLoop fuel rng remaining last cube ms prevCube prevLast with
    | none => True
    | some (_rng', cube', ms', prevCube', prevLast') =>
        ms'.length = ms.length + remaining ∧
        cube' = applyAll Cube.solved ms' ∧
        CanonicalList ms' ∧
        prevCube' = applyAll Cube.solved ms'.dropLast ∧
        prevLast' = ms'.dropLast.getLast? := by
  intro remaining
  induction remaining with
  | zero =>
    intro rng last cube ms prevCube prevLast hcube hlast hcan hprevCube hprevLast
    simp only [walkLoop]
    refine ⟨by simp, hcube, hcan, hprevCube, hprevLast⟩
  | succ n ih =>
    intro rng last cube ms prevCube prevLast hcube hlast hcan hprevCube hprevLast
    unfold walkLoop
    cases hnext : nextAcceptedFuel fuel rng last with
    | none => trivial
    | some pair =>
      rcases pair with ⟨cand, rng1⟩
      have hacc := nextAcceptedFuel_accept fuel rng last cand rng1 hnext
      have hcube' : apply cube cand = applyAll Cube.solved (ms ++ [cand]) := by
        rw [applyAll_append_single, ← hcube]
      have hlast' : some cand = (ms ++ [cand]).getLast? := by
        rw [getLast?_append_single]
      have hcan' : CanonicalList (ms ++ [cand]) := by
        apply CanonicalList_append_single hcan
        by_cases hempty : ms = []
        · exact Or.inl hempty
        · exact Or.inr (by rw [← hlast]; exact hacc)
      have hprevCube' : cube = applyAll Cube.solved (ms ++ [cand]).dropLast := by
        rw [dropLast_append_single, ← hcube]
      have hprevLast' : last = (ms ++ [cand]).dropLast.getLast? := by
        rw [dropLast_append_single, ← hlast]
      have hres := ih rng1 (some cand) (apply cube cand) (ms ++ [cand])
        cube last hcube' hlast' hcan' hprevCube' hprevLast'
      show (match walkLoop fuel rng1 n (some cand) (apply cube cand) (ms ++ [cand]) cube last with
        | none => True
        | some (rng', cube', ms', prevCube', prevLast') =>
            ms'.length = ms.length + (n + 1) ∧
            cube' = applyAll Cube.solved ms' ∧
            CanonicalList ms' ∧
            prevCube' = applyAll Cube.solved ms'.dropLast ∧
            prevLast' = ms'.dropLast.getLast?)
      cases hrec : walkLoop fuel rng1 n (some cand) (apply cube cand)
          (ms ++ [cand]) cube last with
      | none => trivial
      | some out =>
        rcases out with ⟨rng2, cube2, ms2, pCube2, pLast2⟩
        have hr := hres
        rw [hrec] at hr
        simp only at hr
        rcases hr with ⟨hlen, hcu, hca, hpc, hpl⟩
        refine ⟨?_, hcu, hca, hpc, hpl⟩
        rw [hlen, List.length_append]
        simp
        omega


theorem redrawLoop_spec (fuel : Nat) : ∀ (redrawsLeft : Nat) (rng : SplitMix64)
    (prevLast : Option Move) (prevCube : Cube) (ms : List Move),
    prevCube = applyAll Cube.solved ms.dropLast →
    prevLast = ms.dropLast.getLast? →
    CanonicalList ms → ms ≠ [] →
    match redrawLoop fuel rng redrawsLeft prevLast prevCube ms with
    | none => True
    | some (cube, ms') =>
        ms'.length = ms.length ∧
        cube = applyAll Cube.solved ms' ∧
        Valid cube ∧
        isSolved cube = false ∧
        CanonicalList ms' := by
  intro redrawsLeft
  induction redrawsLeft with
  | zero =>
    intro rng prevLast prevCube ms hprevCube hprevLast hcan hne
    simp only [redrawLoop]
  | succ n ih =>
    intro rng prevLast prevCube ms hprevCube hprevLast hcan hne
    unfold redrawLoop
    cases hnext : nextAcceptedFuel fuel rng prevLast with
    | none => trivial
    | some pair =>
      rcases pair with ⟨cand, rng1⟩
      have hacc := nextAcceptedFuel_accept fuel rng prevLast cand rng1 hnext
      by_cases hs : isSolved (apply prevCube cand) = true
      · have hnotfalse : (!isSolved (apply prevCube cand)) = false := by simp [hs]
        show (match (if (!isSolved (apply prevCube cand)) = true then
            some (apply prevCube cand, replaceLast ms cand)
          else redrawLoop fuel rng1 n prevLast prevCube ms) with
          | none => True
          | some (cube, ms') =>
              ms'.length = ms.length ∧ cube = applyAll Cube.solved ms' ∧
              Valid cube ∧ isSolved cube = false ∧ CanonicalList ms')
        rw [hnotfalse]
        simp only [Bool.false_eq]
        exact ih rng1 prevLast prevCube ms hprevCube hprevLast hcan hne
      · have hstrue : (!isSolved (apply prevCube cand)) = true := by
          cases hb : isSolved (apply prevCube cand) <;> simp [hb] at hs ⊢
        show (match (if (!isSolved (apply prevCube cand)) = true then
            some (apply prevCube cand, replaceLast ms cand)
          else redrawLoop fuel rng1 n prevLast prevCube ms) with
          | none => True
          | some (cube, ms') =>
              ms'.length = ms.length ∧ cube = applyAll Cube.solved ms' ∧
              Valid cube ∧ isSolved cube = false ∧ CanonicalList ms')
        rw [hstrue]
        simp only [ite_true]
        have hsolvedFalse : isSolved (apply prevCube cand) = false := by
          cases hb : isSolved (apply prevCube cand) <;> simp [hb] at hs ⊢
        refine ⟨replaceLast_length ms cand, ?_, ?_, hsolvedFalse, ?_⟩
        · rw [replaceLast_eq_dropLast_append ms cand hne]
          rw [applyAll_append_single, ← hprevCube]
        · have hvPrev : Valid prevCube := by
            rw [hprevCube]
            exact applyAll_solved_valid ms.dropLast
          exact apply_preserves_valid hvPrev cand
        · apply CanonicalList_replaceLast hcan hne
          by_cases hempty : ms.dropLast = []
          · exact Or.inl hempty
          · exact Or.inr (by rw [← hprevLast]; exact hacc)


theorem scrambleAttempts_spec (seed : UInt64) (turns : Nat) :
    ∀ (fuel offset : Nat),
    match scrambleAttempts seed turns fuel offset with
    | none => True
    | some (cube, ms) =>
        ms.length = turns ∧
        cube = applyAll Cube.solved ms ∧
        Valid cube ∧
        CanonicalList ms ∧
        (turns = 0 → ms = [] ∧ cube = Cube.solved) ∧
        (0 < turns → isSolved cube = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro offset
    simp only [scrambleAttempts]
  | succ fuel ih =>
    intro offset
    unfold scrambleAttempts
    dsimp only
    cases hwalk : walkLoop NEXT_ACCEPT_FUEL
        (SplitMix64.new (seed + UInt64.ofNat offset)) turns none Cube.solved []
        Cube.solved none with
    | none => trivial
    | some out =>
      rcases out with ⟨rng, cube, ms, prevCube, prevLast⟩
      have hws := walkLoop_spec NEXT_ACCEPT_FUEL turns
        (SplitMix64.new (seed + UInt64.ofNat offset)) none Cube.solved []
        Cube.solved none rfl rfl trivial rfl rfl
      rw [hwalk] at hws
      simp only at hws
      rcases hws with ⟨hlen, hcube, hcan, hprevCube, hprevLast⟩
      have hlen' : ms.length = turns := by simpa using hlen
      have hvalid : Valid cube := by
        rw [hcube]; exact applyAll_solved_valid ms
      have hemptyTurns : turns = 0 → ms = [] ∧ cube = Cube.solved := by
        intro ht
        have hlen0 : ms.length = 0 := by omega
        have hms : ms = [] := List.length_eq_zero_iff.mp hlen0
        refine ⟨hms, ?_⟩
        rw [hcube, hms]
        rfl
      show (match (if (turns == 0 || !isSolved cube) = true then
          some (cube, ms)
        else
          match redrawLoop NEXT_ACCEPT_FUEL rng MAX_FINAL_REDRAWS prevLast prevCube ms with
          | some res => some res
          | none => scrambleAttempts seed turns fuel (offset + 1)) with
        | none => True
        | some (cube, ms) =>
            ms.length = turns ∧ cube = applyAll Cube.solved ms ∧
            Valid cube ∧ CanonicalList ms ∧
            (turns = 0 → ms = [] ∧ cube = Cube.solved) ∧
            (0 < turns → isSolved cube = false))
      by_cases hcond : (turns == 0 || !isSolved cube) = true
      · rw [hcond]
        simp only [ite_true]
        refine ⟨hlen', hcube, hvalid, hcan, hemptyTurns, ?_⟩
        intro hpos
        have ht0 : (turns == 0) = false := by
          have hne : turns ≠ 0 := by omega
          simp [hne]
        simp only [ht0, Bool.false_or] at hcond
        -- hcond : (!isSolved cube) = true
        have hs : isSolved cube = false := by
          cases hb : isSolved cube <;> simp [hb] at hcond ⊢
        exact hs
      · have hfalse : (turns == 0 || !isSolved cube) = false := by
          cases hb : (turns == 0 || !isSolved cube) with
          | false => rfl
          | true => exact absurd hb hcond
        rw [hfalse]
        simp only [Bool.false_eq]
        have hneTurns : turns ≠ 0 := by
          intro hz
          subst hz
          simp at hfalse
        have hmsne : ms ≠ [] := by
          intro h0
          have hlen0 : ms.length = 0 := by rw [h0]; rfl
          omega
        have hred := redrawLoop_spec NEXT_ACCEPT_FUEL MAX_FINAL_REDRAWS rng
          prevLast prevCube ms hprevCube hprevLast hcan hmsne
        cases hredraw : redrawLoop NEXT_ACCEPT_FUEL rng MAX_FINAL_REDRAWS
            prevLast prevCube ms with
        | none =>
          -- fallback to next attempt; simplify match
          exact ih (offset + 1)
        | some res =>
          rcases res with ⟨cube2, ms2⟩
          have hr := hred
          rw [hredraw] at hr
          simp only at hr
          rcases hr with ⟨hlen2, hcube2, hvalid2, hsolved2, hcan2⟩
          refine ⟨by omega, hcube2, hvalid2, hcan2, ?_, ?_⟩
          · intro ht0; exact absurd ht0 hneTurns
          · intro _; exact hsolved2

theorem fromScrambleOpt_spec {seed : UInt64} {turns : Nat} {cube : Cube} {ms : List Move}
    (h : fromScrambleOpt seed turns = some (cube, ms)) :
    let t := Nat.min turns MAX_SCRAMBLE_LEN
    ms.length = t ∧
    cube = applyAll Cube.solved ms ∧
    Valid cube ∧
    CanonicalList ms ∧
    (t = 0 → ms = [] ∧ cube = Cube.solved) ∧
    (0 < t → isSolved cube = false) := by
  unfold fromScrambleOpt at h
  have hs := scrambleAttempts_spec seed (Nat.min turns MAX_SCRAMBLE_LEN) MAX_WALK_ATTEMPTS 0
  rw [h] at hs
  exact hs

theorem fromScrambleOpt_len {seed : UInt64} {turns : Nat} {cube : Cube} {ms : List Move}
    (h : fromScrambleOpt seed turns = some (cube, ms)) :
    ms.length = Nat.min turns MAX_SCRAMBLE_LEN :=
  (fromScrambleOpt_spec h).1

theorem fromScrambleOpt_replay {seed : UInt64} {turns : Nat} {cube : Cube} {ms : List Move}
    (h : fromScrambleOpt seed turns = some (cube, ms)) :
    cube = applyAll Cube.solved ms :=
  (fromScrambleOpt_spec h).2.1

theorem fromScrambleOpt_valid {seed : UInt64} {turns : Nat} {cube : Cube} {ms : List Move}
    (h : fromScrambleOpt seed turns = some (cube, ms)) : Valid cube :=
  (fromScrambleOpt_spec h).2.2.1

theorem fromScrambleOpt_canonical {seed : UInt64} {turns : Nat} {cube : Cube} {ms : List Move}
    (h : fromScrambleOpt seed turns = some (cube, ms)) : CanonicalList ms :=
  (fromScrambleOpt_spec h).2.2.2.1

theorem fromScrambleOpt_unsolved {seed : UInt64} {turns : Nat} {cube : Cube} {ms : List Move}
    (h : fromScrambleOpt seed turns = some (cube, ms))
    (ht : 0 < Nat.min turns MAX_SCRAMBLE_LEN) : isSolved cube = false :=
  (fromScrambleOpt_spec h).2.2.2.2.2 ht

theorem fromScramble_deterministic (seed : UInt64) (turns : Nat) :
    fromScramble seed turns = fromScramble seed turns := rfl

theorem fromScramble_eq_of_opt_some {seed : UInt64} {turns : Nat} {cube : Cube} {ms : List Move}
    (h : fromScrambleOpt seed turns = some (cube, ms)) :
    fromScramble seed turns = (cube, ms) := by
  unfold fromScramble
  simp [h]


theorem canonicalMask_getD (last : Option Move) (i : Fin 18) :
    (canonicalMask last).getD i.val 0 =
      if isAcceptable last (moveFromIndex i.val) then 1 else 0 := by
  unfold canonicalMask
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hidx : (List.finRange 18)[i.val]? = some i := by
    rw [List.getElem?_eq_getElem (by simp [i.isLt])]
    simp [List.getElem_finRange]
  rw [hidx]
  rfl

theorem canonicalMask_none_getD (i : Fin 18) :
    (canonicalMask none).getD i.val 0 = 1 := by
  rw [canonicalMask_getD]
  rfl

end LdltColorCube
