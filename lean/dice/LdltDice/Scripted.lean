import LdltDice.Dice

/-!
# Scripted rolls and deterministic replay

This file mirrors `ScriptedRolls` from `crates/ldlt-dice/src/scripted.rs`.

A script stores at most `MAX_SCRIPTED_ROLLS = 256` faces and a cursor.  `roll`
validates both the requested side count and the next scripted face, advancing
only on success; `next` consumes the next face without face validation;
`reset` rewinds the cursor.  The validity invariant bounds the cursor by the
script length, so `remaining` never underflows.
-/

namespace LdltDice

/-- Maximum number of entries in a scripted roll source (`256` in the crate). -/
def MAX_SCRIPTED_ROLLS : Nat := 256

/-- A fixed-capacity sequence of pre-recorded faces plus a cursor. -/
structure ScriptedRolls where
  values : List UInt8
  position : Nat
  deriving DecidableEq, Repr, Inhabited

namespace ScriptedRolls

/-- Validity invariant: bounded length and cursor within the stored entries. -/
def Valid (s : ScriptedRolls) : Prop :=
  s.values.length ≤ MAX_SCRIPTED_ROLLS ∧ s.position ≤ s.values.length

/-- Empty script at position zero. -/
def empty : ScriptedRolls := { values := [], position := 0 }

/-- Copies at most `MAX_SCRIPTED_ROLLS` entries, rejecting longer input. -/
def fromSlice (values : List UInt8) : Option ScriptedRolls :=
  if _ : values.length ≤ MAX_SCRIPTED_ROLLS then
    some { values := values, position := 0 }
  else
    none

/-- Total number of scripted entries. -/
def len (s : ScriptedRolls) : Nat := s.values.length

/-- Whether the script has no entries. -/
def isEmpty (s : ScriptedRolls) : Bool := s.values.isEmpty

/-- Number of unread entries. -/
def remaining (s : ScriptedRolls) : Nat := s.values.length - s.position

/-- Whether all entries have been consumed. -/
def isFinished (s : ScriptedRolls) : Bool := decide (s.position ≥ s.values.length)

/-- Rewinds the cursor to the first entry. -/
def reset (s : ScriptedRolls) : ScriptedRolls := { s with position := 0 }

/-- Consumes the next entry without face validation. -/
def next (s : ScriptedRolls) : Option (UInt8 × ScriptedRolls) :=
  if h : s.position < s.values.length then
    some (s.values[s.position]'h, { s with position := s.position + 1 })
  else
    none

/-- Consumes the next entry only if it is a legal face in `1..=sides`.

Returns `none` when the script is exhausted, when `sides < 2`, or when the
next entry is `0` or greater than `sides`.  On every `none` path the cursor
does not move. -/
def roll (s : ScriptedRolls) (sides : UInt8) : Option (UInt8 × ScriptedRolls) :=
  if sides < (2 : UInt8) then
    none
  else if h : s.position < s.values.length then
    let value := s.values[s.position]'h
    if value == 0 || value > sides then
      none
    else
      some (value, { s with position := s.position + 1 })
  else
    none

/-- State-update view of `roll`: on failure the original script is returned. -/
def rollState (s : ScriptedRolls) (sides : UInt8) : ScriptedRolls × Option UInt8 :=
  match s.roll sides with
  | none => (s, none)
  | some (value, s') => (s', some value)

theorem empty_valid : empty.Valid := by
  unfold Valid empty
  simp

theorem empty_len : empty.len = 0 := rfl

theorem fromSlice_some_props {values : List UInt8} {s : ScriptedRolls}
    (h : fromSlice values = some s) :
    s.values = values ∧ s.position = 0 ∧ s.Valid := by
  unfold fromSlice at h
  split at h
  · rename_i hle
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, ?_⟩
    exact ⟨hle, by simp⟩
  · simp at h

theorem fromSlice_some_valid {values : List UInt8} {s : ScriptedRolls}
    (h : fromSlice values = some s) : s.Valid :=
  (fromSlice_some_props h).2.2

theorem fromSlice_none_iff (values : List UInt8) :
    fromSlice values = none ↔ MAX_SCRIPTED_ROLLS < values.length := by
  unfold fromSlice
  by_cases h : values.length ≤ MAX_SCRIPTED_ROLLS
  · simp [h]
  · have hlt : MAX_SCRIPTED_ROLLS < values.length := by omega
    simp [h, hlt]

/-- A side count at least two is equivalent to not being below two. -/
theorem two_le_of_not_lt {sides : UInt8} (h : ¬ sides < (2 : UInt8)) :
    (2 : UInt8) ≤ sides := by
  rw [UInt8.le_iff_toNat_le]
  have h2 : (2 : UInt8).toNat = 2 := by decide
  rw [h2]
  have hnot : ¬ sides.toNat < 2 := fun hlt => h (UInt8.lt_iff_toNat_lt.mpr hlt)
  omega

theorem reset_values (s : ScriptedRolls) : s.reset.values = s.values := rfl

theorem reset_position (s : ScriptedRolls) : s.reset.position = 0 := rfl

theorem reset_idempotent (s : ScriptedRolls) : s.reset.reset = s.reset := rfl

theorem reset_valid {s : ScriptedRolls} (hs : s.Valid) : s.reset.Valid := by
  unfold Valid at hs ⊢
  simp only [reset]
  refine ⟨hs.1, ?_⟩
  exact Nat.zero_le _

theorem reset_remaining (s : ScriptedRolls) : s.reset.remaining = s.len := by
  unfold remaining len reset
  simp

theorem reset_len (s : ScriptedRolls) : s.reset.len = s.len := rfl

theorem reset_eq_of_values_eq {s t : ScriptedRolls} (h : s.values = t.values) :
    s.reset = t.reset := by
  unfold reset
  simp [h]

theorem reset_next_head {s : ScriptedRolls} {v : UInt8} {vs : List UInt8}
    (h : s.values = v :: vs) :
    s.reset.next =
      some (v, { values := s.values, position := 1 }) := by
  unfold next reset
  have hpos : 0 < s.values.length := by simp [h]
  simp only [hpos, ↓reduceDIte]
  simp [h]

theorem next_some_props {s : ScriptedRolls} {v : UInt8} {s' : ScriptedRolls}
    (h : s.next = some (v, s')) :
    s.position < s.values.length ∧
      s'.values = s.values ∧
      s'.position = s.position + 1 := by
  unfold next at h
  by_cases hpos : s.position < s.values.length
  · simp only [hpos, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hs'⟩ := h
    subst hs'
    exact ⟨hpos, rfl, rfl⟩
  · simp [hpos] at h

theorem next_value_eq {s : ScriptedRolls} {v : UInt8} {s' : ScriptedRolls}
    (h : s.next = some (v, s')) :
    ∃ hpos : s.position < s.values.length, v = s.values[s.position]'hpos := by
  unfold next at h
  by_cases hpos : s.position < s.values.length
  · simp only [hpos, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hv, _⟩ := h
    exact ⟨hpos, hv.symm⟩
  · simp [hpos] at h

theorem next_some_valid {s : ScriptedRolls} (hs : s.Valid) {v : UInt8}
    {s' : ScriptedRolls} (h : s.next = some (v, s')) : s'.Valid := by
  obtain ⟨hpos, hvals, hpos'⟩ := next_some_props h
  unfold Valid at hs ⊢
  rw [hvals, hpos']
  exact ⟨hs.1, Nat.succ_le_of_lt hpos⟩

theorem next_none_iff (s : ScriptedRolls) :
    s.next = none ↔ s.values.length ≤ s.position := by
  unfold next
  by_cases h : s.position < s.values.length
  · simp [h]
  · have hle : s.values.length ≤ s.position := by omega
    simp [h, hle]

theorem roll_none_of_invalid_sides {s : ScriptedRolls} {sides : UInt8}
    (h : sides < (2 : UInt8)) : s.roll sides = none := by
  unfold roll
  simp [h]

theorem roll_none_of_exhausted {s : ScriptedRolls} {sides : UInt8}
    (h : s.values.length ≤ s.position) : s.roll sides = none := by
  unfold roll
  by_cases hs : sides < (2 : UInt8)
  · simp [hs]
  · have hnot : ¬ s.position < s.values.length := by omega
    simp [hs, hnot]

theorem roll_some_props {s : ScriptedRolls} {sides v : UInt8} {s' : ScriptedRolls}
    (h : s.roll sides = some (v, s')) :
    (2 : UInt8) ≤ sides ∧
      s.position < s.values.length ∧
      1 ≤ v.toNat ∧ v.toNat ≤ sides.toNat ∧
      s'.values = s.values ∧
      s'.position = s.position + 1 := by
  unfold roll at h
  by_cases hs : sides < (2 : UInt8)
  · simp [hs] at h
  · simp only [hs, ↓reduceIte] at h
    by_cases hpos : s.position < s.values.length
    · simp only [hpos, ↓reduceDIte] at h
      cases hface : (s.values[s.position]'hpos == 0 ||
          s.values[s.position]'hpos > sides) with
      | true => simp [hface] at h
      | false =>
          simp [hface] at h
          obtain ⟨hv, hs'⟩ := h
          subst hv hs'
          have hzero : (s.values[s.position]'hpos == 0) = false := by
            cases hz : (s.values[s.position]'hpos == 0) with
            | false => rfl
            | true => simp [hz] at hface
          have hgt : decide (s.values[s.position]'hpos > sides) = false := by
            cases hg : decide (s.values[s.position]'hpos > sides) with
            | false => rfl
            | true => simp [hg] at hface
          have hne0 : s.values[s.position]'hpos ≠ 0 := by
            intro h0
            have : (s.values[s.position]'hpos == 0) = true := by simp [h0]
            rw [hzero] at this
            simp at this
          have hnotgt : ¬ s.values[s.position]'hpos > sides := by
            intro hgtb
            have : decide (s.values[s.position]'hpos > sides) = true := by simp [hgtb]
            rw [hgt] at this
            simp at this
          refine ⟨two_le_of_not_lt hs, hpos, ?_, ?_, rfl, rfl⟩
          · have hneNat : (s.values[s.position]'hpos).toNat ≠ 0 := by
              intro hz
              apply hne0
              exact UInt8.toNat_inj.mp (by simpa using hz)
            exact Nat.pos_of_ne_zero hneNat
          · have hnot : ¬ sides.toNat < (s.values[s.position]'hpos).toNat := by
              intro hlt
              exact hnotgt (UInt8.lt_iff_toNat_lt.mpr hlt)
            omega
    · simp [hpos] at h

theorem roll_some_bounds {s : ScriptedRolls} {sides v : UInt8}
    {s' : ScriptedRolls} (h : s.roll sides = some (v, s')) :
    1 ≤ v.toNat ∧ v.toNat ≤ sides.toNat := by
  have hp := roll_some_props h
  exact ⟨hp.2.2.1, hp.2.2.2.1⟩

theorem roll_some_valid {s : ScriptedRolls} (hs : s.Valid) {sides v : UInt8}
    {s' : ScriptedRolls} (h : s.roll sides = some (v, s')) : s'.Valid := by
  have hp := roll_some_props h
  obtain ⟨_, hpos, _, _, hvals, hpos'⟩ := hp
  unfold Valid at hs ⊢
  rw [hvals, hpos']
  exact ⟨hs.1, Nat.succ_le_of_lt hpos⟩

theorem roll_none_of_invalid_face {s : ScriptedRolls} {sides : UInt8}
    (hpos : s.position < s.values.length)
    (hinvalid : s.values[s.position]'hpos = 0 ∨
      s.values[s.position]'hpos > sides) :
    s.roll sides = none := by
  unfold roll
  by_cases hs : sides < (2 : UInt8)
  · simp [hs]
  · simp only [hs, ↓reduceIte, hpos, ↓reduceDIte]
    rcases hinvalid with h0 | hgt
    · simp [h0]
    · simp [hgt]

theorem rollState_none_unchanged (s : ScriptedRolls) (sides : UInt8) :
    ((s.rollState sides).2 = none → (s.rollState sides).1 = s) := by
  unfold rollState
  cases h : s.roll sides with
  | none => intro _; rfl
  | some p =>
      rcases p with ⟨v, s'⟩
      simp

theorem rollState_invalid_sides {s : ScriptedRolls} {sides : UInt8}
    (h : sides < (2 : UInt8)) : s.rollState sides = (s, none) := by
  unfold rollState
  rw [roll_none_of_invalid_sides h]

theorem rollState_exhausted {s : ScriptedRolls} {sides : UInt8}
    (h : s.values.length ≤ s.position) : s.rollState sides = (s, none) := by
  unfold rollState
  rw [roll_none_of_exhausted h]

theorem rollState_invalid_face {s : ScriptedRolls} {sides : UInt8}
    (hpos : s.position < s.values.length)
    (hinvalid : s.values[s.position]'hpos = 0 ∨
      s.values[s.position]'hpos > sides) :
    s.rollState sides = (s, none) := by
  unfold rollState
  rw [roll_none_of_invalid_face hpos hinvalid]

theorem rollState_success_position {s : ScriptedRolls} {sides v : UInt8}
    {s' : ScriptedRolls} (h : s.roll sides = some (v, s')) :
    s.rollState sides = (s', some v) := by
  unfold rollState
  rw [h]


theorem roll_some_remaining {s : ScriptedRolls} {sides v : UInt8}
    {s' : ScriptedRolls} (h : s.roll sides = some (v, s')) :
    s'.remaining = s.remaining - 1 := by
  have hp := roll_some_props h
  obtain ⟨_, hpos, _, _, hvals, hpos'⟩ := hp
  unfold remaining
  rw [hvals, hpos']
  omega

theorem next_some_remaining {s : ScriptedRolls} {v : UInt8}
    {s' : ScriptedRolls} (h : s.next = some (v, s')) :
    s'.remaining = s.remaining - 1 := by
  obtain ⟨hpos, hvals, hpos'⟩ := next_some_props h
  unfold remaining
  rw [hvals, hpos']
  omega

end ScriptedRolls

end LdltDice
