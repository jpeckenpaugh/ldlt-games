import Init.Omega
import LdltBym.Core

/-!
# Invariants and transition proofs for `ldlt-bym`

All proofs in this file are ordinary kernel-checked Lean proofs (no `sorry`,
no `native_decide`, no extra axioms).

`Inv` bounds every position, creature slot, timer, life/score counter, event
log, and tick, and ties `crumbsRemaining` to a recount of the grid. `WalkInv`
records that the mouse and all creature positions/homes are on non-wall cells.
The transition proofs show that every `Game.step` preserves both invariants
and give exact transition/rejection/friendly-rule lemmas.
-/

set_option linter.unusedSimpArgs false

namespace LdltBym

/-! ## Crumb-count update lemmas -/

theorem countCrumbsUpTo_update_add (cells : Nat → Cell) (i : Nat) (c : Cell) :
    ∀ n,
      countCrumbsUpTo (updateFun cells i c) n +
          (if i < n then (if (cells i).isCrumbLike then 1 else 0) else 0)
        = countCrumbsUpTo cells n +
          (if i < n then (if c.isCrumbLike then 1 else 0) else 0) := by
  intro n
  induction n with
  | zero => simp [countCrumbsUpTo]
  | succ n ih =>
      by_cases hlt : i < n
      · have hlt1 : i < n + 1 := by omega
        have hne : n ≠ i := by omega
        have hupd : updateFun cells i c n = cells n := updateFun_ne cells hne c
        have ih' := ih
        simp only [ite_eq_left hlt] at ih'
        simp only [countCrumbsUpTo, hupd, ite_eq_left hlt1]
        omega
      · by_cases heq : i = n
        · subst i
          have hnot : ¬ n < n := by omega
          have hnot1 : n < n + 1 := by omega
          have hupd : updateFun cells n c n = c := updateFun_self cells n c
          have ih' := ih
          simp only [ite_eq_right hnot] at ih'
          simp only [countCrumbsUpTo, hupd, ite_eq_left hnot1]
          omega
        · have hgt : n < i := by omega
          have hnot1 : ¬ i < n + 1 := by omega
          have hne : n ≠ i := by omega
          have hupd : updateFun cells i c n = cells n := updateFun_ne cells hne c
          have ih' := ih
          simp only [ite_eq_right hlt] at ih'
          simp only [countCrumbsUpTo, hupd, ite_eq_right hnot1]
          omega

theorem crumbCount_update_crumb_to_empty (cells : Nat → Cell) {i : Nat}
    (hi : i < GRID_CELLS) (hc : (cells i).isCrumbLike = true) :
    crumbCount (updateFun cells i .Empty) = crumbCount cells - 1 := by
  have h := countCrumbsUpTo_update_add cells i .Empty GRID_CELLS
  unfold crumbCount at *
  simp [hi, hc] at h
  omega

theorem crumbCount_update_crumb_to_crumb (cells : Nat → Cell) {i : Nat}
    (hi : i < GRID_CELLS) (hc : (cells i).isCrumbLike = true)
    (c : Cell) (hc' : c.isCrumbLike = true) :
    crumbCount (updateFun cells i c) = crumbCount cells := by
  have h := countCrumbsUpTo_update_add cells i c GRID_CELLS
  unfold crumbCount at *
  simp [hi, hc, hc'] at h
  omega

theorem crumbCount_update_noncrumb (cells : Nat → Cell) {i : Nat}
    (hi : i < GRID_CELLS) (hc : (cells i).isCrumbLike = false)
    (c : Cell) (hc' : c.isCrumbLike = false) :
    crumbCount (updateFun cells i c) = crumbCount cells := by
  have h := countCrumbsUpTo_update_add cells i c GRID_CELLS
  unfold crumbCount at *
  simp [hi, hc, hc'] at h
  omega

theorem crumbCount_update_empty_to_crumb (cells : Nat → Cell) {i : Nat}
    (hi : i < GRID_CELLS) (hc : cells i = .Empty) :
    crumbCount (updateFun cells i .Crumb) = crumbCount cells + 1 := by
  have h := countCrumbsUpTo_update_add cells i .Crumb GRID_CELLS
  unfold crumbCount at *
  rw [hc] at h
  simp [hi] at h
  omega

theorem crumbCount_update_crumb_to_noncrumb (cells : Nat → Cell) {i : Nat}
    (hi : i < GRID_CELLS) (hc : (cells i).isCrumbLike = true)
    (c : Cell) (hc' : c.isCrumbLike = false) :
    crumbCount (updateFun cells i c) = crumbCount cells - 1 := by
  have h := countCrumbsUpTo_update_add cells i c GRID_CELLS
  unfold crumbCount at *
  simp [hi, hc, hc'] at h
  omega

theorem crumbCount_update_noncrumb_to_crumb (cells : Nat → Cell) {i : Nat}
    (hi : i < GRID_CELLS) (hc : (cells i).isCrumbLike = false) :
    crumbCount (updateFun cells i .Crumb) = crumbCount cells + 1 := by
  have h := countCrumbsUpTo_update_add cells i .Crumb GRID_CELLS
  unfold crumbCount at *
  simp [hi, hc] at h
  omega

theorem posIndex_lt_of_inBounds {p : Pos} (hp : inBounds p) :
    posIndex p < GRID_CELLS := by
  simp only [posIndex, GRID_CELLS, ROWS, COLS, inBounds] at hp ⊢
  omega

/-! ## Cell-update lemmas -/

theorem cellAt_setCell_self' (g : Game) (p : Pos) (c : Cell) :
    (g.setCell p c).cellAt p = c := Game.cellAt_setCell_self g p c

theorem cellAt_setCell_not_wall {g : Game} {p q : Pos} {c : Cell}
    (hc : c ≠ Cell.Wall) (hq : g.cellAt q ≠ Cell.Wall) :
    (g.setCell p c).cellAt q ≠ Cell.Wall := by
  by_cases hidx : posIndex q = posIndex p
  · simp [Game.cellAt, Game.setCell, updateFun, hidx]
    exact hc
  · simp [Game.cellAt, Game.setCell, updateFun, hidx]
    exact hq



/-! ## Invariants -/

def CreatureValid (c : Creature) : Prop :=
  inBounds c.pos ∧ inBounds c.home ∧
    c.scared ≤ CAT_SCARED_TICKS ∧
    c.respawn ≤ CAT_RESPAWN_TICKS ∧
    c.timer ≤ 1

structure StateInv (g : Game) : Prop where
  mouseBounds : inBounds g.mouse
  mouseHomeBounds : inBounds g.mouseHome
  creatureCountLe : g.creatureCount ≤ MAX_CREATURES
  creatureLen : g.creatures.length = g.creatureCount
  creaturesValid : ∀ c ∈ g.creatures, CreatureValid c
  crumbsEq : g.crumbsRemaining = crumbCount g.cells

structure TimerInv (g : Game) : Prop where
  biteBackLe : g.biteBackTicks ≤ BITE_BACK_TICKS
  shieldLe : g.shieldTicks ≤ SHIELD_TICKS
  speedLe : g.speedTicks ≤ SPEED_TICKS
  bootsChargesLe : g.bootsCharges ≤ U8_MAX
  bootsCooldownLe : g.bootsCooldown ≤ BOOTS_COOLDOWN

structure StatusInv (g : Game) : Prop where
  scoreLe : g.score ≤ U16_MAX
  livesLe : g.lives ≤ START_LIVES
  playingLives : g.status = .Playing → 0 < g.lives
  wonCrumbs : g.status = .Won → g.crumbsRemaining = 0

structure EventInv (g : Game) : Prop where
  eventsLen : g.events.length ≤ MAX_EVENTS

structure Inv (g : Game) : Prop where
  state : StateInv g
  timers : TimerInv g
  status : StatusInv g
  events : EventInv g
  tickLe : g.tick < U32_BOUND

structure WalkInv (g : Game) : Prop where
  mouseWalk : g.cellAt g.mouse ≠ Cell.Wall
  mouseHomeWalk : g.cellAt g.mouseHome ≠ Cell.Wall
  creaturesWalk : ∀ c ∈ g.creatures,
    g.cellAt c.pos ≠ Cell.Wall ∧ g.cellAt c.home ≠ Cell.Wall

theorem StateInv.emit {g : Game} (h : StateInv g) (e : Event) :
    StateInv (g.emit e) := by
  rcases h with ⟨hm, hhm, hcnt, hlen, hcre, hcrumbs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Game.emit] using hm
  · simpa [Game.emit] using hhm
  · simpa [Game.emit] using hcnt
  · simpa [Game.emit] using hlen
  · intro c hc
    apply hcre c
    simpa [Game.emit] using hc
  · simpa [Game.emit, Game.cellAt] using hcrumbs

theorem TimerInv.emit {g : Game} (h : TimerInv g) (e : Event) :
    TimerInv (g.emit e) := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (simpa [Game.emit] using h1) | (simpa [Game.emit] using h2) |
      (simpa [Game.emit] using h3) | (simpa [Game.emit] using h4) |
      (simpa [Game.emit] using h5)

theorem StatusInv.emit {g : Game} (h : StatusInv g) (e : Event) :
    StatusInv (g.emit e) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Game.emit] using h1
  · simpa [Game.emit] using h2
  · intro hs; exact h3 (by simpa [Game.emit] using hs)
  · intro hs; exact h4 (by simpa [Game.emit] using hs)

theorem Inv.emit {g : Game} (h : Inv g) (e : Event) : Inv (g.emit e) where
  state := h.state.emit e
  timers := h.timers.emit e
  status := h.status.emit e
  events := ⟨length_pushEvent_le h.events.eventsLen e⟩
  tickLe := h.tickLe

theorem WalkInv.emit {g : Game} (h : WalkInv g) (e : Event) : WalkInv (g.emit e) := by
  rcases h with ⟨hm, hhm, hc⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [Game.emit, Game.cellAt] using hm
  · simpa [Game.emit, Game.cellAt] using hhm
  · intro c hmem
    have hmem' : c ∈ g.creatures := by simpa [Game.emit] using hmem
    simpa [Game.emit, Game.cellAt] using hc c hmem'

/-! ## ASCII construction -/

/-- Basic well-formedness preserved by the ASCII loader. -/
def ParseOk (g : Game) : Prop :=
  inBounds g.mouse ∧ inBounds g.mouseHome ∧
  g.creatures.length = g.creatureCount ∧
  g.creatureCount ≤ MAX_CREATURES ∧
  ∀ c ∈ g.creatures,
    inBounds c.pos ∧ inBounds c.home ∧
      c.scared = 0 ∧ c.respawn = 0 ∧ c.timer = 0 ∧ c.alive = true

theorem parsedCreature_new {p : Pos} (hp : inBounds p) (k : CreatureKind)
    (dir : Dir) :
    inBounds (Creature.new k p dir).pos ∧
      inBounds (Creature.new k p dir).home ∧
      (Creature.new k p dir).scared = 0 ∧
      (Creature.new k p dir).respawn = 0 ∧
      (Creature.new k p dir).timer = 0 ∧
      (Creature.new k p dir).alive = true := by
  simp [Creature.new, hp]

theorem addCreature_parseOk {g : Game} (h : ParseOk g) {c : Creature}
    (hc : inBounds c.pos ∧ inBounds c.home ∧ c.scared = 0 ∧
          c.respawn = 0 ∧ c.timer = 0 ∧ c.alive = true) :
    ParseOk (Game.addCreature g c) := by
  unfold ParseOk at h ⊢
  unfold Game.addCreature
  split
  · simp only [ite_true]
    rcases h with ⟨hm, hhm, hlen, hcnt, hcre⟩
    refine ⟨hm, hhm, ?_, ?_, ?_⟩
    · simp [hlen]
    · omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hcre x hx
      · rw [List.mem_singleton] at hx
        subst x
        exact hc
  · exact h

theorem ParseOk.setCell {g : Game} {p : Pos} {cell : Cell}
    (h : ParseOk g) : ParseOk (g.setCell p cell) := by
  rcases h with ⟨hm, hhm, hlen, hcnt, hcre⟩
  exact ⟨hm, hhm, hlen, hcnt, hcre⟩

theorem ParseOk.withCrumbs {g : Game} (h : ParseOk g) (n : Nat) :
    ParseOk { g with crumbsRemaining := n } := by
  rcases h with ⟨hm, hhm, hlen, hcnt, hcre⟩
  exact ⟨hm, hhm, hlen, hcnt, hcre⟩

theorem processByte_parseOk {g : Game} {p : Pos} {b : UInt8}
    (h : ParseOk g) (hp : inBounds p) : ParseOk (Game.processByte g p b) := by
  unfold Game.processByte
  let cell := Game.parseCellByte b
  let g1 := g.setCell p cell
  let g2 := if cell.isCrumbLike then
      { g1 with crumbsRemaining := g1.crumbsRemaining + 1 } else g1
  have h1 : ParseOk g1 := h.setCell
  have h2 : ParseOk g2 := by
    by_cases hc : cell.isCrumbLike = true
    · rw [show g2 = { g1 with crumbsRemaining := g1.crumbsRemaining + 1 } by
        simp [g2, hc]]
      exact h1.withCrumbs _
    · rw [show g2 = g1 by simp [g2, hc]]
      exact h1
  split
  · -- 'M'
    rcases h2 with ⟨hm, hhm, hlen, hcnt, hcre⟩
    exact ⟨hp, hp, hlen, hcnt, hcre⟩
  · -- 'C'
    exact addCreature_parseOk h2 (parsedCreature_new hp _ _)
  · -- 'D'
    exact addCreature_parseOk h2 (parsedCreature_new hp _ _)
  · -- 'Q'
    exact addCreature_parseOk h2 (parsedCreature_new hp _ _)
  · -- 'N'
    exact addCreature_parseOk h2 (parsedCreature_new hp _ _)
  · -- 'H'
    exact addCreature_parseOk h2 (parsedCreature_new hp _ _)
  · -- 'O'
    exact addCreature_parseOk h2 (parsedCreature_new hp _ _)
  · exact h2

theorem loadCells_parseOk :
    ∀ (g : Game) (r c : Nat) (bs : List UInt8),
      ParseOk g → r < ROWS →
      ParseOk (Game.loadCells g r c bs) := by
  intro g r c bs
  induction bs generalizing g c r with
  | nil => intro h hr; simp [Game.loadCells, h]
  | cons b rest ih =>
      intro h hr
      unfold Game.loadCells
      split
      · rename_i hc
        apply ih
        · apply processByte_parseOk h
          exact ⟨hr, hc⟩
        · exact hr
      · exact h

theorem loadRows_parseOk (map : List String) :
    ∀ (g : Game) (r : Nat), ParseOk g → ParseOk (Game.loadRows g r map) := by
  intro g r
  induction map generalizing g r with
  | nil => intro h; simp [Game.loadRows, h]
  | cons row rows ih =>
      intro h
      unfold Game.loadRows
      split
      · rename_i hlt
        apply ih
        apply loadCells_parseOk
        · exact h
        · exact hlt
      · exact h

theorem freshBase_parseOk (seed : UInt32) : ParseOk (Game.freshBase seed) := by
  unfold ParseOk Game.freshBase
  simp [inBounds, ROWS, COLS, MAX_CREATURES]

theorem freshBase_inv_parts (seed : UInt32) :
    TimerInv (Game.freshBase seed) ∧ StatusInv (Game.freshBase seed) ∧
      EventInv (Game.freshBase seed) ∧ (Game.freshBase seed).tick < U32_BOUND := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Game.freshBase, BITE_BACK_TICKS, SHIELD_TICKS, SPEED_TICKS,
        BOOTS_COOLDOWN, U8_MAX]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Game.freshBase, U16_MAX]
    · simp [Game.freshBase, START_LIVES]
    · intro _
      simp [Game.freshBase, START_LIVES]
    · intro h
      simp [Game.freshBase] at h
  · exact ⟨by simp [Game.freshBase, MAX_EVENTS]⟩
  · show 0 < U32_BOUND
    unfold U32_BOUND
    omega

structure SameFrames (a b : Game) : Prop where
  tickEq : b.tick = a.tick
  bbEq : b.biteBackTicks = a.biteBackTicks
  shEq : b.shieldTicks = a.shieldTicks
  spEq : b.speedTicks = a.speedTicks
  bcEq : b.bootsCharges = a.bootsCharges
  bcdEq : b.bootsCooldown = a.bootsCooldown
  scoreEq : b.score = a.score
  livesEq : b.lives = a.lives
  statusEq : b.status = a.status
  eventsEq : b.events = a.events

theorem SameFrames.refl (a : Game) : SameFrames a a where
  tickEq := rfl
  bbEq := rfl
  shEq := rfl
  spEq := rfl
  bcEq := rfl
  bcdEq := rfl
  scoreEq := rfl
  livesEq := rfl
  statusEq := rfl
  eventsEq := rfl

theorem SameFrames.trans {a b c : Game} (h1 : SameFrames a b)
    (h2 : SameFrames b c) : SameFrames a c where
  tickEq := h2.tickEq.trans h1.tickEq
  bbEq := h2.bbEq.trans h1.bbEq
  shEq := h2.shEq.trans h1.shEq
  spEq := h2.spEq.trans h1.spEq
  bcEq := h2.bcEq.trans h1.bcEq
  bcdEq := h2.bcdEq.trans h1.bcdEq
  scoreEq := h2.scoreEq.trans h1.scoreEq
  livesEq := h2.livesEq.trans h1.livesEq
  statusEq := h2.statusEq.trans h1.statusEq
  eventsEq := h2.eventsEq.trans h1.eventsEq

theorem sameFrames_setCell (g : Game) (p : Pos) (cell : Cell) :
    SameFrames g (g.setCell p cell) where
  tickEq := by simp [Game.setCell]
  bbEq := by simp [Game.setCell]
  shEq := by simp [Game.setCell]
  spEq := by simp [Game.setCell]
  bcEq := by simp [Game.setCell]
  bcdEq := by simp [Game.setCell]
  scoreEq := by simp [Game.setCell]
  livesEq := by simp [Game.setCell]
  statusEq := by simp [Game.setCell]
  eventsEq := by simp [Game.setCell]

theorem sameFrames_crumbs (g : Game) (n : Nat) :
    SameFrames g { g with crumbsRemaining := n } where
  tickEq := rfl
  bbEq := rfl
  shEq := rfl
  spEq := rfl
  bcEq := rfl
  bcdEq := rfl
  scoreEq := rfl
  livesEq := rfl
  statusEq := rfl
  eventsEq := rfl

theorem sameFrames_mouse (g : Game) (p : Pos) :
    SameFrames g { g with mouse := p, mouseHome := p } where
  tickEq := rfl
  bbEq := rfl
  shEq := rfl
  spEq := rfl
  bcEq := rfl
  bcdEq := rfl
  scoreEq := rfl
  livesEq := rfl
  statusEq := rfl
  eventsEq := rfl

theorem sameFrames_addCreature (g : Game) (c : Creature) :
    SameFrames g (Game.addCreature g c) := by
  unfold Game.addCreature
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact SameFrames.refl g

theorem processByte_frames (x : Game) (p : Pos) (byte : UInt8) :
    SameFrames x (Game.processByte x p byte) := by
  unfold Game.processByte
  dsimp only
  let cell := Game.parseCellByte byte
  let g1 := x.setCell p cell
  let g2 := if cell.isCrumbLike then
      { g1 with crumbsRemaining := g1.crumbsRemaining + 1 } else g1
  have hg1 : SameFrames x g1 := sameFrames_setCell x p cell
  have hg2 : SameFrames x g2 := by
    by_cases hc : cell.isCrumbLike = true
    · rw [show g2 = { g1 with crumbsRemaining := g1.crumbsRemaining + 1 } by
        simp [g2, hc]]
      exact hg1.trans (sameFrames_crumbs g1 _)
    · rw [show g2 = g1 by simp [g2, hc]]
      exact hg1
  split
  · exact hg2.trans (sameFrames_mouse g2 p)
  · exact hg2.trans (sameFrames_addCreature g2 _)
  · exact hg2.trans (sameFrames_addCreature g2 _)
  · exact hg2.trans (sameFrames_addCreature g2 _)
  · exact hg2.trans (sameFrames_addCreature g2 _)
  · exact hg2.trans (sameFrames_addCreature g2 _)
  · exact hg2.trans (sameFrames_addCreature g2 _)
  · exact hg2

theorem loadCells_frames (bs : List UInt8) :
    ∀ (g : Game) (r c : Nat), SameFrames g (Game.loadCells g r c bs) := by
  induction bs with
  | nil => intro g r c; exact SameFrames.refl g
  | cons b rest ih =>
      intro g r c
      unfold Game.loadCells
      split
      · exact (processByte_frames g ⟨r, c⟩ b).trans (ih (Game.processByte g ⟨r, c⟩ b) r (c + 1))
      · exact SameFrames.refl g

theorem loadRows_frames (map : List String) :
    ∀ (g : Game) (r : Nat), SameFrames g (Game.loadRows g r map) := by
  intro g r
  induction map generalizing g r with
  | nil => exact SameFrames.refl g
  | cons row rows ih =>
      unfold Game.loadRows
      split
      · exact (loadCells_frames row.toUTF8.toList g r 0).trans
          (ih (Game.loadCells g r 0 row.toUTF8.toList) (r + 1))
      · exact SameFrames.refl g

theorem fromAscii_inv (map : List String) (seed : UInt32) :
    Inv (Game.fromAscii map seed) := by
  let base := Game.freshBase seed
  let loaded := Game.loadRows base 0 map
  have hp : ParseOk loaded := loadRows_parseOk map base 0 (freshBase_parseOk seed)
  have hframes := loadRows_frames map base 0
  have hbase := freshBase_inv_parts seed
  rcases hbase with ⟨hTimers, hStatus, hEvents, hTick⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- StateInv
    rcases hp with ⟨hm, hhm, hlen, hcnt, hcre⟩
    refine ⟨hm, hhm, hcnt, hlen, ?_, ?_⟩
    · intro c hc
      rcases hcre c hc with ⟨h1, h2, hs, hr, ht, ha⟩
      unfold CreatureValid
      exact ⟨h1, h2, by omega, by omega, by omega⟩
    · rfl
  · -- TimerInv
    rcases hTimers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
    have hbbE : loaded.biteBackTicks = base.biteBackTicks := hframes.bbEq
    have hshE : loaded.shieldTicks = base.shieldTicks := hframes.shEq
    have hspE : loaded.speedTicks = base.speedTicks := hframes.spEq
    have hbcE : loaded.bootsCharges = base.bootsCharges := hframes.bcEq
    have hbcdE : loaded.bootsCooldown = base.bootsCooldown := hframes.bcdEq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show (Game.fromAscii map seed).biteBackTicks = loaded.biteBackTicks from rfl, hbbE]
      exact hbb
    · rw [show (Game.fromAscii map seed).shieldTicks = loaded.shieldTicks from rfl, hshE]
      exact hsh
    · rw [show (Game.fromAscii map seed).speedTicks = loaded.speedTicks from rfl, hspE]
      exact hsp
    · rw [show (Game.fromAscii map seed).bootsCharges = loaded.bootsCharges from rfl, hbcE]
      exact hbc
    · rw [show (Game.fromAscii map seed).bootsCooldown = loaded.bootsCooldown from rfl, hbcdE]
      exact hbcd
  · -- StatusInv
    rcases hStatus with ⟨hsc, hl, hpl, hwc⟩
    have hsEq : loaded.score = base.score := hframes.scoreEq
    have hlEq : loaded.lives = base.lives := hframes.livesEq
    have hstEq : loaded.status = base.status := hframes.statusEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (Game.fromAscii map seed).score = loaded.score from rfl, hsEq]
      exact hsc
    · rw [show (Game.fromAscii map seed).lives = loaded.lives from rfl, hlEq]
      exact hl
    · intro _hstatus
      have hlE : (Game.fromAscii map seed).lives = base.lives := by
        rw [show (Game.fromAscii map seed).lives = loaded.lives from rfl, hlEq]
      rw [hlE]
      simp [base, Game.freshBase, START_LIVES]
    · intro hstatus
      have hst : (Game.fromAscii map seed).status = .Playing := by
        rw [show (Game.fromAscii map seed).status = loaded.status from rfl, hstEq]
        rfl
      rw [hst] at hstatus
      cases hstatus
  · -- EventInv
    refine ⟨?_⟩
    have hev := hEvents.eventsLen
    have hEvEq : loaded.events = base.events := hframes.eventsEq
    rw [show (Game.fromAscii map seed).events = loaded.events from rfl, hEvEq]
    exact hev
  · -- tick bound
    have hTkEq : loaded.tick = base.tick := hframes.tickEq
    rw [show (Game.fromAscii map seed).tick = loaded.tick from rfl, hTkEq]
    exact hTick

/-! ## Generic invariant update helpers -/

@[simp] theorem modifyCreatureAt_tick (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).tick = g.tick := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_biteBackTicks (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).biteBackTicks = g.biteBackTicks := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_shieldTicks (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).shieldTicks = g.shieldTicks := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_speedTicks (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).speedTicks = g.speedTicks := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_bootsCharges (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).bootsCharges = g.bootsCharges := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_bootsCooldown (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).bootsCooldown = g.bootsCooldown := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_score (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).score = g.score := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_lives (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).lives = g.lives := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_status (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).status = g.status := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_crumbsRemaining (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).crumbsRemaining = g.crumbsRemaining := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_cells (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).cells = g.cells := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_mouse (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).mouse = g.mouse := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_mouseHome (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).mouseHome = g.mouseHome := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_creatureCount (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).creatureCount = g.creatureCount := by
  unfold Game.modifyCreatureAt; split <;> rfl
@[simp] theorem modifyCreatureAt_events (g : Game) (idx : Nat) (f : Creature → Creature) :
    (g.modifyCreatureAt idx f).events = g.events := by
  unfold Game.modifyCreatureAt; split <;> rfl

theorem list_get?_mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
      cases i with
      | zero =>
          simp at h
          subst x
          exact List.mem_cons_self
      | succ i =>
          simp at h
          exact List.mem_cons_of_mem y (ih h)

theorem StateInv.congr {g g' : Game} (h : StateInv g)
    (hm : g'.mouse = g.mouse) (hhm : g'.mouseHome = g.mouseHome)
    (hlen : g'.creatures = g.creatures) (hcnt : g'.creatureCount = g.creatureCount)
    (hcell : g'.cells = g.cells) (hcrumb : g'.crumbsRemaining = g.crumbsRemaining) :
    StateInv g' := by
  rcases h with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show inBounds g'.mouse; rw [hm]; exact hmb
  · show inBounds g'.mouseHome; rw [hhm]; exact hhmb
  · show g'.creatureCount ≤ MAX_CREATURES; rw [hcnt]; exact hcntle
  · show g'.creatures.length = g'.creatureCount; rw [hlen, hcnt]; exact hlenb
  · intro c hc
    have hc' : c ∈ g.creatures := by rw [hlen] at hc; exact hc
    exact hcre c hc'
  · show g'.crumbsRemaining = crumbCount g'.cells
    rw [hcrumb, hcell]
    exact hcrumbEq

theorem StateInv.mapCreatures {g : Game} (h : StateInv g) (f : Creature → Creature)
    (hvalid : ∀ c ∈ g.creatures, CreatureValid (f c)) :
    StateInv (g.mapCreatures f) := by
  rcases h with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show inBounds g.mouse; exact hmb
  · show inBounds g.mouseHome; exact hhmb
  · show g.creatureCount ≤ MAX_CREATURES; exact hcntle
  · show (g.creatures.map f).length = g.creatureCount
    rw [List.length_map, hlenb]
  · intro c hc
    change c ∈ g.creatures.map f at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    exact hvalid d hd
  · show g.crumbsRemaining = crumbCount g.cells
    exact hcrumbEq

theorem StateInv.modifyCreatureAt {g : Game} (h : StateInv g) (idx : Nat)
    (f : Creature → Creature)
    (hvalid : ∀ c, CreatureValid c → CreatureValid (f c)) :
    StateInv (g.modifyCreatureAt idx f) := by
  unfold Game.modifyCreatureAt
  split
  · rename_i c hget
    rcases h with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
    refine ⟨hmb, hhmb, hcntle, ?_, ?_, hcrumbEq⟩
    · rw [Game.length_setAt, hlenb]
    · intro x hx
      rcases Game.mem_setAt hx with rfl | hmem
      · apply hvalid c
        apply hcre c
        exact list_get?_mem hget
      · exact hcre x hmem
  · exact h

theorem TimerInv.congr {g g' : Game} (h : TimerInv g)
    (hbb : g'.biteBackTicks = g.biteBackTicks)
    (hsh : g'.shieldTicks = g.shieldTicks)
    (hsp : g'.speedTicks = g.speedTicks)
    (hbc : g'.bootsCharges = g.bootsCharges)
    (hbcd : g'.bootsCooldown = g.bootsCooldown) : TimerInv g' := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show g'.biteBackTicks ≤ BITE_BACK_TICKS; rw [hbb]; exact h1
  · show g'.shieldTicks ≤ SHIELD_TICKS; rw [hsh]; exact h2
  · show g'.speedTicks ≤ SPEED_TICKS; rw [hsp]; exact h3
  · show g'.bootsCharges ≤ U8_MAX; rw [hbc]; exact h4
  · show g'.bootsCooldown ≤ BOOTS_COOLDOWN; rw [hbcd]; exact h5

theorem StatusInv.congr {g g' : Game} (h : StatusInv g)
    (hscore : g'.score = g.score) (hlives : g'.lives = g.lives)
    (hstatus : g'.status = g.status)
    (hcrumbs : g'.crumbsRemaining = g.crumbsRemaining) : StatusInv g' := by
  rcases h with ⟨hsc, hl, hpl, hwc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show g'.score ≤ U16_MAX; rw [hscore]; exact hsc
  · show g'.lives ≤ START_LIVES; rw [hlives]; exact hl
  · intro hs
    have hs' : g.status = .Playing := by rw [hstatus] at hs; exact hs
    show 0 < g'.lives
    rw [hlives]
    exact hpl hs'
  · intro hs
    have hs' : g.status = .Won := by rw [hstatus] at hs; exact hs
    show g'.crumbsRemaining = 0
    rw [hcrumbs]
    exact hwc hs'

theorem EventInv.congr {g g' : Game} (h : EventInv g)
    (hev : g'.events = g.events) : EventInv g' := by
  rcases h with ⟨hlen⟩
  refine ⟨?_⟩
  show g'.events.length ≤ MAX_EVENTS
  rw [hev]
  exact hlen

theorem WalkInv.setCell {g : Game} (h : WalkInv g) {p : Pos} {c : Cell}
    (hc : c ≠ Cell.Wall) : WalkInv (g.setCell p c) := by
  rcases h with ⟨hm, hhm, hcw⟩
  refine ⟨?_, ?_, ?_⟩
  · exact cellAt_setCell_not_wall hc hm
  · exact cellAt_setCell_not_wall hc hhm
  · intro cr hcr
    have hmem : cr ∈ g.creatures := by simpa [Game.setCell] using hcr
    have hw := hcw cr hmem
    exact ⟨cellAt_setCell_not_wall hc hw.1, cellAt_setCell_not_wall hc hw.2⟩

theorem WalkInv.mapCreatures {g : Game} (h : WalkInv g) (f : Creature → Creature)
    (hwalk : ∀ c, g.cellAt c.pos ≠ Cell.Wall → g.cellAt c.home ≠ Cell.Wall →
      g.cellAt (f c).pos ≠ Cell.Wall ∧ g.cellAt (f c).home ≠ Cell.Wall) :
    WalkInv (g.mapCreatures f) := by
  rcases h with ⟨hm, hhm, hcw⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [Game.mapCreatures, Game.cellAt] using hm
  · simpa [Game.mapCreatures, Game.cellAt] using hhm
  · intro c hc
    change c ∈ g.creatures.map f at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    have hw := hcw d hd
    have hres := hwalk d hw.1 hw.2
    simpa [Game.mapCreatures, Game.cellAt] using hres

theorem WalkInv.modifyCreatureAt {g : Game} (h : WalkInv g) (idx : Nat)
    (f : Creature → Creature)
    (hwalk : ∀ c, g.cellAt c.pos ≠ Cell.Wall → g.cellAt c.home ≠ Cell.Wall →
      g.cellAt (f c).pos ≠ Cell.Wall ∧ g.cellAt (f c).home ≠ Cell.Wall) :
    WalkInv (g.modifyCreatureAt idx f) := by
  unfold Game.modifyCreatureAt
  split
  · rename_i c hget
    rcases h with ⟨hm, hhm, hcw⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Game.modifyCreatureAt, Game.cellAt] using hm
    · simpa [Game.modifyCreatureAt, Game.cellAt] using hhm
    · intro x hx
      have hx' : x ∈ Game.setAt g.creatures idx (f c) := by
        simpa [Game.modifyCreatureAt] using hx
      rcases Game.mem_setAt hx' with rfl | hmem
      · have hmemc : c ∈ g.creatures := list_get?_mem hget
        exact hwalk c (hcw c hmemc).1 (hcw c hmemc).2
      · have hw := hcw x hmem
        simpa [Game.modifyCreatureAt, Game.cellAt] using hw
  · exact h

theorem WalkInv.congr {g g' : Game} (h : WalkInv g)
    (hcell : g'.cells = g.cells) (hm : g'.mouse = g.mouse)
    (hhm : g'.mouseHome = g.mouseHome) (hcr : g'.creatures = g.creatures) :
    WalkInv g' := by
  rcases h with ⟨hwm, hwhm, hwc⟩
  refine ⟨?_, ?_, ?_⟩
  · show g'.cellAt g'.mouse ≠ Cell.Wall
    unfold Game.cellAt
    rw [hcell, hm]
    exact hwm
  · show g'.cellAt g'.mouseHome ≠ Cell.Wall
    unfold Game.cellAt
    rw [hcell, hhm]
    exact hwhm
  · intro c hc
    have hc' : c ∈ g.creatures := by rw [hcr] at hc; exact hc
    have hw := hwc c hc'
    constructor
    · simpa [Game.cellAt, hcell] using hw.1
    · simpa [Game.cellAt, hcell] using hw.2

theorem WalkInv.mem_iff_congr {g g' : Game} {c : Creature} (h : g'.creatures = g.creatures) :
    c ∈ g'.creatures ↔ c ∈ g.creatures := by rw [h]

/-! ## Pickups -/

theorem collectPickup_preserves {g : Game} {pos : Pos} (h : Inv g) (hw : WalkInv g)
    (hp : inBounds pos) :
    Inv (g.collectPickup pos) ∧ WalkInv (g.collectPickup pos) := by
  have hi : posIndex pos < GRID_CELLS := posIndex_lt_of_inBounds hp
  cases hcell : g.cellAt pos with
  | Wall =>
      simp only [Game.collectPickup, hcell]
      exact ⟨h, hw⟩
  | Empty =>
      simp only [Game.collectPickup, hcell]
      exact ⟨h, hw⟩
  | Crumb =>
      simp only [Game.collectPickup, hcell]
      let gpre : Game := { (g.setCell pos .Empty) with
        score := satAddU16 g.score 10,
        crumbsRemaining := g.crumbsRemaining - 1 }
      change Inv (gpre.emit (.AteCrumb pos 10)) ∧
        WalkInv (gpre.emit (.AteCrumb pos 10))
      have hcrumb : (g.cellAt pos).isCrumbLike = true := by rw [hcell]; rfl
      have hpre : Inv gpre := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [gpre, Game.setCell] using hmb
          · simpa [gpre, Game.setCell] using hhmb
          · simpa [gpre, Game.setCell] using hcntle
          · simpa [gpre, Game.setCell] using hlenb
          · intro c hc
            have hc' : c ∈ g.creatures := by simpa [gpre, Game.setCell] using hc
            exact hcre c hc'
          · show gpre.crumbsRemaining = crumbCount gpre.cells
            have hnc : crumbCount (updateFun g.cells (posIndex pos) .Empty)
                = crumbCount g.cells - 1 := by
              apply crumbCount_update_crumb_to_empty g.cells hi
              simpa [Game.cellAt] using hcrumb
            simp only [gpre, Game.setCell, Game.cellAt] at hnc hcrumbEq ⊢
            rw [hcrumbEq, hnc]
        · apply h.timers.congr <;> simp [gpre, Game.setCell]
        · rcases h.status with ⟨hsc, hl, hpl, hwc⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · show gpre.score ≤ U16_MAX
            simp only [gpre]
            exact satAddU16_le g.score 10
          · show gpre.lives ≤ START_LIVES
            simpa [gpre, Game.setCell] using hl
          · intro hs
            show 0 < gpre.lives
            have hs' : g.status = .Playing := by simpa [gpre, Game.setCell] using hs
            simpa [gpre, Game.setCell] using hpl hs'
          · intro hs
            show gpre.crumbsRemaining = 0
            have hs' : g.status = .Won := by simpa [gpre, Game.setCell] using hs
            have hcz := hwc hs'
            simp [gpre, Game.setCell, hcz]
        · apply h.events.congr
          simp [gpre, Game.setCell]
        · simpa [gpre, Game.setCell] using h.tickLe
      have hwpre : WalkInv gpre := by
        have hset := hw.setCell (p := pos) (c := .Empty) (by decide : Cell.Empty ≠ Cell.Wall)
        exact hset.congr (g := g.setCell pos .Empty) rfl rfl rfl rfl
      exact ⟨hpre.emit _, hwpre.emit _⟩
  | Cheese =>
      simp only [Game.collectPickup, hcell]
      let gpre : Game := { (g.setCell pos .Empty) with
        score := satAddU16 g.score 50,
        crumbsRemaining := g.crumbsRemaining - 1,
        biteBackTicks := BITE_BACK_TICKS,
        creatures := g.creatures.map Game.scareCat }
      change Inv (gpre.emit (.AteCheese pos)) ∧
        WalkInv (gpre.emit (.AteCheese pos))
      have hcrumb : (g.cellAt pos).isCrumbLike = true := by rw [hcell]; rfl
      have hpre : Inv gpre := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [gpre, Game.setCell] using hmb
          · simpa [gpre, Game.setCell] using hhmb
          · simpa [gpre, Game.setCell] using hcntle
          · show (g.creatures.map Game.scareCat).length = g.creatureCount
            rw [List.length_map]
            simpa [gpre, Game.setCell] using hlenb
          · intro c hc
            change c ∈ g.creatures.map Game.scareCat at hc
            rw [List.mem_map] at hc
            rcases hc with ⟨d, hd, rfl⟩
            have hdvalid := hcre d hd
            unfold Game.scareCat
            split
            · unfold CreatureValid at hdvalid ⊢
              rcases hdvalid with ⟨h1, h2, hs, hr, ht⟩
              exact ⟨h1, h2, by simp [CAT_SCARED_TICKS],
                by simpa [CAT_RESPAWN_TICKS] using hr, ht⟩
            · exact hdvalid
          · show gpre.crumbsRemaining = crumbCount gpre.cells
            have hnc : crumbCount (updateFun g.cells (posIndex pos) .Empty)
                = crumbCount g.cells - 1 := by
              apply crumbCount_update_crumb_to_empty g.cells hi
              simpa [Game.cellAt] using hcrumb
            simp only [gpre, Game.setCell, Game.cellAt] at hnc hcrumbEq ⊢
            rw [hcrumbEq, hnc]
        · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · show gpre.biteBackTicks ≤ BITE_BACK_TICKS
            simp [gpre, BITE_BACK_TICKS]
          · show gpre.shieldTicks ≤ SHIELD_TICKS
            simpa [gpre, Game.setCell] using hsh
          · show gpre.speedTicks ≤ SPEED_TICKS
            simpa [gpre, Game.setCell] using hsp
          · show gpre.bootsCharges ≤ U8_MAX
            simpa [gpre, Game.setCell] using hbc
          · show gpre.bootsCooldown ≤ BOOTS_COOLDOWN
            simpa [gpre, Game.setCell] using hbcd
        · rcases h.status with ⟨hsc, hl, hpl, hwc⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · show gpre.score ≤ U16_MAX
            simp only [gpre]
            exact satAddU16_le g.score 50
          · show gpre.lives ≤ START_LIVES
            simpa [gpre, Game.setCell] using hl
          · intro hs
            show 0 < gpre.lives
            have hs' : g.status = .Playing := by simpa [gpre, Game.setCell] using hs
            simpa [gpre, Game.setCell] using hpl hs'
          · intro hs
            show gpre.crumbsRemaining = 0
            have hs' : g.status = .Won := by simpa [gpre, Game.setCell] using hs
            have hcz := hwc hs'
            simp [gpre, Game.setCell, hcz]
        · apply h.events.congr
          simp [gpre, Game.setCell]
        · simpa [gpre, Game.setCell] using h.tickLe
      have hwpre : WalkInv gpre := by
        have hset := hw.setCell (p := pos) (c := .Empty) (by decide : Cell.Empty ≠ Cell.Wall)
        rcases hset with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [gpre, Game.setCell, Game.cellAt] using h1
        · simpa [gpre, Game.setCell, Game.cellAt] using h2
        · intro c hc
          change c ∈ g.creatures.map Game.scareCat at hc
          rw [List.mem_map] at hc
          rcases hc with ⟨d, hd, rfl⟩
          have hdwalk := h3 d hd
          have hp1 : (Game.scareCat d).pos = d.pos := by
            unfold Game.scareCat; split <;> rfl
          have hp2 : (Game.scareCat d).home = d.home := by
            unfold Game.scareCat; split <;> rfl
          constructor
          · simpa [gpre, Game.setCell, Game.cellAt, hp1] using hdwalk.1
          · simpa [gpre, Game.setCell, Game.cellAt, hp2] using hdwalk.2
      exact ⟨hpre.emit _, hwpre.emit _⟩
  | Shield =>
      simp only [Game.collectPickup, hcell]
      let gpre : Game := { (g.setCell pos .Empty) with shieldTicks := SHIELD_TICKS }
      change Inv (gpre.emit (.GotShield pos)) ∧ WalkInv (gpre.emit (.GotShield pos))
      have hcrumb : (g.cellAt pos).isCrumbLike = false := by rw [hcell]; rfl
      have hpre : Inv gpre := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [gpre, Game.setCell] using hmb
          · simpa [gpre, Game.setCell] using hhmb
          · simpa [gpre, Game.setCell] using hcntle
          · simpa [gpre, Game.setCell] using hlenb
          · intro c hc
            have hc' : c ∈ g.creatures := by simpa [gpre, Game.setCell] using hc
            exact hcre c hc'
          · show gpre.crumbsRemaining = crumbCount gpre.cells
            have holdCrumb : (g.cells (posIndex pos)).isCrumbLike = false := by
              simpa [Game.cellAt] using hcrumb
            have hnc : crumbCount (updateFun g.cells (posIndex pos) .Empty)
                = crumbCount g.cells := by
              apply crumbCount_update_noncrumb g.cells hi holdCrumb Cell.Empty
              rfl
            simp only [gpre, Game.setCell, Game.cellAt] at hnc hcrumbEq ⊢
            rw [hcrumbEq, hnc]
        · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · show gpre.biteBackTicks ≤ BITE_BACK_TICKS
            simpa [gpre, Game.setCell] using hbb
          · show gpre.shieldTicks ≤ SHIELD_TICKS
            simp [gpre, SHIELD_TICKS]
          · show gpre.speedTicks ≤ SPEED_TICKS
            simpa [gpre, Game.setCell] using hsp
          · show gpre.bootsCharges ≤ U8_MAX
            simpa [gpre, Game.setCell] using hbc
          · show gpre.bootsCooldown ≤ BOOTS_COOLDOWN
            simpa [gpre, Game.setCell] using hbcd
        · apply h.status.congr <;> simp [gpre, Game.setCell]
        · apply h.events.congr; simp [gpre, Game.setCell]
        · simpa [gpre, Game.setCell] using h.tickLe
      have hwpre : WalkInv gpre := by
        have hset := hw.setCell (p := pos) (c := .Empty) (by decide : Cell.Empty ≠ Cell.Wall)
        refine hset.congr (g := g.setCell pos .Empty) ?_ ?_ ?_ ?_
        · simp [gpre]
        · simp [gpre]
        · simp [gpre]
        · simp [gpre]
      exact ⟨hpre.emit _, hwpre.emit _⟩
  | Speed =>
      simp only [Game.collectPickup, hcell]
      let gpre : Game := { (g.setCell pos .Empty) with speedTicks := SPEED_TICKS }
      change Inv (gpre.emit (.GotSpeed pos)) ∧ WalkInv (gpre.emit (.GotSpeed pos))
      have hcrumb : (g.cellAt pos).isCrumbLike = false := by rw [hcell]; rfl
      have hpre : Inv gpre := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [gpre, Game.setCell] using hmb
          · simpa [gpre, Game.setCell] using hhmb
          · simpa [gpre, Game.setCell] using hcntle
          · simpa [gpre, Game.setCell] using hlenb
          · intro c hc
            have hc' : c ∈ g.creatures := by simpa [gpre, Game.setCell] using hc
            exact hcre c hc'
          · show gpre.crumbsRemaining = crumbCount gpre.cells
            have holdCrumb : (g.cells (posIndex pos)).isCrumbLike = false := by
              simpa [Game.cellAt] using hcrumb
            have hnc : crumbCount (updateFun g.cells (posIndex pos) .Empty)
                = crumbCount g.cells := by
              apply crumbCount_update_noncrumb g.cells hi holdCrumb Cell.Empty
              rfl
            simp only [gpre, Game.setCell, Game.cellAt] at hnc hcrumbEq ⊢
            rw [hcrumbEq, hnc]
        · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · show gpre.biteBackTicks ≤ BITE_BACK_TICKS
            simpa [gpre, Game.setCell] using hbb
          · show gpre.shieldTicks ≤ SHIELD_TICKS
            simpa [gpre, Game.setCell] using hsh
          · show gpre.speedTicks ≤ SPEED_TICKS
            simp [gpre, SPEED_TICKS]
          · show gpre.bootsCharges ≤ U8_MAX
            simpa [gpre, Game.setCell] using hbc
          · show gpre.bootsCooldown ≤ BOOTS_COOLDOWN
            simpa [gpre, Game.setCell] using hbcd
        · apply h.status.congr <;> simp [gpre, Game.setCell]
        · apply h.events.congr; simp [gpre, Game.setCell]
        · simpa [gpre, Game.setCell] using h.tickLe
      have hwpre : WalkInv gpre := by
        have hset := hw.setCell (p := pos) (c := .Empty) (by decide : Cell.Empty ≠ Cell.Wall)
        refine hset.congr (g := g.setCell pos .Empty) ?_ ?_ ?_ ?_
        · simp [gpre]
        · simp [gpre]
        · simp [gpre]
        · simp [gpre]
      exact ⟨hpre.emit _, hwpre.emit _⟩
  | Boots =>
      simp only [Game.collectPickup, hcell]
      let gpre : Game := { (g.setCell pos .Empty) with
        bootsCharges := satAddU8 g.bootsCharges BOOTS_CHARGES_ON_PICKUP,
        bootsCooldown := 0 }
      change Inv (gpre.emit (.GotBoots pos)) ∧ WalkInv (gpre.emit (.GotBoots pos))
      have hcrumb : (g.cellAt pos).isCrumbLike = false := by rw [hcell]; rfl
      have hpre : Inv gpre := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [gpre, Game.setCell] using hmb
          · simpa [gpre, Game.setCell] using hhmb
          · simpa [gpre, Game.setCell] using hcntle
          · simpa [gpre, Game.setCell] using hlenb
          · intro c hc
            have hc' : c ∈ g.creatures := by simpa [gpre, Game.setCell] using hc
            exact hcre c hc'
          · show gpre.crumbsRemaining = crumbCount gpre.cells
            have holdCrumb : (g.cells (posIndex pos)).isCrumbLike = false := by
              simpa [Game.cellAt] using hcrumb
            have hnc : crumbCount (updateFun g.cells (posIndex pos) .Empty)
                = crumbCount g.cells := by
              apply crumbCount_update_noncrumb g.cells hi holdCrumb Cell.Empty
              rfl
            simp only [gpre, Game.setCell, Game.cellAt] at hnc hcrumbEq ⊢
            rw [hcrumbEq, hnc]
        · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · show gpre.biteBackTicks ≤ BITE_BACK_TICKS
            simpa [gpre, Game.setCell] using hbb
          · show gpre.shieldTicks ≤ SHIELD_TICKS
            simpa [gpre, Game.setCell] using hsh
          · show gpre.speedTicks ≤ SPEED_TICKS
            simpa [gpre, Game.setCell] using hsp
          · show gpre.bootsCharges ≤ U8_MAX
            simp only [gpre]
            exact satAddU8_le _ _
          · show gpre.bootsCooldown ≤ BOOTS_COOLDOWN
            simp [gpre, BOOTS_COOLDOWN]
        · apply h.status.congr <;> simp [gpre, Game.setCell]
        · apply h.events.congr; simp [gpre, Game.setCell]
        · simpa [gpre, Game.setCell] using h.tickLe
      have hwpre : WalkInv gpre := by
        have hset := hw.setCell (p := pos) (c := .Empty) (by decide : Cell.Empty ≠ Cell.Wall)
        refine hset.congr (g := g.setCell pos .Empty) ?_ ?_ ?_ ?_
        · simp [gpre]
        · simp [gpre]
        · simp [gpre]
        · simp [gpre]
      exact ⟨hpre.emit _, hwpre.emit _⟩

/-! ## Creature transforms, reset, lives, contact -/

theorem resetCreature_valid {c : Creature} (hc : CreatureValid c) :
    CreatureValid (Game.resetCreature c) := by
  unfold CreatureValid at hc ⊢
  rcases hc with ⟨h1, h2, hs, hr, ht⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Game.resetCreature] using h2
  · simpa [Game.resetCreature] using h2
  · simp [Game.resetCreature, CAT_SCARED_TICKS]
  · simp [Game.resetCreature, CAT_RESPAWN_TICKS]
  · simp [Game.resetCreature]

theorem scareCat_valid {c : Creature} (hc : CreatureValid c) :
    CreatureValid (Game.scareCat c) := by
  unfold CreatureValid at hc ⊢
  rcases hc with ⟨h1, h2, hs, hr, ht⟩
  unfold Game.scareCat
  split
  · refine ⟨h1, h2, ?_, ?_, ht⟩
    · simp [CAT_SCARED_TICKS]
    · simpa [CAT_RESPAWN_TICKS] using hr
  · exact ⟨h1, h2, hs, hr, ht⟩

theorem bittenCat_valid {c : Creature} (hc : CreatureValid c) :
    CreatureValid ({ c with respawn := CAT_RESPAWN_TICKS, scared := 0, pos := c.home, dir := .Up } : Creature) := by
  unfold CreatureValid at hc ⊢
  rcases hc with ⟨h1, h2, hs, hr, ht⟩
  refine ⟨?_, h2, ?_, ?_, ht⟩
  · simpa using h2
  · simp [CAT_SCARED_TICKS]
  · simp [CAT_RESPAWN_TICKS]

theorem resetPositions_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv (g.resetPositions) ∧ WalkInv (g.resetPositions) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show inBounds g.mouseHome; exact hhmb
      · show inBounds g.mouseHome; exact hhmb
      · show g.creatureCount ≤ MAX_CREATURES; exact hcntle
      · show (g.creatures.map Game.resetCreature).length = g.creatureCount
        rw [List.length_map, hlenb]
      · intro c hc
        change c ∈ g.creatures.map Game.resetCreature at hc
        rw [List.mem_map] at hc
        rcases hc with ⟨d, hd, rfl⟩
        exact resetCreature_valid (hcre d hd)
      · show g.crumbsRemaining = crumbCount g.cells
        exact hcrumbEq
    · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show (0 : Nat) ≤ BITE_BACK_TICKS; omega
      · show (0 : Nat) ≤ SHIELD_TICKS; omega
      · show (0 : Nat) ≤ SPEED_TICKS; omega
      · show g.bootsCharges ≤ U8_MAX; exact hbc
      · show (0 : Nat) ≤ BOOTS_COOLDOWN; omega
    · rcases h.status with ⟨hsc, hl, hpl, hwc⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show g.score ≤ U16_MAX; exact hsc
      · show g.lives ≤ START_LIVES; exact hl
      · intro hs
        have hs' : g.status = .Playing := by simpa [Game.resetPositions] using hs
        show 0 < g.lives
        exact hpl hs'
      · intro hs
        have hs' : g.status = .Won := by simpa [Game.resetPositions] using hs
        show g.crumbsRemaining = 0
        exact hwc hs'
    · apply h.events.congr; simp [Game.resetPositions]
    · simpa [Game.resetPositions] using h.tickLe
  · rcases hw with ⟨hwm, hwhm, hwc⟩
    refine ⟨?_, ?_, ?_⟩
    · show g.cellAt g.mouseHome ≠ Cell.Wall; exact hwhm
    · show g.cellAt g.mouseHome ≠ Cell.Wall; exact hwhm
    · intro c hc
      change c ∈ g.creatures.map Game.resetCreature at hc
      rw [List.mem_map] at hc
      rcases hc with ⟨d, hd, rfl⟩
      have hwold := hwc d hd
      constructor
      · simpa [Game.resetCreature, Game.resetPositions, Game.cellAt] using hwold.2
      · simpa [Game.resetCreature, Game.resetPositions, Game.cellAt] using hwold.2

theorem loseLife_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv (g.loseLife) ∧ WalkInv (g.loseLife) := by
  unfold Game.loseLife
  let lives : Nat := if g.lives > 0 then g.lives - 1 else g.lives
  let g1 : Game := ({ g with lives := lives }).emit (.LifeLost lives)
  change Inv (if lives = 0 then
      ({ g1 with status := .GameOver }).emit .GameOver
    else g1.resetPositions) ∧
    WalkInv (if lives = 0 then
      ({ g1 with status := .GameOver }).emit .GameOver
    else g1.resetPositions)
  by_cases hz : lives = 0
  · simp only [ite_eq_left hz]
    let g2 : Game := ({ g1 with status := .GameOver }).emit .GameOver
    change Inv g2 ∧ WalkInv g2
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply h.state.congr <;> simp [g2, g1, Game.emit]
      · apply h.timers.congr <;> simp [g2, g1, Game.emit]
      · rcases h.status with ⟨hsc, hl, hpl, hwc⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · show g2.score ≤ U16_MAX; simpa [g2, g1, Game.emit] using hsc
        · show g2.lives ≤ START_LIVES
          have hl0 : g2.lives = 0 := by simp [g2, g1, Game.emit, lives, hz]
          rw [hl0]; omega
        · intro hs
          have hsG : g2.status = .GameOver := by simp [g2, Game.emit]
          rw [hsG] at hs
          cases hs
        · intro hs
          have hsG : g2.status = .GameOver := by simp [g2, Game.emit]
          rw [hsG] at hs
          cases hs
      · refine ⟨?_⟩
        simp only [g2, g1, Game.emit]
        exact length_pushEvent_le
          (length_pushEvent_le h.events.eventsLen (.LifeLost lives)) .GameOver
      · simpa [g2, g1, Game.emit] using h.tickLe
    · rcases hw with ⟨hm, hhm, hcw⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [g2, g1, Game.emit, Game.cellAt] using hm
      · simpa [g2, g1, Game.emit, Game.cellAt] using hhm
      · intro c hc
        have hc' : c ∈ g.creatures := by simpa [g2, g1, Game.emit] using hc
        simpa [g2, g1, Game.emit, Game.cellAt] using hcw c hc'
  · simp only [ite_eq_right hz]
    have hlivesPos : 0 < lives := by
      by_cases hgpos : g.lives > 0
      · simp [lives, hgpos] at hz ⊢
        omega
      · simp [lives, hgpos] at hz ⊢
        omega
    have hg1 : Inv g1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply h.state.congr <;> simp [g1, Game.emit]
      · apply h.timers.congr <;> simp [g1, Game.emit]
      · rcases h.status with ⟨hsc, hl, hpl, hwc⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · show g1.score ≤ U16_MAX; simpa [g1, Game.emit] using hsc
        · show g1.lives ≤ START_LIVES
          show lives ≤ START_LIVES
          by_cases hgpos : g.lives > 0
          · simp [lives, hgpos]; omega
          · simp [lives, hgpos]; omega
        · intro hs
          show 0 < g1.lives
          show 0 < lives
          exact hlivesPos
        · intro hs
          show g1.crumbsRemaining = 0
          have hs' : g.status = .Won := by simpa [g1, Game.emit] using hs
          simpa [g1, Game.emit] using hwc hs'
      · refine ⟨?_⟩
        simp only [g1, Game.emit]
        exact length_pushEvent_le h.events.eventsLen (.LifeLost lives)
      · simpa [g1, Game.emit] using h.tickLe
    have hw1 : WalkInv g1 := by
      rcases hw with ⟨hm, hhm, hcw⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [g1, Game.emit, Game.cellAt] using hm
      · simpa [g1, Game.emit, Game.cellAt] using hhm
      · intro c hc
        have hc' : c ∈ g.creatures := by simpa [g1, Game.emit] using hc
        simpa [g1, Game.emit, Game.cellAt] using hcw c hc'
    exact resetPositions_preserves hg1 hw1

theorem harmBy_preserves {g : Game} {kind : CreatureKind} {pos : Pos}
    (h : Inv g) (hw : WalkInv g) :
    Inv (g.harmBy kind pos) ∧ WalkInv (g.harmBy kind pos) := by
  unfold Game.harmBy
  split
  · rename_i hsh
    let pre : Game := { g with shieldTicks := 0 }
    change Inv (pre.emit (.ShieldAbsorbed kind pos)) ∧
      WalkInv (pre.emit (.ShieldAbsorbed kind pos))
    have hpre : Inv pre := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply h.state.congr <;> simp [pre]
      · rcases h.timers with ⟨hbb, hshle, hsp, hbc, hbcd⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · show pre.biteBackTicks ≤ BITE_BACK_TICKS
          simpa [pre] using hbb
        · show pre.shieldTicks ≤ SHIELD_TICKS
          simp [pre, SHIELD_TICKS]
        · show pre.speedTicks ≤ SPEED_TICKS
          simpa [pre] using hsp
        · show pre.bootsCharges ≤ U8_MAX
          simpa [pre] using hbc
        · show pre.bootsCooldown ≤ BOOTS_COOLDOWN
          simpa [pre] using hbcd
      · apply h.status.congr <;> simp [pre]
      · apply h.events.congr; simp [pre]
      · simpa [pre] using h.tickLe
    have hprew : WalkInv pre := by
      rcases hw with ⟨hm, hhm, hcw⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [pre, Game.cellAt] using hm
      · simpa [pre, Game.cellAt] using hhm
      · intro c hc
        have hc' : c ∈ g.creatures := by simpa [pre] using hc
        simpa [pre, Game.cellAt] using hcw c hc'
    exact ⟨hpre.emit _, hprew.emit _⟩
  · exact loseLife_preserves (h.emit (.HitBy kind pos)) (hw.emit (.HitBy kind pos))

theorem applyContact_preserves {g : Game} (h : Inv g) (hw : WalkInv g)
    (idx : Nat) (kind : CreatureKind) (pos : Pos) (scared : Nat) :
    Inv (g.applyContact idx kind pos scared) ∧
      WalkInv (g.applyContact idx kind pos scared) := by
  cases kind with
  | Cat =>
      unfold Game.applyContact
      by_cases hs : scared > 0
      · simp only [ite_eq_left hs]
        let g1 : Game := { g with score := satAddU16 g.score 200 }
        let g2 : Game := g1.modifyCreatureAt idx (fun c =>
          ({ c with respawn := CAT_RESPAWN_TICKS, scared := 0, pos := c.home, dir := .Up } : Creature))
        change Inv (g2.emit (.BitCat .Cat pos)) ∧
          WalkInv (g2.emit (.BitCat .Cat pos))
        have hg1 : Inv g1 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · apply h.state.congr <;> simp [g1]
          · apply h.timers.congr <;> simp [g1]
          · rcases h.status with ⟨hsc, hl, hpl, hwc⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · show g1.score ≤ U16_MAX
              exact satAddU16_le g.score 200
            · show g1.lives ≤ START_LIVES
              simpa [g1] using hl
            · intro hst
              show 0 < g1.lives
              have hst' : g.status = .Playing := by simpa [g1] using hst
              simpa [g1] using hpl hst'
            · intro hst
              show g1.crumbsRemaining = 0
              have hst' : g.status = .Won := by simpa [g1] using hst
              simpa [g1] using hwc hst'
          · apply h.events.congr; simp [g1]
          · simpa [g1] using h.tickLe
        have hg1w : WalkInv g1 := by
          rcases hw with ⟨hm, hhm, hcw⟩
          refine ⟨?_, ?_, ?_⟩
          · simpa [g1, Game.cellAt] using hm
          · simpa [g1, Game.cellAt] using hhm
          · intro c hc
            have hc' : c ∈ g.creatures := by simpa [g1] using hc
            simpa [g1, Game.cellAt] using hcw c hc'
        have hg2 : Inv g2 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · apply hg1.state.modifyCreatureAt idx
            intro c hc
            exact bittenCat_valid hc
          · apply hg1.timers.congr <;> simp [g2]
          · apply hg1.status.congr <;> simp [g2]
          · apply hg1.events.congr; simp [g2]
          · simpa [g2] using hg1.tickLe
        have hg2w : WalkInv g2 := by
          have hmod := hg1w.modifyCreatureAt idx (fun c =>
            ({ c with respawn := CAT_RESPAWN_TICKS, scared := 0, pos := c.home, dir := .Up } : Creature))
            (by
              intro c hp1 hp2
              constructor
              · simpa using hp2
              · simpa using hp2)
          change WalkInv (g1.modifyCreatureAt idx (fun c =>
            ({ c with respawn := CAT_RESPAWN_TICKS, scared := 0, pos := c.home, dir := .Up } : Creature)))
          exact hmod
        exact ⟨hg2.emit _, hg2w.emit _⟩
      · simp only [ite_eq_right hs]
        exact harmBy_preserves h hw
  | Dog =>
      unfold Game.applyContact
      by_cases hf : g.isFriendlyKind .Dog = true
      · simp only [ite_eq_left hf]
        exact ⟨h.emit (.FriendNudge .Dog pos), hw.emit (.FriendNudge .Dog pos)⟩
      · simp only [ite_eq_right hf]
        exact harmBy_preserves h hw
  | Squirrel =>
      unfold Game.applyContact
      exact ⟨h, hw⟩
  | Snake =>
      unfold Game.applyContact
      exact harmBy_preserves h hw
  | Hawk =>
      unfold Game.applyContact
      exact harmBy_preserves h hw
  | Owl =>
      unfold Game.applyContact
      by_cases hf : g.isFriendlyKind .Owl = true
      · simp only [ite_eq_left hf]
        exact ⟨h.emit (.FriendNudge .Owl pos), hw.emit (.FriendNudge .Owl pos)⟩
      · simp only [ite_eq_right hf]
        exact harmBy_preserves h hw

theorem checkContactAt_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (idx : Nat) :
    Inv (g.checkContactAt idx) ∧ WalkInv (g.checkContactAt idx) := by
  unfold Game.checkContactAt
  cases hget : g.creatures[idx]? with
  | none => simp only [hget]; exact ⟨h, hw⟩
  | some c =>
      simp only [hget]
      split
      · exact ⟨h, hw⟩
      · exact applyContact_preserves h hw idx c.kind c.pos c.scared

theorem resolveContactAux_preserves (indices : List Nat) :
    ∀ (g : Game), Inv g → WalkInv g →
      Inv (Game.resolveContactAux g indices) ∧
        WalkInv (Game.resolveContactAux g indices) := by
  induction indices with
  | nil =>
      intro g h hw
      simp only [Game.resolveContactAux]
      exact ⟨h, hw⟩
  | cons i rest ih =>
      intro g h hw
      simp only [Game.resolveContactAux]
      by_cases hs : g.status ≠ Status.Playing
      · simp only [ite_eq_left hs]
        exact ⟨h, hw⟩
      · simp only [ite_eq_right hs]
        have hnext := checkContactAt_preserves h hw i
        exact ih (g.checkContactAt i) hnext.1 hnext.2

theorem resolveMouseCreatureContact_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv (g.resolveMouseCreatureContact) ∧ WalkInv (g.resolveMouseCreatureContact) := by
  unfold Game.resolveMouseCreatureContact
  exact resolveContactAux_preserves (List.range g.creatureCount) g h hw

/-! ## Mouse actions -/

theorem Inv.setMouseDir {g : Game} (h : Inv g) (d : Dir) :
    Inv { g with mouseDir := d } := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply h.state.congr <;> simp
  · apply h.timers.congr <;> simp
  · apply h.status.congr <;> simp
  · apply h.events.congr; simp
  · simpa using h.tickLe

theorem WalkInv.setMouseDir {g : Game} (h : WalkInv g) (d : Dir) :
    WalkInv { g with mouseDir := d } := by
  apply h.congr <;> simp [Game.cellAt]

theorem Inv.setMouse {g : Game} (h : Inv g) {p : Pos} (hb : inBounds p) :
    Inv { g with mouse := p } := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show inBounds p; exact hb
    · show inBounds g.mouseHome; exact hhmb
    · show g.creatureCount ≤ MAX_CREATURES; exact hcntle
    · show g.creatures.length = g.creatureCount; exact hlenb
    · intro c hc
      exact hcre c (by simpa using hc)
    · show g.crumbsRemaining = crumbCount g.cells; exact hcrumbEq
  · apply h.timers.congr <;> simp
  · apply h.status.congr <;> simp
  · apply h.events.congr; simp
  · simpa using h.tickLe

theorem WalkInv.setMouse {g : Game} (h : WalkInv g) {p : Pos}
    (hw : g.cellAt p ≠ Cell.Wall) : WalkInv { g with mouse := p } := by
  rcases h with ⟨hm, hhm, hcw⟩
  refine ⟨?_, ?_, ?_⟩
  · show ({ g with mouse := p } : Game).cellAt p ≠ Cell.Wall
    simpa [Game.cellAt] using hw
  · show ({ g with mouse := p } : Game).cellAt g.mouseHome ≠ Cell.Wall
    simpa [Game.cellAt] using hhm
  · intro c hc
    have hc' : c ∈ g.creatures := by simpa using hc
    have hw' := hcw c hc'
    constructor
    · simpa [Game.cellAt] using hw'.1
    · simpa [Game.cellAt] using hw'.2

theorem tryStepMouse_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (dir : Dir) :
    Inv (g.tryStepMouse dir).1 ∧ WalkInv (g.tryStepMouse dir).1 := by
  unfold Game.tryStepMouse
  by_cases hs : g.status ≠ Status.Playing
  · simp only [ite_eq_left hs]
    exact ⟨h, hw⟩
  · simp only [ite_eq_right hs]
    cases hpos : Game.posInDir g.mouse dir with
    | none =>
        simp only [hpos]
        exact ⟨h.emit .Blocked, hw.emit .Blocked⟩
    | some next =>
        simp only [hpos]
        by_cases hcan : g.canWalk next = false
        · simp only [ite_eq_left hcan]
          exact ⟨h.emit .Blocked, hw.emit .Blocked⟩
        · simp only [ite_eq_right hcan]
          have hcanTrue : g.canWalk next = true := by
            cases h : g.canWalk next <;> simp_all
          have hb : inBounds next := Game.canWalk_inBounds hcanTrue
          have hnw : g.cellAt next ≠ Cell.Wall := Game.canWalk_not_wall hcanTrue
          have h0 : Inv ({ g with mouse := next } : Game) := h.setMouse hb
          have h0w : WalkInv ({ g with mouse := next } : Game) := hw.setMouse hnw
          generalize hg0eq : ({ g with mouse := next } : Game) = g0
          have hg0 : Inv g0 := hg0eq ▸ h0
          have hg0w : WalkInv g0 := hg0eq ▸ h0w
          have h1 : Inv (g0.emit (.Moved next)) := hg0.emit (.Moved next)
          have h1w : WalkInv (g0.emit (.Moved next)) := hg0w.emit (.Moved next)
          generalize hg1eq : g0.emit (.Moved next) = g1
          have hg1 : Inv g1 := hg1eq ▸ h1
          have hg1w : WalkInv g1 := hg1eq ▸ h1w
          have h2raw : Inv (g1.collectPickup next) ∧ WalkInv (g1.collectPickup next) :=
            collectPickup_preserves hg1 hg1w hb
          generalize hg2eq : g1.collectPickup next = g2
          have hg2 : Inv g2 := hg2eq ▸ h2raw.1
          have hg2w : WalkInv g2 := hg2eq ▸ h2raw.2
          by_cases hst : g2.status ≠ Status.Playing
          · simp only [ite_eq_left hst]
            exact ⟨hg2, hg2w⟩
          · simp only [ite_eq_right hst]
            exact resolveMouseCreatureContact_preserves hg2 hg2w

theorem doMove_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (dir : Dir) :
    Inv (g.doMove dir) ∧ WalkInv (g.doMove dir) := by
  unfold Game.doMove
  by_cases hd : (!dir.isSome) = true
  · simp only [ite_eq_left hd]
    exact ⟨h, hw⟩
  · simp only [ite_eq_right hd]
    generalize hg1eq : ({ g with mouseDir := dir } : Game) = g1
    have hg1 : Inv g1 := hg1eq ▸ h.setMouseDir dir
    have hg1w : WalkInv g1 := hg1eq ▸ hw.setMouseDir dir
    cases htr : g1.tryStepMouse dir with
    | mk g2 moved =>
        have hstep : Inv g2 ∧ WalkInv g2 := by
          have hp := tryStepMouse_preserves hg1 hg1w dir
          simp only [htr] at hp
          exact hp
        by_cases hst : g2.status ≠ Status.Playing
        · simp only [ite_eq_left hst]
          exact hstep
        · simp only [ite_eq_right hst]
          by_cases hsp : (moved && g2.speedTicks > 0) = true
          · simp only [ite_eq_left hsp]
            exact tryStepMouse_preserves hstep.1 hstep.2 dir
          · simp only [ite_eq_right hsp]
            exact hstep

theorem finishContact_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv (Game.finishContact g) ∧ WalkInv (Game.finishContact g) := by
  unfold Game.finishContact
  by_cases hs : g.status ≠ Status.Playing
  · simp only [ite_eq_left hs]
    exact ⟨h, hw⟩
  · simp only [ite_eq_right hs]
    exact resolveMouseCreatureContact_preserves h hw

theorem jumpUpdate_preserves {g : Game} (h : Inv g) (hw : WalkInv g)
    {landing : Pos} (hb : inBounds landing) (hnw : g.cellAt landing ≠ Cell.Wall) :
    Inv (Game.jumpUpdate g landing) ∧ WalkInv (Game.jumpUpdate g landing) := by
  unfold Game.jumpUpdate
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show inBounds landing; exact hb
      · show inBounds g.mouseHome; exact hhmb
      · show g.creatureCount ≤ MAX_CREATURES; exact hcntle
      · show g.creatures.length = g.creatureCount; exact hlenb
      · intro c hc
        exact hcre c (by simpa using hc)
      · show g.crumbsRemaining = crumbCount g.cells; exact hcrumbEq
    · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show g.biteBackTicks ≤ BITE_BACK_TICKS; exact hbb
      · show g.shieldTicks ≤ SHIELD_TICKS; exact hsh
      · show g.speedTicks ≤ SPEED_TICKS; exact hsp
      · show g.bootsCharges - 1 ≤ U8_MAX; omega
      · show (BOOTS_COOLDOWN : Nat) ≤ BOOTS_COOLDOWN
        simp [BOOTS_COOLDOWN]
    · apply h.status.congr <;> simp
    · apply h.events.congr; simp
    · simpa using h.tickLe
  · rcases hw with ⟨hm, hhm, hcw⟩
    refine ⟨?_, ?_, ?_⟩
    · show ({ g with bootsCharges := g.bootsCharges - 1,
                        bootsCooldown := BOOTS_COOLDOWN,
                        mouse := landing } : Game).cellAt landing ≠ Cell.Wall
      simpa [Game.cellAt] using hnw
    · show ({ g with bootsCharges := g.bootsCharges - 1,
                        bootsCooldown := BOOTS_COOLDOWN,
                        mouse := landing } : Game).cellAt g.mouseHome ≠ Cell.Wall
      simpa [Game.cellAt] using hhm
    · intro c hc
      have hc' : c ∈ g.creatures := by simpa using hc
      have hw' := hcw c hc'
      constructor
      · simpa [Game.cellAt] using hw'.1
      · simpa [Game.cellAt] using hw'.2

theorem jumpFinish_preserves {g : Game} (h : Inv g) (hw : WalkInv g)
    (landing : Pos) (hb : inBounds landing) (hnw : g.cellAt landing ≠ Cell.Wall) :
    Inv (Game.jumpFinish g landing) ∧ WalkInv (Game.jumpFinish g landing) := by
  have hup := jumpUpdate_preserves h hw hb hnw
  have hemit1 : Inv ((g.jumpUpdate landing).emit (.Jumped landing)) :=
    hup.1.emit (.Jumped landing)
  have hemit2 : WalkInv ((g.jumpUpdate landing).emit (.Jumped landing)) :=
    hup.2.emit (.Jumped landing)
  have hcol := collectPickup_preserves hemit1 hemit2 hb
  unfold Game.jumpFinish Game.jumpCollect Game.jumpEmit
  exact finishContact_preserves hcol.1 hcol.2

theorem jumpDir_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (dir : Dir) :
    Inv (g.jumpDir dir) ∧ WalkInv (g.jumpDir dir) := by
  unfold Game.jumpDir
  by_cases hno : (g.bootsCharges = 0 || g.bootsCooldown > 0) = true
  · simp only [ite_eq_left hno]
    exact ⟨h.emit .Blocked, hw.emit .Blocked⟩
  · simp only [ite_eq_right hno]
    cases hm : Game.posInDir g.mouse dir with
    | none =>
        simp only [hm]
        exact ⟨h.emit .Blocked, hw.emit .Blocked⟩
    | some mid =>
        simp only [hm]
        cases hl : Game.posInDir mid dir with
        | none =>
            simp only [hl]
            exact ⟨h.emit .Blocked, hw.emit .Blocked⟩
        | some landing =>
            simp only [hl]
            by_cases hcan : g.canWalk landing = false
            · simp only [ite_eq_left hcan]
              exact ⟨h.emit .Blocked, hw.emit .Blocked⟩
            · simp only [ite_eq_right hcan]
              have hcanTrue : g.canWalk landing = true := by
                cases hh : g.canWalk landing <;> simp_all
              have hb : inBounds landing := Game.canWalk_inBounds hcanTrue
              have hnw : g.cellAt landing ≠ Cell.Wall := Game.canWalk_not_wall hcanTrue
              exact jumpFinish_preserves h hw landing hb hnw

theorem doJump_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (dir : Dir) :
    Inv (g.doJump dir) ∧ WalkInv (g.doJump dir) := by
  unfold Game.doJump
  by_cases hd : (!dir.isSome) = true
  · simp only [ite_eq_left hd]
    exact ⟨h.emit .Blocked, hw.emit .Blocked⟩
  · simp only [ite_eq_right hd]
    exact jumpDir_preserves (h.setMouseDir dir) (hw.setMouseDir dir) dir

/-! ## Creature movement -/

theorem countCrumbsUpTo_pos_of_crumb (cells : Nat → Cell) :
    ∀ {i n : Nat}, i < n → (cells i).isCrumbLike = true →
      0 < countCrumbsUpTo cells n := by
  intro i n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro hi hc
      by_cases hlt : i < n
      · have hpos := ih hlt hc
        simp only [countCrumbsUpTo]
        omega
      · have heq : i = n := by omega
        subst i
        simp [countCrumbsUpTo, hc]

theorem posInDir_some_ne {p q : Pos} {d : Dir} (hd : d.isSome = true)
    (h : Game.posInDir p d = some q) : q ≠ p := by
  intro hqp
  subst q
  have hb : inBounds p := by
    by_cases hbp : inBounds p
    · exact hbp
    · have hnone : Game.posInDir p d = none := by
        unfold Game.posInDir
        rw [ite_eq_right hbp]
      rw [hnone] at h
      cases h
  cases d with
  | None => simp [Dir.isSome] at hd
  | Up =>
      by_cases hr : p.r = 0
      · simp [Game.posInDir, hb, hr] at h
      · simp only [Game.posInDir, ite_eq_left hb, ite_eq_right hr] at h
        have hq : ({ r := p.r - 1, c := p.c } : Pos) = p := Option.some.inj h
        have hrEq : p.r - 1 = p.r := congrArg Pos.r hq
        omega
  | Down =>
      by_cases hlt : p.r + 1 < ROWS
      · simp only [Game.posInDir, ite_eq_left hb, ite_eq_left hlt] at h
        have hq : ({ r := p.r + 1, c := p.c } : Pos) = p := Option.some.inj h
        have hrEq : p.r + 1 = p.r := congrArg Pos.r hq
        omega
      · simp [Game.posInDir, hb, hlt] at h
  | Left =>
      by_cases hc : p.c = 0
      · simp [Game.posInDir, hb, hc] at h
      · simp only [Game.posInDir, ite_eq_left hb, ite_eq_right hc] at h
        have hq : ({ r := p.r, c := p.c - 1 } : Pos) = p := Option.some.inj h
        have hcEq : p.c - 1 = p.c := congrArg Pos.c hq
        omega
  | Right =>
      by_cases hlt : p.c + 1 < COLS
      · simp only [Game.posInDir, ite_eq_left hb, ite_eq_left hlt] at h
        have hq : ({ r := p.r, c := p.c + 1 } : Pos) = p := Option.some.inj h
        have hcEq : p.c + 1 = p.c := congrArg Pos.c hq
        omega
      · simp [Game.posInDir, hb, hlt] at h

theorem stepCreature_valid_walk (g : Game) (c : Creature) (dir : Dir)
    (hc : CreatureValid c) (hwp : g.cellAt c.pos ≠ Cell.Wall)
    (hwh : g.cellAt c.home ≠ Cell.Wall) :
    CreatureValid (g.stepCreature c dir).1 ∧
      (g.cellAt (g.stepCreature c dir).1.pos ≠ Cell.Wall ∧
       g.cellAt (g.stepCreature c dir).1.home ≠ Cell.Wall) := by
  unfold Game.stepCreature
  by_cases hd : (!dir.isSome) = true
  · simp only [ite_eq_left hd]
    exact ⟨hc, hwp, hwh⟩
  · simp only [ite_eq_right hd]
    cases hp : Game.posInDir c.pos dir with
    | none =>
        simp only [hp]
        exact ⟨hc, hwp, hwh⟩
    | some next =>
        simp only [hp]
        by_cases hcan : (!g.canWalk next) = true
        · simp only [ite_eq_left hcan]
          exact ⟨hc, hwp, hwh⟩
        · simp only [ite_eq_right hcan]
          have hct : g.canWalk next = true := by
            cases hh : g.canWalk next <;> simp_all
          have hb : inBounds next := Game.canWalk_inBounds hct
          have hnw : g.cellAt next ≠ Cell.Wall := Game.canWalk_not_wall hct
          unfold CreatureValid at hc ⊢
          rcases hc with ⟨h1, h2, hs, hr, ht⟩
          refine ⟨⟨hb, h2, hs, hr, ht⟩, ?_⟩
          exact ⟨hnw, hwh⟩

theorem stepCreature_moved_ne {g : Game} {c : Creature} {dir : Dir}
    (h : (g.stepCreature c dir).2 = true) :
    (g.stepCreature c dir).1.pos ≠ c.pos := by
  unfold Game.stepCreature at h ⊢
  by_cases hd : (!dir.isSome) = true
  · simp only [ite_eq_left hd] at h
    cases h
  · simp only [ite_eq_right hd] at h ⊢
    have hds : dir.isSome = true := by
      cases hh : dir.isSome <;> simp_all
    cases hp : Game.posInDir c.pos dir with
    | none => simp only [hp] at h; cases h
    | some next =>
        simp only [hp] at h ⊢
        by_cases hcan : (!g.canWalk next) = true
        · simp only [ite_eq_left hcan] at h; cases h
        · simp only [ite_eq_right hcan] at h ⊢
          have hne := posInDir_some_ne hds hp
          intro heq
          apply hne
          exact heq

theorem crumbSwap_preserves {g : Game} {here prev : Pos}
    (h : Inv g) (hw : WalkInv g)
    (hhere : g.cellAt here = .Crumb) (hprev : g.cellAt prev = .Empty)
    (hneq : here ≠ prev) (hbHere : inBounds here) (hbPrev : inBounds prev) :
    Inv ((g.setCell here .Empty).setCell prev .Crumb) ∧
      WalkInv ((g.setCell here .Empty).setCell prev .Crumb) := by
  have hiHere : posIndex here < GRID_CELLS := posIndex_lt_of_inBounds hbHere
  have hiPrev : posIndex prev < GRID_CELLS := posIndex_lt_of_inBounds hbPrev
  have hcellHere : (g.cells (posIndex here)).isCrumbLike = true := by
    have hh : g.cells (posIndex here) = .Crumb := by simpa [Game.cellAt] using hhere
    rw [hh]; rfl
  have hcount1 : crumbCount (updateFun g.cells (posIndex here) .Empty)
      = crumbCount g.cells - 1 :=
    crumbCount_update_crumb_to_empty g.cells hiHere hcellHere
  have hposCount : 0 < crumbCount g.cells :=
    countCrumbsUpTo_pos_of_crumb g.cells (by simpa [crumbCount] using hiHere) hcellHere
  have hidxNe : posIndex prev ≠ posIndex here := by
    intro heq
    exact hneq (posIndex_inj hbHere hbPrev heq.symm)
  have hcellPrevAfter : (updateFun g.cells (posIndex here) .Empty (posIndex prev)) = .Empty := by
    simp [updateFun, hidxNe, Game.cellAt] at hprev ⊢
    exact hprev
  have hcount2 : crumbCount (updateFun (updateFun g.cells (posIndex here) .Empty)

      (posIndex prev) .Crumb)
      = crumbCount g.cells := by
    have := crumbCount_update_empty_to_crumb
      (updateFun g.cells (posIndex here) .Empty) hiPrev hcellPrevAfter
    rw [this, hcount1]
    omega
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases h.state with ⟨hmb, hhmb, hcntle, hlenb, hcre, hcrumbEq⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hmb
      · exact hhmb
      · exact hcntle
      · exact hlenb
      · intro c hc
        have hc' : c ∈ g.creatures := by simpa [Game.setCell] using hc
        exact hcre c hc'
      · show g.crumbsRemaining = crumbCount (updateFun (updateFun g.cells (posIndex here) .Empty) (posIndex prev) .Crumb)
        rw [hcrumbEq, hcount2]
    · apply h.timers.congr <;> simp [Game.setCell]
    · apply h.status.congr <;> simp [Game.setCell]
    · apply h.events.congr; simp [Game.setCell]
    · simpa [Game.setCell] using h.tickLe
  · have hw1 := hw.setCell (p := here) (c := .Empty) (by decide : Cell.Empty ≠ Cell.Wall)
    have hw2 := hw1.setCell (p := prev) (c := .Crumb) (by decide : Cell.Crumb ≠ Cell.Wall)
    exact hw2.congr (g := (g.setCell here .Empty).setCell prev .Crumb) rfl rfl rfl rfl

/-! ## Creature movement preservation -/

theorem moveCat_spec {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) :
    Inv (g.moveCat c).2.2 ∧ WalkInv (g.moveCat c).2.2 ∧
      CreatureValid (g.moveCat c).1 ∧
      ((g.moveCat c).2.2.cellAt (g.moveCat c).1.pos ≠ Cell.Wall ∧
       (g.moveCat c).2.2.cellAt (g.moveCat c).1.home ≠ Cell.Wall) := by
  have hcvalid : CreatureValid c := h.state.creaturesValid c hmem
  have hcw := hw.creaturesWalk c hmem
  unfold Game.moveCat
  dsimp only
  generalize hdir : (if c.scared > 0 then g.pickDirAway c.pos c.dir g.mouse
    else g.pickDirToward c.pos c.dir g.mouse) = dir
  have hs := stepCreature_valid_walk g c dir hcvalid hcw.1 hcw.2
  exact ⟨h, hw, hs.1, hs.2⟩

theorem moveDog_spec {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) :
    Inv (g.moveDog c).2.2 ∧ WalkInv (g.moveDog c).2.2 ∧
      CreatureValid (g.moveDog c).1 ∧
      ((g.moveDog c).2.2.cellAt (g.moveDog c).1.pos ≠ Cell.Wall ∧
       (g.moveDog c).2.2.cellAt (g.moveDog c).1.home ≠ Cell.Wall) := by
  have hcvalid : CreatureValid c := h.state.creaturesValid c hmem
  have hcw := hw.creaturesWalk c hmem
  unfold Game.moveDog
  by_cases hsh : g.shieldTicks > 0
  · simp only [ite_eq_left hsh]
    exact ⟨h, hw, hcvalid, hcw⟩
  · simp only [ite_eq_right hsh]
    generalize hdir : g.pickDirToward c.pos c.dir g.mouse = dir
    have hs := stepCreature_valid_walk g c dir hcvalid hcw.1 hcw.2
    exact ⟨h, hw, hs.1, hs.2⟩

theorem creatureValid_withDir {c : Creature} {d : Dir} (hc : CreatureValid c) :
    CreatureValid ({ c with dir := d } : Creature) := by
  unfold CreatureValid at hc ⊢
  exact hc

theorem creatureValid_timer0 {c : Creature} (hc : CreatureValid c) :
    CreatureValid ({ c with timer := 0 } : Creature) := by
  unfold CreatureValid at hc ⊢
  rcases hc with ⟨h1, h2, hs, hr, ht⟩
  exact ⟨h1, h2, hs, hr, by simp⟩

theorem creatureValid_timer1 {c : Creature} (hc : CreatureValid c) (_h0 : c.timer = 0) :
    CreatureValid ({ c with timer := 1 } : Creature) := by
  unfold CreatureValid at hc ⊢
  rcases hc with ⟨h1, h2, hs, hr, ht⟩
  exact ⟨h1, h2, hs, hr, by simp⟩

theorem creatureValid_timerDec {c : Creature} (hc : CreatureValid c) (hpos : c.timer > 0) :
    CreatureValid ({ c with timer := c.timer - 1 } : Creature) := by
  unfold CreatureValid at hc ⊢
  rcases hc with ⟨h1, h2, hs, hr, ht⟩
  exact ⟨h1, h2, hs, hr, by simp; omega⟩

theorem owlTurnGo_spec (g : Game) :
    ∀ (turns : List Dir) (c : Creature), CreatureValid c →
      g.cellAt c.pos ≠ Cell.Wall → g.cellAt c.home ≠ Cell.Wall →
      (CreatureValid (g.owlTurnGo c turns).1 ∧
        (g.cellAt (g.owlTurnGo c turns).1.pos ≠ Cell.Wall ∧
         g.cellAt (g.owlTurnGo c turns).1.home ≠ Cell.Wall)) := by
  intro turns
  induction turns with
  | nil =>
      intro c hc hp hh
      simp only [Game.owlTurnGo]
      exact ⟨hc, hp, hh⟩
  | cons d ds ih =>
      intro c hc hp hh
      unfold Game.owlTurnGo
      by_cases hcs : g.canStepCreature c.pos d = true
      · simp only [ite_eq_left hcs]
        have hc' : CreatureValid ({ c with dir := d } : Creature) := creatureValid_withDir hc
        have hp' : g.cellAt ({ c with dir := d } : Creature).pos ≠ Cell.Wall := by simpa using hp
        have hh' : g.cellAt ({ c with dir := d } : Creature).home ≠ Cell.Wall := by simpa using hh
        exact stepCreature_valid_walk g ({ c with dir := d } : Creature) d hc' hp' hh'
      · simp only [ite_eq_right hcs]
        exact ih c hc hp hh

theorem stepCreature_fst_walk {g : Game} {c : Creature} {d : Dir}
    (hc : CreatureValid c) (hwp : g.cellAt c.pos ≠ Cell.Wall)
    (hwh : g.cellAt c.home ≠ Cell.Wall) :
    CreatureValid (g.stepCreature c d).1 ∧
      (g.cellAt (g.stepCreature c d).1.pos ≠ Cell.Wall ∧
       g.cellAt (g.stepCreature c d).1.home ≠ Cell.Wall) :=
  stepCreature_valid_walk g c d hc hwp hwh

theorem snakeStep_spec {g : Game} {c1 : Creature} (h : Inv g) (hw : WalkInv g)
    (hc1 : CreatureValid c1)
    (hwp : g.cellAt c1.pos ≠ Cell.Wall) (hwh : g.cellAt c1.home ≠ Cell.Wall) :
    Inv (g.snakeStep c1).2.2 ∧ WalkInv (g.snakeStep c1).2.2 ∧
      CreatureValid (g.snakeStep c1).1 ∧
      ((g.snakeStep c1).2.2.cellAt (g.snakeStep c1).1.pos ≠ Cell.Wall ∧
       (g.snakeStep c1).2.2.cellAt (g.snakeStep c1).1.home ≠ Cell.Wall) := by
  unfold Game.snakeStep
  try dsimp only
  by_cases hcs : g.canStepCreature c1.pos c1.dir = true
  · simp only [ite_eq_left hcs]
    have hs := stepCreature_valid_walk g c1 c1.dir hc1 hwp hwh
    exact ⟨h, hw, hs.1, hs.2⟩
  · simp only [ite_eq_right hcs]
    by_cases hrev : g.canStepCreature c1.pos c1.dir.opposite = true
    · simp only [ite_eq_left hrev]
      have hc2 : CreatureValid ({ c1 with dir := c1.dir.opposite } : Creature) :=
        creatureValid_withDir hc1
      have hp2 : g.cellAt ({ c1 with dir := c1.dir.opposite } : Creature).pos ≠ Cell.Wall := by
        simpa using hwp
      have hh2 : g.cellAt ({ c1 with dir := c1.dir.opposite } : Creature).home ≠ Cell.Wall := by
        simpa using hwh
      have hs := stepCreature_valid_walk g ({ c1 with dir := c1.dir.opposite } : Creature)
        c1.dir.opposite hc2 hp2 hh2
      exact ⟨h, hw, hs.1, hs.2⟩
    · simp only [ite_eq_right hrev]
      exact ⟨h, hw, hc1, hwp, hwh⟩

theorem moveSnake_spec {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) :
    Inv (g.moveSnake c).2.2 ∧ WalkInv (g.moveSnake c).2.2 ∧
      CreatureValid (g.moveSnake c).1 ∧
      ((g.moveSnake c).2.2.cellAt (g.moveSnake c).1.pos ≠ Cell.Wall ∧
       (g.moveSnake c).2.2.cellAt (g.moveSnake c).1.home ≠ Cell.Wall) := by
  have hcvalid : CreatureValid c := h.state.creaturesValid c hmem
  have hcw := hw.creaturesWalk c hmem
  unfold Game.moveSnake
  by_cases htimer : c.timer = 0
  · simp only [ite_eq_left htimer]
    have hc1 : CreatureValid ({ c with timer := 1 } : Creature) := creatureValid_timer1 hcvalid htimer
    have hp1 : g.cellAt ({ c with timer := 1 } : Creature).pos ≠ Cell.Wall := by simpa using hcw.1
    have hh1 : g.cellAt ({ c with timer := 1 } : Creature).home ≠ Cell.Wall := by simpa using hcw.2
    exact ⟨h, hw, hc1, hp1, hh1⟩
  · simp only [ite_eq_right htimer]
    have hc1 : CreatureValid ({ c with timer := 0 } : Creature) := creatureValid_timer0 hcvalid
    have hp1 : g.cellAt ({ c with timer := 0 } : Creature).pos ≠ Cell.Wall := by simpa using hcw.1
    have hh1 : g.cellAt ({ c with timer := 0 } : Creature).home ≠ Cell.Wall := by simpa using hcw.2
    have hs := snakeStep_spec h hw hc1 hp1 hh1
    simpa using hs

theorem squirrelStep_spec {g : Game} {c1 : Creature} (h : Inv g) (hw : WalkInv g)
    (hc1 : CreatureValid c1)
    (hwp : g.cellAt c1.pos ≠ Cell.Wall) (hwh : g.cellAt c1.home ≠ Cell.Wall) :
    Inv (g.squirrelStep c1).2.2 ∧ WalkInv (g.squirrelStep c1).2.2 ∧
      CreatureValid (g.squirrelStep c1).1 ∧
      ((g.squirrelStep c1).2.2.cellAt (g.squirrelStep c1).1.pos ≠ Cell.Wall ∧
       (g.squirrelStep c1).2.2.cellAt (g.squirrelStep c1).1.home ≠ Cell.Wall) := by
  unfold Game.squirrelStep
  try dsimp only
  generalize hdir : g.pickDirTowardCrumb c1.pos c1.dir = dir
  cases hstep : g.stepCreature c1 dir with
  | mk c2 moved =>
      have hspec := stepCreature_valid_walk g c1 dir hc1 hwp hwh
      simp only [hstep] at hspec
      by_cases hm : moved = true
      · simp only [ite_eq_left hm]
        try dsimp only
        by_cases hreloc : g.crumbRelocatable c1.pos c2.pos = true
        · simp only [ite_eq_left hreloc]
          try dsimp only
          have hcond := hreloc
          simp only [Game.crumbRelocatable, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true] at hcond
          rcases hcond with ⟨⟨hhereEq, hneMouse⟩, hprevEq⟩
          have hnePos : c2.pos ≠ c1.pos := by
            have hmt : (g.stepCreature c1 dir).2 = true := by
              rw [hstep]; exact hm
            have hne := stepCreature_moved_ne (g := g) (c := c1) (dir := dir) hmt
            simpa [hstep] using hne
          have hc2valid : CreatureValid c2 := hspec.1
          have hbHere : inBounds c2.pos := hc2valid.1
          have hbPrev : inBounds c1.pos := hc1.1
          have hswap := crumbSwap_preserves h hw hhereEq hprevEq hnePos hbHere hbPrev
          have hwHere' : ((g.setCell c2.pos .Empty).setCell c1.pos .Crumb).cellAt c2.pos ≠ Cell.Wall := by
            -- first update at here to Empty changes here cell; old walk at c2.pos may equal here cell
            have htmp := cellAt_setCell_not_wall (g := g) (p := c2.pos) (q := c2.pos)
              (c := .Empty) (by decide) hspec.2.1
            exact cellAt_setCell_not_wall (g := g.setCell c2.pos .Empty) (p := c1.pos)
              (q := c2.pos) (c := .Crumb) (by decide) htmp
          have hwHome' : ((g.setCell c2.pos .Empty).setCell c1.pos .Crumb).cellAt c2.home ≠ Cell.Wall := by
            have htmp := cellAt_setCell_not_wall (g := g) (p := c2.pos) (q := c2.home)
              (c := .Empty) (by decide) hspec.2.2
            exact cellAt_setCell_not_wall (g := g.setCell c2.pos .Empty) (p := c1.pos)
              (q := c2.home) (c := .Crumb) (by decide) htmp
          exact ⟨hswap.1, hswap.2, hc2valid, hwHere', hwHome'⟩
        · simp only [ite_eq_right hreloc]
          exact ⟨h, hw, hspec.1, hspec.2⟩
      · simp only [ite_eq_right hm]
        exact ⟨h, hw, hspec.1, hspec.2⟩

theorem moveSquirrel_spec {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) :
    Inv (g.moveSquirrel c).2.2 ∧ WalkInv (g.moveSquirrel c).2.2 ∧
      CreatureValid (g.moveSquirrel c).1 ∧
      ((g.moveSquirrel c).2.2.cellAt (g.moveSquirrel c).1.pos ≠ Cell.Wall ∧
       (g.moveSquirrel c).2.2.cellAt (g.moveSquirrel c).1.home ≠ Cell.Wall) := by
  have hcvalid : CreatureValid c := h.state.creaturesValid c hmem
  have hcw := hw.creaturesWalk c hmem
  unfold Game.moveSquirrel
  by_cases htimer : c.timer = 0
  · simp only [ite_eq_left htimer]
    have hc1 : CreatureValid ({ c with timer := 1 } : Creature) := creatureValid_timer1 hcvalid htimer
    have hp1 : g.cellAt ({ c with timer := 1 } : Creature).pos ≠ Cell.Wall := by simpa using hcw.1
    have hh1 : g.cellAt ({ c with timer := 1 } : Creature).home ≠ Cell.Wall := by simpa using hcw.2
    exact ⟨h, hw, hc1, hp1, hh1⟩
  · simp only [ite_eq_right htimer]
    have hc1 : CreatureValid ({ c with timer := 0 } : Creature) := creatureValid_timer0 hcvalid
    have hp1 : g.cellAt ({ c with timer := 0 } : Creature).pos ≠ Cell.Wall := by simpa using hcw.1
    have hh1 : g.cellAt ({ c with timer := 0 } : Creature).home ≠ Cell.Wall := by simpa using hcw.2
    have hr := squirrelStep_spec h hw hc1 hp1 hh1
    simpa using hr

theorem owlStep_spec {g : Game} {c1 : Creature} (h : Inv g) (hw : WalkInv g)
    (hc1 : CreatureValid c1)
    (hwp : g.cellAt c1.pos ≠ Cell.Wall) (hwh : g.cellAt c1.home ≠ Cell.Wall) :
    Inv (g.owlStep c1).2.2 ∧ WalkInv (g.owlStep c1).2.2 ∧
      CreatureValid (g.owlStep c1).1 ∧
      ((g.owlStep c1).2.2.cellAt (g.owlStep c1).1.pos ≠ Cell.Wall ∧
       (g.owlStep c1).2.2.cellAt (g.owlStep c1).1.home ≠ Cell.Wall) := by
  unfold Game.owlStep
  try dsimp only
  by_cases hcs : g.canStepCreature c1.pos c1.dir = true
  · simp only [ite_eq_left hcs]
    have hs := stepCreature_valid_walk g c1 c1.dir hc1 hwp hwh
    exact ⟨h, hw, hs.1, hs.2⟩
  · simp only [ite_eq_right hcs]
    have ht := owlTurnGo_spec g [turnLeft c1.dir, turnRight c1.dir, c1.dir.opposite]
      c1 hc1 hwp hwh
    exact ⟨h, hw, ht.1, ht.2⟩

theorem moveOwl_spec {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) :
    Inv (g.moveOwl c).2.2 ∧ WalkInv (g.moveOwl c).2.2 ∧
      CreatureValid (g.moveOwl c).1 ∧
      ((g.moveOwl c).2.2.cellAt (g.moveOwl c).1.pos ≠ Cell.Wall ∧
       (g.moveOwl c).2.2.cellAt (g.moveOwl c).1.home ≠ Cell.Wall) := by
  have hcvalid : CreatureValid c := h.state.creaturesValid c hmem
  have hcw := hw.creaturesWalk c hmem
  unfold Game.moveOwl
  by_cases htimer : c.timer = 0
  · simp only [ite_eq_left htimer]
    have hc1 : CreatureValid ({ c with timer := 1 } : Creature) := creatureValid_timer1 hcvalid htimer
    have hp1 : g.cellAt ({ c with timer := 1 } : Creature).pos ≠ Cell.Wall := by simpa using hcw.1
    have hh1 : g.cellAt ({ c with timer := 1 } : Creature).home ≠ Cell.Wall := by simpa using hcw.2
    exact ⟨h, hw, hc1, hp1, hh1⟩
  · simp only [ite_eq_right htimer]
    have hc1 : CreatureValid ({ c with timer := 0 } : Creature) := creatureValid_timer0 hcvalid
    have hp1 : g.cellAt ({ c with timer := 0 } : Creature).pos ≠ Cell.Wall := by simpa using hcw.1
    have hh1 : g.cellAt ({ c with timer := 0 } : Creature).home ≠ Cell.Wall := by simpa using hcw.2
    have hr := owlStep_spec h hw hc1 hp1 hh1
    simpa using hr

theorem hawkSwoopAux_spec (g : Game) :
    ∀ (n : Nat) (c : Creature) (dir : Dir) (moved : Bool),
      CreatureValid c → g.cellAt c.pos ≠ Cell.Wall → g.cellAt c.home ≠ Cell.Wall →
      (CreatureValid (g.hawkSwoopAux n c dir moved).1 ∧
        (g.cellAt (g.hawkSwoopAux n c dir moved).1.pos ≠ Cell.Wall ∧
         g.cellAt (g.hawkSwoopAux n c dir moved).1.home ≠ Cell.Wall)) := by
  intro n
  induction n with
  | zero =>
      intro c dir moved hc hp hh
      simp only [Game.hawkSwoopAux]
      exact ⟨hc, hp, hh⟩
  | succ n ih =>
      intro c dir moved hc hp hh
      unfold Game.hawkSwoopAux
      by_cases hpos : c.pos = g.mouse
      · simp only [ite_eq_left hpos]
        exact ⟨hc, hp, hh⟩
      · simp only [ite_eq_right hpos]
        cases hpdir : Game.posInDir c.pos dir with
        | none =>
            simp only [hpdir]
            exact ⟨hc, hp, hh⟩
        | some next =>
            simp only [hpdir]
            by_cases hcan : (!g.canWalk next) = true
            · simp only [ite_eq_left hcan]
              exact ⟨hc, hp, hh⟩
            · simp only [ite_eq_right hcan]
              have hct : g.canWalk next = true := by
                cases hhcan : g.canWalk next <;> simp_all
              have hb : inBounds next := Game.canWalk_inBounds hct
              have hnw : g.cellAt next ≠ Cell.Wall := Game.canWalk_not_wall hct
              have hc1 : CreatureValid ({ c with pos := next, dir := dir } : Creature) := by
                unfold CreatureValid at hc ⊢
                rcases hc with ⟨h1, h2, hs, hr, ht⟩
                exact ⟨hb, h2, hs, hr, ht⟩
              have hp1 : g.cellAt ({ c with pos := next, dir := dir } : Creature).pos ≠ Cell.Wall := by
                simpa using hnw
              have hh1 : g.cellAt ({ c with pos := next, dir := dir } : Creature).home ≠ Cell.Wall := by
                simpa using hh
              by_cases hit : ({ c with pos := next, dir := dir } : Creature).pos = g.mouse
              · simp only [ite_eq_left hit]
                exact ⟨hc1, hp1, hh1⟩
              · simp only [ite_eq_right hit]
                exact ih ({ c with pos := next, dir := dir } : Creature) dir true hc1 hp1 hh1

theorem hawkPatrol_spec {g : Game} {c1 : Creature} (h : Inv g) (hw : WalkInv g)
    (hc1 : CreatureValid c1)
    (hwp : g.cellAt c1.pos ≠ Cell.Wall) (hwh : g.cellAt c1.home ≠ Cell.Wall) :
    Inv (g.hawkPatrol c1).2.2 ∧ WalkInv (g.hawkPatrol c1).2.2 ∧
      CreatureValid (g.hawkPatrol c1).1 ∧
      ((g.hawkPatrol c1).2.2.cellAt (g.hawkPatrol c1).1.pos ≠ Cell.Wall ∧
       (g.hawkPatrol c1).2.2.cellAt (g.hawkPatrol c1).1.home ≠ Cell.Wall) := by
  unfold Game.hawkPatrol
  try dsimp only
  by_cases hcs : g.canStepCreature c1.pos c1.dir = true
  · simp only [ite_eq_left hcs]
    have hs := stepCreature_valid_walk g c1 c1.dir hc1 hwp hwh
    exact ⟨h, hw, hs.1, hs.2⟩
  · simp only [ite_eq_right hcs]
    by_cases hrev : g.canStepCreature c1.pos c1.dir.opposite = true
    · simp only [ite_eq_left hrev]
      have hc2 : CreatureValid ({ c1 with dir := c1.dir.opposite } : Creature) :=
        creatureValid_withDir hc1
      have hp2 : g.cellAt ({ c1 with dir := c1.dir.opposite } : Creature).pos ≠ Cell.Wall := by
        simpa using hwp
      have hh2 : g.cellAt ({ c1 with dir := c1.dir.opposite } : Creature).home ≠ Cell.Wall := by
        simpa using hwh
      have hs := stepCreature_valid_walk g ({ c1 with dir := c1.dir.opposite } : Creature)
        c1.dir.opposite hc2 hp2 hh2
      exact ⟨h, hw, hs.1, hs.2⟩
    · simp only [ite_eq_right hrev]
      have hs := stepCreature_valid_walk g c1 (g.pickDirPatrol c1.pos c1.dir) hc1 hwp hwh
      exact ⟨h, hw, hs.1, hs.2⟩

theorem moveHawk_spec {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) :
    Inv (g.moveHawk c).2.2 ∧ WalkInv (g.moveHawk c).2.2 ∧
      CreatureValid (g.moveHawk c).1 ∧
      ((g.moveHawk c).2.2.cellAt (g.moveHawk c).1.pos ≠ Cell.Wall ∧
       (g.moveHawk c).2.2.cellAt (g.moveHawk c).1.home ≠ Cell.Wall) := by
  have hcvalid : CreatureValid c := h.state.creaturesValid c hmem
  have hcw := hw.creaturesWalk c hmem
  unfold Game.moveHawk
  cases hdir : g.alignedDir c.pos g.mouse with
  | some swoopDir =>
      simp only [hdir]
      have hs := hawkSwoopAux_spec g 2 c swoopDir false hcvalid hcw.1 hcw.2
      exact ⟨h, hw, hs.1, hs.2⟩
  | none =>
      simp only [hdir]
      by_cases ht : c.timer > 0
      · simp only [ite_eq_left ht]
        have hc1 : CreatureValid ({ c with timer := c.timer - 1 } : Creature) :=
          creatureValid_timerDec hcvalid ht
        have hp1 : g.cellAt ({ c with timer := c.timer - 1 } : Creature).pos ≠ Cell.Wall := by
          simpa using hcw.1
        have hh1 : g.cellAt ({ c with timer := c.timer - 1 } : Creature).home ≠ Cell.Wall := by
          simpa using hcw.2
        exact hawkPatrol_spec h hw hc1 hp1 hh1
      · simp only [ite_eq_right ht]
        exact hawkPatrol_spec h hw hcvalid hcw.1 hcw.2

theorem moveCreatureByKind_spec {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) :
    Inv (g.moveCreatureByKind c).2.2 ∧ WalkInv (g.moveCreatureByKind c).2.2 ∧
      CreatureValid (g.moveCreatureByKind c).1 ∧
      ((g.moveCreatureByKind c).2.2.cellAt (g.moveCreatureByKind c).1.pos ≠ Cell.Wall ∧
       (g.moveCreatureByKind c).2.2.cellAt (g.moveCreatureByKind c).1.home ≠ Cell.Wall) := by
  unfold Game.moveCreatureByKind
  split
  · exact moveCat_spec h hw hmem
  · exact moveDog_spec h hw hmem
  · exact moveSquirrel_spec h hw hmem
  · exact moveSnake_spec h hw hmem
  · exact moveHawk_spec h hw hmem
  · exact moveOwl_spec h hw hmem

theorem Inv.modifyCreatureAt {g : Game} (h : Inv g) (hw : WalkInv g) (i : Nat)
    (f : Creature → Creature)
    (hvalid : ∀ c, CreatureValid c → CreatureValid (f c))
    (hwalk : ∀ c, g.cellAt c.pos ≠ Cell.Wall → g.cellAt c.home ≠ Cell.Wall →
      g.cellAt (f c).pos ≠ Cell.Wall ∧ g.cellAt (f c).home ≠ Cell.Wall) :
    Inv (g.modifyCreatureAt i f) ∧ WalkInv (g.modifyCreatureAt i f) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h.state.modifyCreatureAt i f hvalid
    · apply h.timers.congr <;> simp
    · apply h.status.congr <;> simp
    · apply h.events.congr; simp
    · simpa using h.tickLe
  · exact hw.modifyCreatureAt i f hwalk

theorem respawnTick_valid {c : Creature} (hc : CreatureValid c) (hpos : c.respawn > 0) :
    CreatureValid (Game.respawnTick c) := by
  unfold Game.respawnTick
  try dsimp only
  by_cases hz : c.respawn - 1 = 0
  · simp only [ite_eq_left hz]
    unfold CreatureValid at hc ⊢
    rcases hc with ⟨h1, h2, hs, hr, ht⟩
    refine ⟨?_, h2, ?_, ?_, ht⟩
    · simpa using h2
    · simp [CAT_SCARED_TICKS]
    · show c.respawn - 1 ≤ CAT_RESPAWN_TICKS; omega
  · simp only [ite_eq_right hz]
    unfold CreatureValid at hc ⊢
    rcases hc with ⟨h1, h2, hs, hr, ht⟩
    refine ⟨h1, h2, hs, ?_, ht⟩
    show c.respawn - 1 ≤ CAT_RESPAWN_TICKS; omega

theorem respawnTick_walk {g : Game} {c : Creature} (hwp : g.cellAt c.pos ≠ Cell.Wall)
    (hwh : g.cellAt c.home ≠ Cell.Wall) (_hpos : c.respawn > 0) :
    (g.cellAt (Game.respawnTick c).pos ≠ Cell.Wall ∧
     g.cellAt (Game.respawnTick c).home ≠ Cell.Wall) := by
  unfold Game.respawnTick
  try dsimp only
  by_cases hz : c.respawn - 1 = 0
  · simp only [ite_eq_left hz]
    exact ⟨by simpa using hwh, hwh⟩
  · simp only [ite_eq_right hz]
    exact ⟨hwp, hwh⟩

theorem contactAfterMove_preserves {g : Game} (h : Inv g) (hw : WalkInv g)
    (i : Nat) (moved : Bool) :
    Inv (g.contactAfterMove i moved) ∧ WalkInv (g.contactAfterMove i moved) := by
  unfold Game.contactAfterMove
  by_cases hm : moved = true
  · simp only [ite_eq_left hm]
    cases hget : g.creatures[i]? with
    | none => simp only [hget]; exact ⟨h, hw⟩
    | some cc =>
        simp only [hget]
        split
        · exact applyContact_preserves h hw i cc.kind cc.pos cc.scared
        · exact ⟨h, hw⟩
  · simp only [ite_eq_right hm]
    exact ⟨h, hw⟩

theorem afterCreatureMove_preserves {g : Game} (h : Inv g) (hw : WalkInv g)
    (i : Nat) (c1 : Creature) (moved : Bool) (hc1 : CreatureValid c1)
    (hw1p : g.cellAt c1.pos ≠ Cell.Wall) (hw1h : g.cellAt c1.home ≠ Cell.Wall) :
    Inv (g.afterCreatureMove i c1 moved) ∧ WalkInv (g.afterCreatureMove i c1 moved) := by
  unfold Game.afterCreatureMove
  have hg2 : Inv (g.modifyCreatureAt i (fun _ => c1)) ∧
      WalkInv (g.modifyCreatureAt i (fun _ => c1)) :=
    h.modifyCreatureAt hw i (fun _ => c1) (fun _ _ => hc1)
      (fun _ _ _ => ⟨hw1p, hw1h⟩)
  exact contactAfterMove_preserves hg2.1 hg2.2 i moved

theorem processCreatureMoved_preserves {g : Game} {c : Creature} (h : Inv g) (hw : WalkInv g)
    (hmem : c ∈ g.creatures) (i : Nat) :
    Inv (g.processCreatureMoved i c) ∧ WalkInv (g.processCreatureMoved i c) := by
  unfold Game.processCreatureMoved
  try dsimp only
  generalize hstep : g.moveCreatureByKind c = res
  have hm0 := moveCreatureByKind_spec h hw hmem
  rw [hstep] at hm0
  exact afterCreatureMove_preserves hm0.1 hm0.2.1 i res.1 res.2.1
    hm0.2.2.1 hm0.2.2.2.1 hm0.2.2.2.2

theorem processCreature_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (i : Nat) :
    Inv (g.processCreature i) ∧ WalkInv (g.processCreature i) := by
  unfold Game.processCreature
  cases hget : g.creatures[i]? with
  | none => simp only [hget]; exact ⟨h, hw⟩
  | some c =>
      simp only [hget]
      by_cases halive : (!c.alive) = true
      · simp only [ite_eq_left halive]
        exact ⟨h, hw⟩
      · simp only [ite_eq_right halive]
        by_cases hresp : c.respawn > 0
        · simp only [ite_eq_left hresp]
          have hmem : c ∈ g.creatures := list_get?_mem hget
          have hcv := h.state.creaturesValid c hmem
          have hcw := hw.creaturesWalk c hmem
          have hv := respawnTick_valid hcv hresp
          have hwv := respawnTick_walk hcw.1 hcw.2 hresp
          exact h.modifyCreatureAt hw i (fun _ => Game.respawnTick c)
            (fun _ _ => hv) (fun _ _ _ => hwv)
        · simp only [ite_eq_right hresp]
          exact processCreatureMoved_preserves h hw (list_get?_mem hget) i

theorem moveCreaturesAux_preserves (indices : List Nat) :
    ∀ (g : Game), Inv g → WalkInv g →
      Inv (Game.moveCreaturesAux g indices) ∧
        WalkInv (Game.moveCreaturesAux g indices) := by
  induction indices with
  | nil =>
      intro g h hw
      simp only [Game.moveCreaturesAux]
      exact ⟨h, hw⟩
  | cons i rest ih =>
      intro g h hw
      simp only [Game.moveCreaturesAux]
      by_cases hs : g.status ≠ Status.Playing
      · simp only [ite_eq_left hs]
        exact ⟨h, hw⟩
      · simp only [ite_eq_right hs]
        have hp := processCreature_preserves h hw i
        exact ih (g.processCreature i) hp.1 hp.2

theorem moveCreatures_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.moveCreatures ∧ WalkInv g.moveCreatures := by
  unfold Game.moveCreatures
  exact moveCreaturesAux_preserves (List.range g.creatureCount) g h hw

theorem Inv.mapCreatures {g : Game} (h : Inv g) (hw : WalkInv g) (f : Creature → Creature)
    (hvalid : ∀ c ∈ g.creatures, CreatureValid (f c))
    (hwalk : ∀ c, g.cellAt c.pos ≠ Cell.Wall → g.cellAt c.home ≠ Cell.Wall →
      g.cellAt (f c).pos ≠ Cell.Wall ∧ g.cellAt (f c).home ≠ Cell.Wall) :
    Inv (g.mapCreatures f) ∧ WalkInv (g.mapCreatures f) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h.state.mapCreatures f hvalid
    · apply h.timers.congr <;> simp [Game.mapCreatures]
    · apply h.status.congr <;> simp [Game.mapCreatures]
    · apply h.events.congr; simp [Game.mapCreatures]
    · simpa [Game.mapCreatures] using h.tickLe
  · exact hw.mapCreatures f hwalk

theorem clearScaredCats_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv (g.clearScaredCats) ∧ WalkInv (g.clearScaredCats) := by
  unfold Game.clearScaredCats
  apply h.mapCreatures hw (fun c => if c.kind = .Cat then { c with scared := 0 } else c)
  · intro c hc
    have hcv := h.state.creaturesValid c hc
    unfold CreatureValid at hcv ⊢
    by_cases hcat : c.kind = .Cat
    · simp only [ite_eq_left hcat]
      rcases hcv with ⟨h1, h2, hs, hr, ht⟩
      refine ⟨h1, h2, ?_, hr, ht⟩
      simp [CAT_SCARED_TICKS]
    · simp only [ite_eq_right hcat]
      exact hcv
  · intro c hp hh
    by_cases hcat : c.kind = .Cat
    · simp only [ite_eq_left hcat]
      constructor
      · simpa [Game.cellAt] using hp
      · simpa [Game.cellAt] using hh
    · simp only [ite_eq_right hcat]
      exact ⟨hp, hh⟩

theorem Inv.biteBackUpdate {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv ({ g with biteBackTicks := g.biteBackTicks - 1 } : Game) ∧
      WalkInv ({ g with biteBackTicks := g.biteBackTicks - 1 } : Game) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply h.state.congr <;> simp
    · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show g.biteBackTicks - 1 ≤ BITE_BACK_TICKS; omega
      · show g.shieldTicks ≤ SHIELD_TICKS; exact hsh
      · show g.speedTicks ≤ SPEED_TICKS; exact hsp
      · show g.bootsCharges ≤ U8_MAX; exact hbc
      · show g.bootsCooldown ≤ BOOTS_COOLDOWN; exact hbcd
    · apply h.status.congr <;> simp
    · apply h.events.congr; simp
    · simpa using h.tickLe
  · rcases hw with ⟨hm, hhm, hcw⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Game.cellAt] using hm
    · simpa [Game.cellAt] using hhm
    · intro c hc
      have hc' : c ∈ g.creatures := by simpa using hc
      have hw' := hcw c hc'
      constructor
      · simpa [Game.cellAt] using hw'.1
      · simpa [Game.cellAt] using hw'.2

theorem biteBackTick_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.biteBackTick ∧ WalkInv g.biteBackTick := by
  unfold Game.biteBackTick
  by_cases hpos : g.biteBackTicks > 0
  · simp only [ite_eq_left hpos]
    try dsimp only
    by_cases hz : g.biteBackTicks - 1 = 0
    · simp only [ite_eq_left hz]
      have hA := h.biteBackUpdate hw
      exact clearScaredCats_preserves hA.1 hA.2
    · simp only [ite_eq_right hz]
      exact h.biteBackUpdate hw
  · simp only [ite_eq_right hpos]
    exact ⟨h, hw⟩

theorem shieldTick_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.shieldTick ∧ WalkInv g.shieldTick := by
  unfold Game.shieldTick
  by_cases hpos : g.shieldTicks > 0
  · simp only [ite_eq_left hpos]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply h.state.congr <;> simp
      · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa using hbb
        · show g.shieldTicks - 1 ≤ SHIELD_TICKS; omega
        · simpa using hsp
        · simpa using hbc
        · simpa using hbcd
      · apply h.status.congr <;> simp
      · apply h.events.congr; simp
      · simpa using h.tickLe
    · rcases hw with ⟨hm, hhm, hcw⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [Game.cellAt] using hm
      · simpa [Game.cellAt] using hhm
      · intro c hc
        have hc' : c ∈ g.creatures := by simpa using hc
        have hw' := hcw c hc'
        constructor
        · simpa [Game.cellAt] using hw'.1
        · simpa [Game.cellAt] using hw'.2
  · simp only [ite_eq_right hpos]
    exact ⟨h, hw⟩

theorem speedTick_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.speedTick ∧ WalkInv g.speedTick := by
  unfold Game.speedTick
  by_cases hpos : g.speedTicks > 0
  · simp only [ite_eq_left hpos]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply h.state.congr <;> simp
      · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa using hbb
        · simpa using hsh
        · show g.speedTicks - 1 ≤ SPEED_TICKS; omega
        · simpa using hbc
        · simpa using hbcd
      · apply h.status.congr <;> simp
      · apply h.events.congr; simp
      · simpa using h.tickLe
    · rcases hw with ⟨hm, hhm, hcw⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [Game.cellAt] using hm
      · simpa [Game.cellAt] using hhm
      · intro c hc
        have hc' : c ∈ g.creatures := by simpa using hc
        have hw' := hcw c hc'
        constructor
        · simpa [Game.cellAt] using hw'.1
        · simpa [Game.cellAt] using hw'.2
  · simp only [ite_eq_right hpos]
    exact ⟨h, hw⟩

theorem cooldownTick_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.cooldownTick ∧ WalkInv g.cooldownTick := by
  unfold Game.cooldownTick
  by_cases hpos : g.bootsCooldown > 0
  · simp only [ite_eq_left hpos]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply h.state.congr <;> simp
      · rcases h.timers with ⟨hbb, hsh, hsp, hbc, hbcd⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa using hbb
        · simpa using hsh
        · simpa using hsp
        · simpa using hbc
        · show g.bootsCooldown - 1 ≤ BOOTS_COOLDOWN; omega
      · apply h.status.congr <;> simp
      · apply h.events.congr; simp
      · simpa using h.tickLe
    · rcases hw with ⟨hm, hhm, hcw⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [Game.cellAt] using hm
      · simpa [Game.cellAt] using hhm
      · intro c hc
        have hc' : c ∈ g.creatures := by simpa using hc
        have hw' := hcw c hc'
        constructor
        · simpa [Game.cellAt] using hw'.1
        · simpa [Game.cellAt] using hw'.2
  · simp only [ite_eq_right hpos]
    exact ⟨h, hw⟩

theorem tickEffects_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.tickEffects ∧ WalkInv g.tickEffects := by
  unfold Game.tickEffects
  have h1 := biteBackTick_preserves h hw
  have h2 := shieldTick_preserves h1.1 h1.2
  have h3 := speedTick_preserves h2.1 h2.2
  have h4 := cooldownTick_preserves h3.1 h3.2
  exact h4

theorem Game.nextTick_lt {t : Nat} (h : t < U32_BOUND) : Game.nextTick t < U32_BOUND := by
  unfold Game.nextTick
  by_cases ht : t + 1 < U32_BOUND
  · simp only [ite_eq_left ht]; omega
  · simp only [ite_eq_right ht]; omega

theorem clearEvents_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.clearEvents ∧ WalkInv g.clearEvents := by
  unfold Game.clearEvents
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply h.state.congr <;> simp
    · apply h.timers.congr <;> simp
    · apply h.status.congr <;> simp
    · refine ⟨?_⟩
      simp [MAX_EVENTS]
    · simpa using h.tickLe
  · apply hw.congr <;> simp [Game.cellAt]

theorem startStep_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    Inv (Game.startStep g action) ∧ WalkInv (Game.startStep g action) := by
  unfold Game.startStep
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply h.state.congr <;> simp
    · apply h.timers.congr <;> simp
    · apply h.status.congr <;> simp
    · refine ⟨?_⟩
      simp [MAX_EVENTS]
    · show Game.nextTick g.tick < U32_BOUND
      exact Game.nextTick_lt h.tickLe
  · apply hw.congr <;> simp [Game.cellAt]

theorem applyAction_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    Inv (Game.applyAction g action) ∧ WalkInv (Game.applyAction g action) := by
  cases action with
  | Move d =>
      unfold Game.applyAction
      exact doMove_preserves h hw d
  | Jump d =>
      unfold Game.applyAction
      exact doJump_preserves h hw d
  | Wait =>
      unfold Game.applyAction
      exact ⟨h, hw⟩

theorem winCheck_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.winCheck ∧ WalkInv g.winCheck := by
  unfold Game.winCheck
  by_cases hz : g.crumbsRemaining = 0
  · simp only [ite_eq_left hz]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply h.state.congr <;> simp [Game.emit]
      · apply h.timers.congr <;> simp [Game.emit]
      · rcases h.status with ⟨hsc, hl, hpl, hwc⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · show g.score ≤ U16_MAX
          simpa [Game.emit] using hsc
        · show g.lives ≤ START_LIVES
          simpa [Game.emit] using hl
        · intro hs
          have hw : ({ g.emit .LevelCleared with status := .Won } : Game).status = .Won := rfl
          rw [hw] at hs
          cases hs
        · intro _hs
          show g.crumbsRemaining = 0
          exact hz
      · refine ⟨?_⟩
        show (g.emit .LevelCleared).events.length ≤ MAX_EVENTS
        exact length_pushEvent_le h.events.eventsLen .LevelCleared
      · simpa [Game.emit] using h.tickLe
    · apply hw.congr <;> simp [Game.emit, Game.cellAt]
  · simp only [ite_eq_right hz]
    exact ⟨h, hw⟩

theorem liveFinish_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.liveFinish ∧ WalkInv g.liveFinish := by
  unfold Game.liveFinish
  have ht := tickEffects_preserves h hw
  exact winCheck_preserves ht.1 ht.2

theorem finishAfterCreatures_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.finishAfterCreatures ∧ WalkInv g.finishAfterCreatures := by
  unfold Game.finishAfterCreatures
  by_cases hs : g.status ≠ Status.Playing
  · simp only [ite_eq_left hs]
    exact ⟨h, hw⟩
  · simp only [ite_eq_right hs]
    exact liveFinish_preserves h hw

theorem finishStep_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.finishStep ∧ WalkInv g.finishStep := by
  unfold Game.finishStep
  have hm := moveCreatures_preserves h hw
  exact finishAfterCreatures_preserves hm.1 hm.2

theorem branchAfterAction_preserves {g : Game} (h : Inv g) (hw : WalkInv g) :
    Inv g.branchAfterAction ∧ WalkInv g.branchAfterAction := by
  unfold Game.branchAfterAction
  by_cases hs : g.status ≠ Status.Playing
  · simp only [ite_eq_left hs]
    exact ⟨h, hw⟩
  · simp only [ite_eq_right hs]
    exact finishStep_preserves h hw

theorem stepAfterAction_preserves {g : Game} (h : Inv g) (hw : WalkInv g)
    (action : Action) :
    Inv (g.stepAfterAction action) ∧ WalkInv (g.stepAfterAction action) := by
  unfold Game.stepAfterAction
  have hs := startStep_preserves h hw action
  have ha := applyAction_preserves hs.1 hs.2 action
  exact branchAfterAction_preserves ha.1 ha.2

theorem step_preserves {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    Inv (g.step action) ∧ WalkInv (g.step action) := by
  unfold Game.step
  by_cases hs : g.status ≠ Status.Playing
  · simp only [ite_eq_left hs]
    exact clearEvents_preserves h hw
  · simp only [ite_eq_right hs]
    exact stepAfterAction_preserves h hw action

theorem loseLife_eq_gameover {g : Game}
    (hz : (if g.lives > 0 then g.lives - 1 else g.lives) = 0) :
    g.loseLife =
      ({ (({ g with lives := (if g.lives > 0 then g.lives - 1 else g.lives) }).emit
          (.LifeLost (if g.lives > 0 then g.lives - 1 else g.lives))) with status := .GameOver } : Game).emit .GameOver := by
  unfold Game.loseLife
  dsimp only
  rw [ite_eq_left hz]

theorem loseLife_eq_reset {g : Game}
    (hz : (if g.lives > 0 then g.lives - 1 else g.lives) ≠ 0) :
    g.loseLife =
      (({ g with lives := (if g.lives > 0 then g.lives - 1 else g.lives) }).emit
        (.LifeLost (if g.lives > 0 then g.lives - 1 else g.lives))).resetPositions := by
  unfold Game.loseLife
  dsimp only
  rw [ite_eq_right hz]

theorem doMove_none (g : Game) : g.doMove .None = g := by
  unfold Game.doMove
  simp [Dir.isSome]

theorem doJump_none (g : Game) : g.doJump .None = g.emit .Blocked := by
  unfold Game.doJump
  simp [Dir.isSome]

theorem doJump_no_boots {g : Game} {dir : Dir} (hd : dir.isSome = true)
    (hno : g.bootsCharges = 0 ∨ g.bootsCooldown > 0) :
    g.doJump dir = ({ g with mouseDir := dir }).emit .Blocked := by
  unfold Game.doJump
  have hnot : (!dir.isSome) = false := by simp [hd]
  simp only [hnot, Bool.false_eq_true, ite_false]
  unfold Game.jumpDir
  have hcond : (decide (g.bootsCharges = 0) || decide (g.bootsCooldown > 0)) = true := by
    rcases hno with h0 | hcd
    · simp [h0]
    · simp [decide_eq_true hcd]
  simp only [ite_eq_left hcond]

theorem tryStepMouse_blocked_wall {g : Game} {dir : Dir} {next : Pos}
    (hs : g.status = Status.Playing) (hpos : Game.posInDir g.mouse dir = some next)
    (hwall : g.canWalk next = false) :
    (g.tryStepMouse dir).1 = g.emit .Blocked ∧ (g.tryStepMouse dir).2 = false := by
  unfold Game.tryStepMouse
  have hnot : ¬ g.status ≠ Status.Playing := by intro h; exact h hs
  simp [hnot, hpos, hwall]

theorem tryStepMouse_blocked_outOfBounds {g : Game} {dir : Dir}
    (hs : g.status = Status.Playing) (hpos : Game.posInDir g.mouse dir = none) :
    (g.tryStepMouse dir).1 = g.emit .Blocked ∧ (g.tryStepMouse dir).2 = false := by
  unfold Game.tryStepMouse
  have hnot : ¬ g.status ≠ Status.Playing := by intro h; exact h hs
  simp [hnot, hpos]

@[simp] theorem clearScaredCats_biteBack (g : Game) :
    g.clearScaredCats.biteBackTicks = g.biteBackTicks := by
  unfold Game.clearScaredCats; simp [Game.mapCreatures]
@[simp] theorem clearScaredCats_shield (g : Game) :
    g.clearScaredCats.shieldTicks = g.shieldTicks := by
  unfold Game.clearScaredCats; simp [Game.mapCreatures]
@[simp] theorem clearScaredCats_speed (g : Game) :
    g.clearScaredCats.speedTicks = g.speedTicks := by
  unfold Game.clearScaredCats; simp [Game.mapCreatures]
@[simp] theorem clearScaredCats_bootsCharges (g : Game) :
    g.clearScaredCats.bootsCharges = g.bootsCharges := by
  unfold Game.clearScaredCats; simp [Game.mapCreatures]
@[simp] theorem clearScaredCats_cooldown (g : Game) :
    g.clearScaredCats.bootsCooldown = g.bootsCooldown := by
  unfold Game.clearScaredCats; simp [Game.mapCreatures]

@[simp] theorem shieldTick_biteBack (g : Game) : g.shieldTick.biteBackTicks = g.biteBackTicks := by
  unfold Game.shieldTick; split <;> rfl
@[simp] theorem shieldTick_speed (g : Game) : g.shieldTick.speedTicks = g.speedTicks := by
  unfold Game.shieldTick; split <;> rfl
@[simp] theorem shieldTick_bootsCharges (g : Game) : g.shieldTick.bootsCharges = g.bootsCharges := by
  unfold Game.shieldTick; split <;> rfl
@[simp] theorem shieldTick_cooldown (g : Game) : g.shieldTick.bootsCooldown = g.bootsCooldown := by
  unfold Game.shieldTick; split <;> rfl
@[simp] theorem shieldTick_shield (g : Game) :
    g.shieldTick.shieldTicks = if g.shieldTicks > 0 then g.shieldTicks - 1 else g.shieldTicks := by
  unfold Game.shieldTick; by_cases h : g.shieldTicks > 0 <;> simp [h]

@[simp] theorem speedTick_biteBack (g : Game) : g.speedTick.biteBackTicks = g.biteBackTicks := by
  unfold Game.speedTick; split <;> rfl
@[simp] theorem speedTick_shield (g : Game) : g.speedTick.shieldTicks = g.shieldTicks := by
  unfold Game.speedTick; split <;> rfl
@[simp] theorem speedTick_bootsCharges (g : Game) : g.speedTick.bootsCharges = g.bootsCharges := by
  unfold Game.speedTick; split <;> rfl
@[simp] theorem speedTick_cooldown (g : Game) : g.speedTick.bootsCooldown = g.bootsCooldown := by
  unfold Game.speedTick; split <;> rfl
@[simp] theorem speedTick_speed (g : Game) :
    g.speedTick.speedTicks = if g.speedTicks > 0 then g.speedTicks - 1 else g.speedTicks := by
  unfold Game.speedTick; by_cases h : g.speedTicks > 0 <;> simp [h]

@[simp] theorem cooldownTick_biteBack (g : Game) : g.cooldownTick.biteBackTicks = g.biteBackTicks := by
  unfold Game.cooldownTick; split <;> rfl
@[simp] theorem cooldownTick_shield (g : Game) : g.cooldownTick.shieldTicks = g.shieldTicks := by
  unfold Game.cooldownTick; split <;> rfl
@[simp] theorem cooldownTick_speed (g : Game) : g.cooldownTick.speedTicks = g.speedTicks := by
  unfold Game.cooldownTick; split <;> rfl
@[simp] theorem cooldownTick_bootsCharges (g : Game) : g.cooldownTick.bootsCharges = g.bootsCharges := by
  unfold Game.cooldownTick; split <;> rfl
@[simp] theorem cooldownTick_cooldown (g : Game) :
    g.cooldownTick.bootsCooldown =
      if g.bootsCooldown > 0 then g.bootsCooldown - 1 else g.bootsCooldown := by
  unfold Game.cooldownTick; by_cases h : g.bootsCooldown > 0 <;> simp [h]

@[simp] theorem biteBackTick_biteBack (g : Game) :
    g.biteBackTick.biteBackTicks =
      if g.biteBackTicks > 0 then g.biteBackTicks - 1 else g.biteBackTicks := by
  unfold Game.biteBackTick
  by_cases hpos : g.biteBackTicks > 0
  · simp only [ite_eq_left hpos]
    try dsimp only
    by_cases hz : g.biteBackTicks - 1 = 0
    · simp only [ite_eq_left hz]
      simp [clearScaredCats_biteBack]
    · simp only [ite_eq_right hz]
  · simp only [ite_eq_right hpos]

@[simp] theorem biteBackTick_shield (g : Game) : g.biteBackTick.shieldTicks = g.shieldTicks := by
  unfold Game.biteBackTick
  by_cases hpos : g.biteBackTicks > 0
  · simp only [ite_eq_left hpos]
    try dsimp only
    by_cases hz : g.biteBackTicks - 1 = 0 <;> simp [hz, clearScaredCats_shield]
  · simp only [ite_eq_right hpos]

@[simp] theorem biteBackTick_speed (g : Game) : g.biteBackTick.speedTicks = g.speedTicks := by
  unfold Game.biteBackTick
  by_cases hpos : g.biteBackTicks > 0
  · simp only [ite_eq_left hpos]
    try dsimp only
    by_cases hz : g.biteBackTicks - 1 = 0 <;> simp [hz, clearScaredCats_speed]
  · simp only [ite_eq_right hpos]

@[simp] theorem biteBackTick_bootsCharges (g : Game) :
    g.biteBackTick.bootsCharges = g.bootsCharges := by
  unfold Game.biteBackTick
  by_cases hpos : g.biteBackTicks > 0
  · simp only [ite_eq_left hpos]
    try dsimp only
    by_cases hz : g.biteBackTicks - 1 = 0 <;> simp [hz, clearScaredCats_bootsCharges]
  · simp only [ite_eq_right hpos]

@[simp] theorem biteBackTick_cooldown (g : Game) :
    g.biteBackTick.bootsCooldown = g.bootsCooldown := by
  unfold Game.biteBackTick
  by_cases hpos : g.biteBackTicks > 0
  · simp only [ite_eq_left hpos]
    try dsimp only
    by_cases hz : g.biteBackTicks - 1 = 0 <;> simp [hz, clearScaredCats_cooldown]
  · simp only [ite_eq_right hpos]

theorem tickEffects_biteBack (g : Game) :
    g.tickEffects.biteBackTicks =
      if g.biteBackTicks > 0 then g.biteBackTicks - 1 else g.biteBackTicks := by
  unfold Game.tickEffects
  simp

theorem tickEffects_shield (g : Game) :
    g.tickEffects.shieldTicks =
      if g.shieldTicks > 0 then g.shieldTicks - 1 else g.shieldTicks := by
  unfold Game.tickEffects
  simp

theorem tickEffects_speed (g : Game) :
    g.tickEffects.speedTicks =
      if g.speedTicks > 0 then g.speedTicks - 1 else g.speedTicks := by
  unfold Game.tickEffects
  simp

theorem tickEffects_cooldown (g : Game) :
    g.tickEffects.bootsCooldown =
      if g.bootsCooldown > 0 then g.bootsCooldown - 1 else g.bootsCooldown := by
  unfold Game.tickEffects
  simp

theorem tickEffects_bootsCharges (g : Game) :
    g.tickEffects.bootsCharges = g.bootsCharges := by
  unfold Game.tickEffects
  simp

theorem step_preserves_event_bound {g : Game} (h : Inv g) (hw : WalkInv g)
    (action : Action) : (g.step action).events.length ≤ MAX_EVENTS :=
  (step_preserves h hw action).1.events.eventsLen

inductive Reachable : Game → Prop where
  | base (map : List String) (seed : UInt32) :
      WalkInv (Game.fromAscii map seed) → Reachable (Game.fromAscii map seed)
  | step {g : Game} {action : Action} : Reachable g → Reachable (g.step action)

theorem reachable_valid {g : Game} (hr : Reachable g) : Inv g ∧ WalkInv g := by
  induction hr with
  | base map seed hw => exact ⟨fromAscii_inv map seed, hw⟩
  | step _ ih => exact step_preserves ih.1 ih.2 _

theorem reachable_inv {g : Game} (hr : Reachable g) : Inv g :=
  (reachable_valid hr).1

theorem reachable_walkInv {g : Game} (hr : Reachable g) : WalkInv g :=
  (reachable_valid hr).2

theorem step_crumb_count_consistent {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    (g.step action).crumbsRemaining = crumbCount (g.step action).cells :=
  (step_preserves h hw action).1.state.crumbsEq

theorem step_mouse_walkable {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    (g.step action).cellAt (g.step action).mouse ≠ Cell.Wall ∧
      ∀ c ∈ (g.step action).creatures,
        (g.step action).cellAt c.pos ≠ Cell.Wall ∧
        (g.step action).cellAt c.home ≠ Cell.Wall := by
  have hw' := (step_preserves h hw action).2
  exact ⟨hw'.mouseWalk, hw'.creaturesWalk⟩

theorem step_timers_bounded {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    (g.step action).biteBackTicks ≤ BITE_BACK_TICKS ∧
      (g.step action).shieldTicks ≤ SHIELD_TICKS ∧
      (g.step action).speedTicks ≤ SPEED_TICKS ∧
      (g.step action).bootsCharges ≤ U8_MAX ∧
      (g.step action).bootsCooldown ≤ BOOTS_COOLDOWN := by
  have ht := (step_preserves h hw action).1.timers
  exact ⟨ht.biteBackLe, ht.shieldLe, ht.speedLe, ht.bootsChargesLe, ht.bootsCooldownLe⟩

theorem step_lives_bound {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    (g.step action).lives ≤ START_LIVES :=
  (step_preserves h hw action).1.status.livesLe

theorem step_creature_count_bound {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    (g.step action).creatureCount ≤ MAX_CREATURES :=
  (step_preserves h hw action).1.state.creatureCountLe

theorem step_creature_length {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    (g.step action).creatures.length = (g.step action).creatureCount :=
  (step_preserves h hw action).1.state.creatureLen

theorem step_positions_bounded {g : Game} (h : Inv g) (hw : WalkInv g) (action : Action) :
    inBounds (g.step action).mouse ∧ inBounds (g.step action).mouseHome ∧
      ∀ c ∈ (g.step action).creatures, inBounds c.pos ∧ inBounds c.home := by
  have hs := (step_preserves h hw action).1.state
  exact ⟨hs.mouseBounds, hs.mouseHomeBounds, fun c hc => (hs.creaturesValid c hc).1 |> fun h => ⟨h, (hs.creaturesValid c hc).2.1⟩⟩

theorem reset_eq_new (g : Game) : g.reset = Game.new := rfl

theorem resetWithSeed_eq {g : Game} (level : Game.LevelDef) (seed : UInt32) :
    g.resetWithSeed level seed = Game.fromLevel level seed := rfl

theorem step_congr {g1 g2 : Game} {a1 a2 : Action} (hg : g1 = g2) (ha : a1 = a2) :
    g1.step a1 = g2.step a2 := by
  subst hg; subst ha; rfl

theorem fromAscii_congr {m1 m2 : List String} {s1 s2 : UInt32}
    (hm : m1 = m2) (hs : s1 = s2) :
    Game.fromAscii m1 s1 = Game.fromAscii m2 s2 := by
  subst hm; subst hs; rfl

theorem winCheck_zero {g : Game} (hz : g.crumbsRemaining = 0) :
    g.winCheck = ({ g.emit .LevelCleared with status := .Won }) := by
  unfold Game.winCheck
  simp only [ite_eq_left hz]

theorem winCheck_nonzero {g : Game} (hz : g.crumbsRemaining ≠ 0) :
    g.winCheck = g := by
  unfold Game.winCheck
  simp only [ite_eq_right hz]

theorem winCheck_zero_status {g : Game} (hz : g.crumbsRemaining = 0) :
    g.winCheck.status = .Won := by
  rw [winCheck_zero hz]

theorem collectPickup_crumb {g : Game} {pos : Pos} (hcell : g.cellAt pos = .Crumb) :
    g.collectPickup pos =
      ({ (g.setCell pos .Empty) with
          score := satAddU16 g.score 10,
          crumbsRemaining := g.crumbsRemaining - 1 }).emit (.AteCrumb pos 10) := by
  simp [Game.collectPickup, hcell, Game.setCell]

theorem collectPickup_cheese {g : Game} {pos : Pos} (hcell : g.cellAt pos = .Cheese) :
    g.collectPickup pos =
      ({ ((g.setCell pos .Empty).mapCreatures Game.scareCat) with
          score := satAddU16 g.score 50,
          crumbsRemaining := g.crumbsRemaining - 1,
          biteBackTicks := BITE_BACK_TICKS }).emit (.AteCheese pos) := by
  simp [Game.collectPickup, hcell, Game.setCell, Game.mapCreatures]

theorem collectPickup_shield {g : Game} {pos : Pos} (hcell : g.cellAt pos = .Shield) :
    g.collectPickup pos =
      ({ (g.setCell pos .Empty) with shieldTicks := SHIELD_TICKS }).emit (.GotShield pos) := by
  simp [Game.collectPickup, hcell, Game.setCell]

theorem collectPickup_speed {g : Game} {pos : Pos} (hcell : g.cellAt pos = .Speed) :
    g.collectPickup pos =
      ({ (g.setCell pos .Empty) with speedTicks := SPEED_TICKS }).emit (.GotSpeed pos) := by
  simp [Game.collectPickup, hcell, Game.setCell]

theorem collectPickup_boots {g : Game} {pos : Pos} (hcell : g.cellAt pos = .Boots) :
    g.collectPickup pos =
      ({ (g.setCell pos .Empty) with
          bootsCharges := satAddU8 g.bootsCharges BOOTS_CHARGES_ON_PICKUP,
          bootsCooldown := 0 }).emit (.GotBoots pos) := by
  simp [Game.collectPickup, hcell, Game.setCell]

theorem harmBy_shield_absorbs {g : Game} {kind : CreatureKind} {pos : Pos}
    (hsh : g.shieldTicks > 0) :
    g.harmBy kind pos =
      ({ g with shieldTicks := 0 }).emit (.ShieldAbsorbed kind pos) := by
  unfold Game.harmBy
  simp only [ite_eq_left hsh]

theorem harmBy_no_shield {g : Game} {kind : CreatureKind} {pos : Pos}
    (hsh : g.shieldTicks = 0) :
    g.harmBy kind pos = (g.emit (.HitBy kind pos)).loseLife := by
  unfold Game.harmBy
  have hnot : ¬ g.shieldTicks > 0 := by omega
  simp only [ite_eq_right hnot]

theorem applyContact_dog_friendly {g : Game} (idx : Nat) (pos : Pos) (scared : Nat)
    (hsh : g.shieldTicks > 0) :
    g.applyContact idx .Dog pos scared = g.emit (.FriendNudge .Dog pos) := by
  unfold Game.applyContact
  have hf : g.isFriendlyKind .Dog = true := (Game.isFriendlyKind_dog g).mpr hsh
  simp only [hf, ite_eq_left]

theorem applyContact_dog_hostile {g : Game} (idx : Nat) (pos : Pos) (scared : Nat)
    (hsh : g.shieldTicks = 0) :
    g.applyContact idx .Dog pos scared = g.harmBy .Dog pos := by
  unfold Game.applyContact
  have hf : g.isFriendlyKind .Dog = false := by
    cases h : g.isFriendlyKind .Dog
    · rfl
    · have := (Game.isFriendlyKind_dog g).mp h; omega
  simp only [hf, Bool.false_eq_true, ite_false]

theorem applyContact_owl_friendly {g : Game} (idx : Nat) (pos : Pos) (scared : Nat)
    (hwait : g.lastAction = .Wait) :
    g.applyContact idx .Owl pos scared = g.emit (.FriendNudge .Owl pos) := by
  unfold Game.applyContact
  have hf : g.isFriendlyKind .Owl = true := (Game.isFriendlyKind_owl g).mpr hwait
  simp only [hf, ite_eq_left]

theorem applyContact_owl_hostile {g : Game} (idx : Nat) (pos : Pos) (scared : Nat)
    (hwait : g.lastAction ≠ .Wait) :
    g.applyContact idx .Owl pos scared = g.harmBy .Owl pos := by
  unfold Game.applyContact
  have hf : g.isFriendlyKind .Owl = false := by
    cases h : g.isFriendlyKind .Owl
    · rfl
    · have := (Game.isFriendlyKind_owl g).mp h; exact absurd this hwait
  simp only [hf, Bool.false_eq_true, ite_false]

theorem applyContact_cat_scared {g : Game} (idx : Nat) (pos : Pos) {scared : Nat}
    (hs : scared > 0) :
    g.applyContact idx .Cat pos scared =
      (({ g with score := satAddU16 g.score 200 }).modifyCreatureAt idx (fun c =>
        ({ c with respawn := CAT_RESPAWN_TICKS, scared := 0, pos := c.home, dir := .Up } : Creature))).emit
        (.BitCat .Cat pos) := by
  unfold Game.applyContact
  simp only [ite_eq_left hs]

theorem applyContact_cat_hostile {g : Game} (idx : Nat) (pos : Pos) {scared : Nat}
    (hs : scared = 0) :
    g.applyContact idx .Cat pos scared = g.harmBy .Cat pos := by
  unfold Game.applyContact
  have hnot : ¬ scared > 0 := by omega
  simp only [ite_eq_right hnot]

theorem moveDog_friendly_holds {g : Game} {c : Creature} (hsh : g.shieldTicks > 0) :
    g.moveDog c = (c, false, g) := by
  unfold Game.moveDog
  simp only [ite_eq_left hsh]

theorem step_terminal_eq {g : Game} (action : Action) (hs : g.status ≠ Status.Playing) :
    g.step action = { g with events := [] } := by
  unfold Game.step
  simp only [ite_eq_left hs]
  rfl

theorem step_terminal_status {g : Game} (action : Action) (hs : g.status ≠ Status.Playing) :
    (g.step action).status = g.status ∧ (g.step action).tick = g.tick ∧
      (g.step action).mouse = g.mouse ∧ (g.step action).lives = g.lives ∧
      (g.step action).score = g.score ∧ (g.step action).events = [] := by
  rw [step_terminal_eq action hs]
  simp

theorem isFriendly_dog_iff (g : Game) (c : Creature) (hk : c.kind = .Dog) :
    g.isFriendly c = true ↔ g.shieldTicks > 0 := by
  unfold Game.isFriendly
  rw [hk]
  exact Game.isFriendlyKind_dog g

theorem isFriendly_owl_iff (g : Game) (c : Creature) (hk : c.kind = .Owl) :
    g.isFriendly c = true ↔ g.lastAction = .Wait := by
  unfold Game.isFriendly
  rw [hk]
  exact Game.isFriendlyKind_owl g

theorem isFriendly_cat_false (g : Game) (c : Creature) (hk : c.kind = .Cat) :
    g.isFriendly c = false := by
  unfold Game.isFriendly
  rw [hk]
  rfl

theorem isFriendly_squirrel_false (g : Game) (c : Creature) (hk : c.kind = .Squirrel) :
    g.isFriendly c = false := by
  unfold Game.isFriendly
  rw [hk]
  rfl

theorem isFriendly_snake_false (g : Game) (c : Creature) (hk : c.kind = .Snake) :
    g.isFriendly c = false := by
  unfold Game.isFriendly
  rw [hk]
  rfl

theorem isFriendly_hawk_false (g : Game) (c : Creature) (hk : c.kind = .Hawk) :
    g.isFriendly c = false := by
  unfold Game.isFriendly
  rw [hk]
  rfl

theorem step_terminal_absorbing {g : Game} (a b : Action) (hs : g.status ≠ Status.Playing) :
    (g.step a).step b = { g with events := [] } ∧
      (g.step a).status = g.status ∧ (g.step a).events = [] := by
  have h1 := step_terminal_eq a hs
  have h2 := step_terminal_eq (g := g.step a) b (by rw [h1]; exact hs)
  rw [h2, h1]
  simp

theorem step_terminal_won {g : Game} (a : Action) (hs : g.status = .Won) :
    (g.step a).status = .Won ∧ (g.step a).tick = g.tick ∧
      (g.step a).events = [] := by
  have hne : g.status ≠ Status.Playing := by rw [hs]; decide
  exact ⟨by rw [step_terminal_eq a hne]; exact hs, by rw [step_terminal_eq a hne],
    by rw [step_terminal_eq a hne]⟩

theorem step_terminal_gameOver {g : Game} (a : Action) (hs : g.status = .GameOver) :
    (g.step a).status = .GameOver ∧ (g.step a).tick = g.tick ∧
      (g.step a).events = [] := by
  have hne : g.status ≠ Status.Playing := by rw [hs]; decide
  exact ⟨by rw [step_terminal_eq a hne]; exact hs, by rw [step_terminal_eq a hne],
    by rw [step_terminal_eq a hne]⟩

end LdltBym
