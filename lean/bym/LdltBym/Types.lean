/-!
# Basic types for `ldlt-bym` (Byte-Y-Mice)

These definitions mirror the public value types and constants in
`crates/ldlt-bym/src/lib.rs`. Counters that Rust stores as `u8`/`u16`/`u32`
are represented as `Nat` in the state model and bounded by `Inv` in
`LdltBym.Invariant`; the seeded LCG uses exact `UInt32` wrapping arithmetic.
-/

namespace LdltBym

def ROWS : Nat := 15
def COLS : Nat := 19
def GRID_CELLS : Nat := ROWS * COLS
def MAX_CREATURES : Nat := 12
def MAX_EVENTS : Nat := 16
def MAX_FLOATING : Nat := 8

def BITE_BACK_TICKS : Nat := 40
def SHIELD_TICKS : Nat := 50
def SPEED_TICKS : Nat := 35
def BOOTS_COOLDOWN : Nat := 10
def BOOTS_CHARGES_ON_PICKUP : Nat := 2
def CAT_SCARED_TICKS : Nat := 40
def CAT_RESPAWN_TICKS : Nat := 20
def START_LIVES : Nat := 3

def U32_BOUND : Nat := 4294967296
def U16_MAX : Nat := 65535
def U8_MAX : Nat := 255

structure Pos where
  r : Nat
  c : Nat
  deriving DecidableEq, Repr, Inhabited

def Pos.new (r c : Nat) : Pos := ⟨r, c⟩

inductive Dir where
  | Up
  | Down
  | Left
  | Right
  | None
  deriving DecidableEq, Repr, Inhabited

def Dir.delta : Dir → Int × Int
  | .Up => (-1, 0)
  | .Down => (1, 0)
  | .Left => (0, -1)
  | .Right => (0, 1)
  | .None => (0, 0)

def Dir.opposite : Dir → Dir
  | .Up => .Down
  | .Down => .Up
  | .Left => .Right
  | .Right => .Left
  | .None => .None

def Dir.isSome : Dir → Bool
  | .None => false
  | _ => true

def DIRS : List Dir := [.Up, .Left, .Down, .Right]

def turnLeft : Dir → Dir
  | .Up => .Left
  | .Left => .Down
  | .Down => .Right
  | .Right => .Up
  | .None => .None

def turnRight : Dir → Dir
  | .Up => .Right
  | .Right => .Down
  | .Down => .Left
  | .Left => .Up
  | .None => .None

inductive Cell where
  | Wall
  | Empty
  | Crumb
  | Cheese
  | Shield
  | Speed
  | Boots
  deriving DecidableEq, Repr, Inhabited

def Cell.isWalkable : Cell → Bool
  | .Wall => false
  | _ => true

def Cell.isPickup : Cell → Bool
  | .Crumb | .Cheese | .Shield | .Speed | .Boots => true
  | _ => false

def Cell.isCrumbLike : Cell → Bool
  | .Crumb | .Cheese => true
  | _ => false

@[simp] theorem Cell.isCrumbLike_wall : Cell.Wall.isCrumbLike = false := rfl
@[simp] theorem Cell.isCrumbLike_empty : Cell.Empty.isCrumbLike = false := rfl
@[simp] theorem Cell.isCrumbLike_crumb : Cell.Crumb.isCrumbLike = true := rfl
@[simp] theorem Cell.isCrumbLike_cheese : Cell.Cheese.isCrumbLike = true := rfl
@[simp] theorem Cell.isCrumbLike_shield : Cell.Shield.isCrumbLike = false := rfl
@[simp] theorem Cell.isCrumbLike_speed : Cell.Speed.isCrumbLike = false := rfl
@[simp] theorem Cell.isCrumbLike_boots : Cell.Boots.isCrumbLike = false := rfl

inductive CreatureKind where
  | Cat
  | Dog
  | Squirrel
  | Snake
  | Hawk
  | Owl
  deriving DecidableEq, Repr, Inhabited

structure Creature where
  kind : CreatureKind
  pos : Pos
  home : Pos
  dir : Dir
  scared : Nat
  respawn : Nat
  timer : Nat
  alive : Bool
  deriving DecidableEq, Repr, Inhabited

def Creature.new (kind : CreatureKind) (pos : Pos) (dir : Dir) : Creature :=
  { kind := kind, pos := pos, home := pos, dir := dir,
    scared := 0, respawn := 0, timer := 0, alive := true }

inductive Action where
  | Move (dir : Dir)
  | Jump (dir : Dir)
  | Wait
  deriving DecidableEq, Repr, Inhabited

inductive Status where
  | Playing
  | Won
  | GameOver
  deriving DecidableEq, Repr, Inhabited

inductive Event where
  | Moved (to : Pos)
  | Jumped (to : Pos)
  | Blocked
  | AteCrumb (pos : Pos) (score : Nat)
  | AteCheese (pos : Pos)
  | GotShield (pos : Pos)
  | GotSpeed (pos : Pos)
  | GotBoots (pos : Pos)
  | BitCat (kind : CreatureKind) (pos : Pos)
  | HitBy (kind : CreatureKind) (pos : Pos)
  | ShieldAbsorbed (kind : CreatureKind) (pos : Pos)
  | FriendNudge (kind : CreatureKind) (pos : Pos)
  | LifeLost (lives : Nat)
  | LevelCleared
  | GameOver
  | Nothing
  deriving DecidableEq, Repr, Inhabited

/-- Append an event if the 16-entry log is not yet full. This is observationally
equivalent to Rust's `EventLog::push` (the backing buffer beyond `len` is never
observed). -/
def pushEvent (xs : List Event) (e : Event) : List Event :=
  if xs.length < MAX_EVENTS then xs ++ [e] else xs

theorem length_pushEvent_le {xs : List Event} (h : xs.length ≤ MAX_EVENTS)
    (e : Event) : (pushEvent xs e).length ≤ MAX_EVENTS := by
  unfold pushEvent
  split
  · simp
    omega
  · exact h

/-- Tiny deterministic LCG matching Rust's `Rng`. -/
structure Rng where
  state : UInt32
  deriving DecidableEq, Repr, Inhabited

def Rng.new (seed : UInt32) : Rng :=
  if seed = 0 then ⟨0x1BAD5EED⟩ else ⟨seed⟩

def Rng.nextU32 (r : Rng) : Rng × UInt32 :=
  let s := r.state * 1664525 + 1013904223
  (⟨s⟩, s)

def Rng.nextRange (r : Rng) (bound : UInt32) : Rng × UInt32 :=
  if bound = 0 then (r, 0)
  else
    let (r', x) := r.nextU32
    (r', x % bound)

def satAddU16 (a b : Nat) : Nat := min U16_MAX (a + b)
def satAddU8 (a b : Nat) : Nat := min U8_MAX (a + b)

theorem satAddU16_le (a b : Nat) : satAddU16 a b ≤ U16_MAX := by
  unfold satAddU16
  exact Nat.min_le_left _ _

theorem satAddU8_le (a b : Nat) : satAddU8 a b ≤ U8_MAX := by
  unfold satAddU8
  exact Nat.min_le_left _ _

end LdltBym
