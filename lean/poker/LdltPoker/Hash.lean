import LdltPoker.Fnv
import LdltPoker.Game

/-!
# Canonical full-state hash encoding

Byte-for-byte model of `crates/ldlt-poker/src/hash.rs` and
`docs/POKER.md`.  All integers are little-endian, cards are canonical
indices `0..51`, and the result is FNV-1a 64 reduced modulo `2^64`.
-/

namespace LdltPoker

def u32Bytes (n : Nat) : List Nat :=
  [n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256]

def u64Bytes (n : Nat) : List Nat :=
  (List.range 8).map (fun i => (n / (256 ^ i)) % 256)

def u8Byte (n : Nat) : List Nat := [n % 256]

def boolByte (b : Bool) : Nat := if b then 1 else 0

def cardByte (c : Card) : Nat := c.val

def optSeatBytes : Option Seat → List Nat
  | none => [0]
  | some s => [1, s.index]

def fixed5Cards (cards : List Card) : List Nat :=
  (cards ++ List.replicate 5 defaultCard).take 5 |>.map cardByte

def showdownHandBytes (h : ShowdownHand) : List Nat :=
  [h.seat.index, cardByte h.hole0, cardByte h.hole1,
   h.value.category.index] ++
    h.value.kickers ++
    fixed5Cards h.bestFive

def handResultBytes (r : HandResult) : List Nat :=
  u32Bytes r.handNumber ++
  u32Bytes r.pot ++
  u32Bytes r.awards0 ++
  u32Bytes r.awards1 ++
  optSeatBytes r.folded ++
  optSeatBytes r.oddChip ++
  match r.showdown with
  | none => [0]
  | some sd =>
      [1] ++
      fixed5Cards sd.board ++
      showdownHandBytes sd.hand0 ++
      showdownHandBytes sd.hand1

def configBytes (c : Config) : List Nat :=
  u64Bytes c.seed ++
  u32Bytes c.startingStack ++
  u32Bytes c.smallBlind ++
  u32Bytes c.bigBlind ++
  u32Bytes c.smallBet ++
  u32Bytes c.bigBet ++
  [c.maxRaises % 256]

def phaseBytes (p : Phase) : List Nat :=
  match p with
  | .betting s => [0, s.index]
  | .handComplete => [1, 0]

def optionalPlayerBytes : Option Seat → List Nat
  | none => [0]
  | some s => [1, s.index]

def playerStateBytes (p : Player) : List Nat :=
  u32Bytes p.stack ++
  u32Bytes p.committed ++
  u32Bytes p.streetCommitted ++
  [boolByte p.folded]

def stateHashBytes (g : Game) : List Nat :=
  [76, 68, 76, 84, 80, 79, 75, 69, 82, 1] ++
  configBytes g.config ++
  u32Bytes g.handNumber ++
  u64Bytes g.handSeed ++
  u64Bytes g.rngState ++
  [g.button.index, g.street.index] ++
  phaseBytes g.phase ++
  optionalPlayerBytes g.currentPlayer ++
  [g.board.length % 256] ++
  (g.board.map cardByte) ++
  [cardByte g.p0.hole0, cardByte g.p0.hole1,
   cardByte g.p1.hole0, cardByte g.p1.hole1] ++
  [g.deck.length % 256] ++
  (g.deck.reverse.map cardByte) ++
  playerStateBytes g.p0 ++
  playerStateBytes g.p1 ++
  u32Bytes g.currentBet ++
  [g.betUnits % 256, boolByte g.needsToAct.1, boolByte g.needsToAct.2] ++
  match g.handResult with
  | none => [0]
  | some r => [1] ++ handResultBytes r

def Game.stateHash (g : Game) : Nat :=
  fnv1a64 (stateHashBytes g)

theorem stateHash_eq (g : Game) :
    g.stateHash = fnv1a64 (stateHashBytes g) := rfl

theorem stateHash_bytes_lt (g : Game) :
    g.stateHash < mod64 :=
  fnv1a64_lt (stateHashBytes g)

end LdltPoker
