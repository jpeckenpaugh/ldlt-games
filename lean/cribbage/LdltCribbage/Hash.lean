import LdltCribbage.Game

/-!
# Deterministic state hash

Exact model of `crates/ldlt-cribbage/src/hash.rs`: 64-bit FNV-1a over the
tagged `ldlt-cribbage:state:v1` byte stream with little-endian multi-byte
integers and only live values hashed.
-/

namespace LdltCribbage

def fnvOffset : UInt64 := 0xcbf29ce484222325
def fnvPrime : UInt64 := 0x00000100000001b3

def fnvStep (h : UInt64) (byte : Nat) : UInt64 :=
  (h ^^^ UInt64.ofNat (byte % 256)) * fnvPrime

def fnvBytes (h : UInt64) : List Nat → UInt64
  | [] => h
  | b :: bs => fnvBytes (fnvStep h b) bs

/-- ASCII bytes of `ldlt-cribbage:state:v1`, written out explicitly so kernel
evaluation does not depend on opaque string encoding. -/
def stateTagBytes : List Nat :=
  [108, 100, 108, 116, 45,
   99, 114, 105, 98, 98, 97, 103, 101, 58,
   115, 116, 97, 116, 101, 58, 118, 49]

theorem stateTagBytes_length : stateTagBytes.length = 22 := rfl

def writeNatLE (h : UInt64) (n : Nat) : Nat → UInt64
  | 0 => h
  | k + 1 => writeNatLE (fnvStep h (n % 256)) (n / 256) k

def writeU8 (h : UInt64) (n : Nat) : UInt64 := fnvStep h (n % 256)
def writeBool (h : UInt64) (b : Bool) : UInt64 := fnvStep h (if b then 1 else 0)
def writeU16 (h : UInt64) (n : Nat) : UInt64 := writeNatLE h n 2
def writeU32 (h : UInt64) (n : Nat) : UInt64 := writeNatLE h n 4
def writeU64 (h : UInt64) (n : Nat) : UInt64 := writeNatLE h n 8

def writeSeatIndex (h : UInt64) (s : Seat) : UInt64 := writeU8 h s.index

def writeOptionSeat (h : UInt64) : Option Seat → UInt64
  | none => writeU8 h 0
  | some s => writeU8 h (s.index + 1)

def writeShowStage (h : UInt64) : Option ShowStage → UInt64
  | none => writeU8 h 0
  | some s => writeU8 h s.tag

def writeHand (h : UInt64) (hand : List Card) : UInt64 :=
  hand.foldl (fun acc c => writeU8 acc c.val) (writeU8 h hand.length)

def writeScore (h : UInt64) (s : HandScore) : UInt64 :=
  writeU8 (writeU8 (writeU8 (writeU8 (writeU8 (writeU8 h s.fifteens)
    s.pairs) s.runs) s.flush) s.nobs) s.total

def writePairU8 (h : UInt64) (p : Nat × Nat) : UInt64 :=
  writeU8 (writeU8 h p.1) p.2

def writePairU16 (h : UInt64) (p : Nat × Nat) : UInt64 :=
  writeU16 (writeU16 h p.1) p.2

def writePegPlay (h : UInt64) (p : PegPlay) : UInt64 :=
  let h := writeSeatIndex h p.player
  let h := writeU8 h p.card.val
  let h := writeU8 h p.count
  let h := writeBool h p.fifteen
  let h := writeBool h p.thirtyOne
  let h := writeU8 h p.pairs
  let h := writeU8 h p.runs
  let h := writeU8 h p.lastCard
  writeU8 h p.points

def writePegging (h : UInt64) (plays : List PegPlay) : UInt64 :=
  plays.foldl writePegPlay (writeU8 h plays.length)

def writeHandResult (h : UInt64) (r : HandResult) : UInt64 :=
  let h := writeSeatIndex h r.dealer
  let h := writeU8 h r.starter.val
  let h := writeU8 h r.heels
  let h := writePairU8 h r.peggingPoints
  let h := writePairU8 h r.peggingFifteens
  let h := writePairU8 h r.peggingThirtyOnes
  let h := writePairU8 h r.peggingPairs
  let h := writePairU8 h r.peggingRuns
  let h := writePairU8 h r.peggingLastCard
  let h := writeScore h r.handScores.1
  let h := writeScore h r.handScores.2
  let h := writeScore h r.cribScore
  let h := writeSeatIndex h r.cribOwner
  let h := writePairU16 h r.pointsThisHand
  let h := writePairU16 h r.finalScores
  let h := writeOptionSeat h r.winner
  let h := writeBool h r.gameOver
  writeU8 h r.stagesCounted

/-- Exact `Game::state_hash()` byte stream of `hash.rs`. -/
def stateHash (g : Game) : UInt64 :=
  let h := fnvBytes fnvOffset stateTagBytes
  let h := writeU64 h g.config.seed.toNat
  let h := writeU16 h g.config.winningScore
  let h := writeU8 h g.config.firstDealer.index
  let h := writeU64 h g.seed.toNat
  let h := writeU32 h g.handNumber
  let h := writeU8 h g.phase.tag
  let h := writeShowStage h g.showStage
  let h := writeU8 h g.dealer.index
  let h := writeOptionSeat h g.currentPlayer
  let h := writeU8 h g.starter.val
  let h := writeU8 h g.runningCount
  let h := writeU8 h g.roundStart
  let h := writeOptionSeat h g.roundLastPlayer
  let h := writeBool h (pairGet g.goSaid .zero)
  let h := writeBool h (pairGet g.goSaid .one)
  let h := writeBool h (pairGet g.discarded .zero)
  let h := writeBool h (pairGet g.discarded .one)
  let h := writeU16 h (pairGet g.scores .zero)
  let h := writeU16 h (pairGet g.scores .one)
  let h := writeHand h (pairGet g.hands .zero)
  let h := writeHand h (pairGet g.hands .one)
  let h := writeHand h (pairGet g.keptHands .zero)
  let h := writeHand h (pairGet g.keptHands .one)
  let h := writeHand h g.crib
  let h := writePegging h g.pegging
  let h :=
    match g.handResult with
    | none => writeU8 h 0
    | some r => writeHandResult (writeU8 h 1) r
  writeOptionSeat h g.winner

/-- Structural congruence of the hash with respect to observational equality
(definitional equality gives equal hashes). -/
theorem stateHash_congr {g g' : Game} (h : g = g') : stateHash g = stateHash g' := by
  subst h; rfl

/-- Equal games have equal hashes. -/
theorem stateHash_of_eq {g g' : Game} (h : g = g') : stateHash g = stateHash g' :=
  stateHash_congr h

/-- Golden seed-0 deal prefix and initial state hash. -/
theorem golden_seed0_deal :
    let perm := shuffledPermutation 0
    (perm.take 13).map (fun c : Card => c.val) =
      [46, 36, 8, 40, 14, 24, 44, 9, 15, 0, 10, 6, 34] := by
  decide

theorem golden_seed0_hands :
    let g := Game.new (Config.new 0)
    (g.hand .one).map (fun c : Card => c.val) = [8, 10, 14, 15, 44, 46] ∧
    (g.hand .zero).map (fun c : Card => c.val) = [0, 6, 9, 24, 36, 40] ∧
    g.phase = .discard ∧ g.dealer = .zero ∧ g.currentPlayer = some .one ∧
    g.handNumber = 1 := by
  decide

set_option maxRecDepth 200000 in
theorem golden_seed0_hash :
    stateHash (Game.new (Config.new 0)) = 0x7ed0db1886fb0d01 := by
  decide

theorem golden_seed42_deal :
    let perm := shuffledPermutation 42
    (perm.take 13).map (fun c : Card => c.val) =
      [6, 28, 12, 39, 40, 0, 26, 25, 22, 4, 46, 36, 27] := by
  decide

set_option maxRecDepth 200000 in
theorem golden_seed42_hash :
    stateHash (Game.new (Config.new 42)) = 0x77063ed22d065886 := by
  decide

end LdltCribbage
