import LdltSpades.Core

/-!
# Canonical FNV-1a 64 state hashing for `ldlt-spades`

Mirrors `crates/ldlt-spades/src/hash.rs`, including field order, widths,
little-endian integer encoding, option tags, and the
`ldlt-spades:state:v1` domain tag.
-/

namespace LdltSpades

def fnvOffsetBasis64 : UInt64 := 0xcbf29ce484222325
def fnvPrime64 : UInt64 := 0x100000001b3

structure Fnv1a64 where
  hash : UInt64
  deriving DecidableEq, Repr

namespace Fnv1a64

def new : Fnv1a64 := { hash := fnvOffsetBasis64 }

def step (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * fnvPrime64

def writeByte (f : Fnv1a64) (byte : UInt8) : Fnv1a64 :=
  { hash := step f.hash byte }

def writeBytes (f : Fnv1a64) (bytes : List UInt8) : Fnv1a64 :=
  { hash := bytes.foldl (fun acc b => step acc b) f.hash }

def writeU8 (f : Fnv1a64) (n : Nat) : Fnv1a64 :=
  f.writeByte (UInt8.ofNat (n % 256))

def writeBool (f : Fnv1a64) (b : Bool) : Fnv1a64 :=
  f.writeByte (if b then 1 else 0)

def writeU16 (f : Fnv1a64) (n : Nat) : Fnv1a64 :=
  let n := n % 65536
  let f := f.writeByte (UInt8.ofNat (n % 256))
  f.writeByte (UInt8.ofNat ((n / 256) % 256))

def writeU32 (f : Fnv1a64) (n : Nat) : Fnv1a64 :=
  let n := n % 4294967296
  let f := f.writeByte (UInt8.ofNat (n % 256))
  let f := f.writeByte (UInt8.ofNat ((n / 256) % 256))
  let f := f.writeByte (UInt8.ofNat ((n / 65536) % 256))
  f.writeByte (UInt8.ofNat ((n / 16777216) % 256))

def writeI32 (f : Fnv1a64) (n : Int) : Fnv1a64 :=
  f.writeU32 (Int.emod n 4294967296).toNat

def writeU64 (f : Fnv1a64) (n : UInt64) : Fnv1a64 :=
  let v := n.toNat
  let f := f.writeU8 (v % 256)
  let f := f.writeU8 ((v / 256) % 256)
  let f := f.writeU8 ((v / 65536) % 256)
  let f := f.writeU8 ((v / 16777216) % 256)
  let f := f.writeU8 ((v / 4294967296) % 256)
  let f := f.writeU8 ((v / 1099511627776) % 256)
  let f := f.writeU8 ((v / 281474976710656) % 256)
  f.writeU8 ((v / 72057594037927936) % 256)

def writeOptionU8 (f : Fnv1a64) : Option Nat → Fnv1a64
  | none => f.writeU8 0
  | some v => (f.writeU8 1).writeU8 v

def writeOptionSeat (f : Fnv1a64) : Option Seat → Fnv1a64
  | none => f.writeU8 0
  | some seat => f.writeU8 (seat.index + 1)

def writeOptionTeam (f : Fnv1a64) : Option Team → Fnv1a64
  | none => f.writeU8 0
  | some team => f.writeU8 (team.index + 1)

end Fnv1a64

def phaseTag : Phase → Nat
  | .bidding => 0
  | .playing => 1
  | .handComplete => 2

def matchResultTag : MatchResult → Nat
  | .ongoing => 0
  | .win .zero => 1
  | .win .one => 2
  | .tie => 3

def nilResultTag : Option NilResult → Nat
  | none => 0
  | some .success => 1
  | some .failed => 2

def writeTeamScore (f : Fnv1a64) (s : TeamHandScore) : Fnv1a64 :=
  let f := f.writeU8 s.team.index
  let f := f.writeU8 s.bid
  let f := f.writeU8 s.tricks
  let f := f.writeU8 s.totalTricks
  let f := f.writeBool s.made
  let f := f.writeI32 s.contractPoints
  let f := f.writeU8 s.overtricks
  let f := f.writeI32 s.nilPoints
  let f := f.writeI32 s.bagPenalty
  let f := f.writeI32 s.scoreDelta
  let f := f.writeU16 s.bagsBefore
  f.writeU16 s.bagsAfter

def writeHandResult (f : Fnv1a64) (result : HandResult) : Fnv1a64 :=
  let f := result.bids.toList.foldl (fun h b => h.writeU8 b) f
  let f := result.tricks.toList.foldl (fun h t => h.writeU8 t) f
  let f := f.writeU8 result.contractTeam.index
  let f := f.writeU8 result.contractBid
  let f := result.nilResults.toList.foldl
    (fun h r => h.writeU8 (nilResultTag r)) f
  let f := result.teams.toList.foldl
    (fun h t => writeTeamScore h t) f
  let f := result.scores.toList.foldl
    (fun h s => h.writeI32 s) f
  f.writeU8 (matchResultTag result.matchResult)

/-- UTF-8 bytes of the hashing domain tag `ldlt-spades:state:v1`. -/
def domainTagBytes : List UInt8 :=
  [108, 100, 108, 116, 45, 115, 112, 97, 100, 101,
   115, 58, 115, 116, 97, 116, 101, 58, 118, 49]

def gameStateHash (g : Game) : UInt64 :=
  let h := Fnv1a64.new
  let h := h.writeBytes domainTagBytes
  let c := g.config
  let h := h.writeI32 c.winningScore
  let h := h.writeBool c.nilBidsEnabled
  let h := h.writeU64 c.seed
  let h := h.writeU8 c.dealer.index
  let h := h.writeU64 g.seed
  let h := h.writeU32 g.handNumber
  let h := h.writeU8 (phaseTag g.phase)
  let h := h.writeU8 g.dealer.index
  let h := h.writeOptionSeat g.leader
  let h := h.writeOptionSeat g.currentPlayer
  let h := g.bids.toList.foldl
    (fun acc b => acc.writeOptionU8 b) h
  let h := h.writeOptionTeam g.contractTeam
  let h := h.writeOptionU8 g.contractBid
  let h := g.scores.toList.foldl
    (fun acc s => acc.writeI32 s) h
  let h := g.bags.toList.foldl
    (fun acc b => acc.writeU16 b) h
  let h := g.tricksWon.toList.foldl
    (fun acc t => acc.writeU8 t) h
  let h := h.writeBool g.spadesBroken
  let h := g.hands.toList.foldl
    (fun acc hand =>
      let acc := acc.writeU8 hand.length
      hand.foldl (fun a c => a.writeU8 c.index) acc) h
  let h := h.writeU8 g.biddingHistory.length
  let h := g.biddingHistory.foldl
    (fun acc r =>
      let acc := acc.writeU8 r.player.index
      acc.writeU8 r.bid) h
  let h := h.writeU8 g.currentTrick.length
  let h := g.currentTrick.foldl
    (fun acc p =>
      let acc := acc.writeU8 p.player.index
      acc.writeU8 p.card.index) h
  let h := h.writeU8 g.trickHistory.length
  let h := g.trickHistory.foldl
    (fun acc r =>
      let acc := acc.writeU8 r.leader.index
      let acc := acc.writeU8 r.winner.index
      let acc := acc.writeU8 r.ledSuit.index
      r.plays.toList.foldl
        (fun a p =>
          let a := a.writeU8 p.player.index
          a.writeU8 p.card.index) acc) h
  let h :=
    match g.handResult with
    | none => h.writeU8 0
    | some result => writeHandResult (h.writeU8 1) result
  h.writeU8 (matchResultTag g.matchResult) |>.hash

def hexU64 (x : UInt64) : String :=
  let digits := Nat.toDigits 16 x.toNat
  let padded := List.replicate (16 - digits.length) '0' ++ digits
  "0x" ++ String.ofList padded

end LdltSpades
