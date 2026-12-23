import LdltEuchre.Game

/-!
# Canonical FNV-1a 64 state hash

Mirrors `crates/ldlt-euchre/src/hash.rs` byte for byte.  Every integer is
serialized little-endian at its Rust width and only live prefix slots are
hashed.
-/

namespace LdltEuchre

def fnvOffsetBasis : UInt64 := 0xcbf29ce484222325
def fnvPrime : UInt64 := 0x00000100000001b3

def fnvStep (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat b.toNat) * fnvPrime

def fnvBytes (bytes : List UInt8) : UInt64 :=
  bytes.foldl fnvStep fnvOffsetBasis

def asciiBytes (s : String) : List UInt8 := s.toUTF8.toList

def byteOfNat (n : Nat) : UInt8 := UInt8.ofNat n

def u16LEBytes (n : Nat) : List UInt8 :=
  [byteOfNat (n % 256), byteOfNat ((n / 256) % 256)]

def u32LEBytes (n : Nat) : List UInt8 :=
  [byteOfNat (n % 256),
   byteOfNat ((n / 256) % 256),
   byteOfNat ((n / 65536) % 256),
   byteOfNat ((n / 16777216) % 256)]

def u64LEBytes (n : Nat) : List UInt8 :=
  (List.range 8).map (fun i => byteOfNat ((n / 256 ^ i) % 256))

def boolByte (b : Bool) : UInt8 := if b then 1 else 0

def optionSeatByte : Option Seat → UInt8
  | none => 0
  | some s => byteOfNat (s.index + 1)

def optionTeamByte : Option Team → UInt8
  | none => 0
  | some t => byteOfNat (t.index + 1)

def optionCardBytes : Option Card → List UInt8
  | none => [0]
  | some c => [1, byteOfNat c.index]

def optionSuitBytes : Option Suit → List UInt8
  | none => [0]
  | some s => [1, byteOfNat s.index]

def bidActionBytes : BidAction → List UInt8
  | .pass => [0]
  | .orderUp trump dealer => [1, byteOfNat trump.index, byteOfNat dealer.index]
  | .callTrump trump => [2, byteOfNat trump.index]

def bidRecordBytes (r : BidRecord) : List UInt8 :=
  [byteOfNat r.player.index, byteOfNat r.round] ++ bidActionBytes r.action

def handsHashBytes (g : Game) : List UInt8 :=
  (List.finRange 4).flatMap (fun i : Fin 4 =>
    let hand := g.hands i
    byteOfNat hand.length :: hand.map (fun c => byteOfNat c.index))

def buriedHashBytes (g : Game) : List UInt8 :=
  byteOfNat g.buried.length :: g.buried.map (fun c => byteOfNat c.index)

def biddingHashBytes (g : Game) : List UInt8 :=
  byteOfNat g.biddingHistory.length ::
    g.biddingHistory.flatMap bidRecordBytes

def trickPlays4 (r : TrickRecord) : List TrickPlay :=
  (List.range 4).map (fun i => r.plays.getD i { player := .zero, card := defaultCard })

def currentTrickHashBytes (g : Game) : List UInt8 :=
  byteOfNat g.currentTrick.length ::
    g.currentTrick.flatMap (fun p =>
      [byteOfNat p.player.index, byteOfNat p.card.index])

def trickHistoryHashBytes (g : Game) : List UInt8 :=
  byteOfNat g.trickHistory.length ::
    g.trickHistory.flatMap (fun r =>
      [byteOfNat r.leader.index, byteOfNat r.winner.index, byteOfNat r.ledSuit.index] ++
        (trickPlays4 r).flatMap (fun p =>
          [byteOfNat p.player.index, byteOfNat p.card.index]))

def handResultHashBytes : Option HandResult → List UInt8
  | none => [0]
  | some .passedOut => [1]
  | some (.scored s) =>
      [2,
       byteOfNat s.winnerTeam.index,
       byteOfNat s.makerTeam.index,
       byteOfNat s.makerTricks,
       byteOfNat s.defenderTricks,
       byteOfNat s.points,
       boolByte s.euchred,
       boolByte s.march,
       boolByte s.gameOver]

def stateHashInput (g : Game) : List UInt8 :=
  asciiBytes "ldlt-euchre:state:v1" ++
    u16LEBytes g.config.winningScore ++
    [boolByte g.config.stickTheDealer] ++
    u64LEBytes g.config.seed.toNat ++
    [byteOfNat g.config.dealer.index] ++
    u64LEBytes g.seed.toNat ++
    u32LEBytes g.handNumber ++
    [byteOfNat g.phase.tag, byteOfNat g.callingRound, byteOfNat g.dealer.index] ++
    [optionSeatByte g.leader] ++
    [optionSeatByte g.currentPlayer] ++
    optionCardBytes g.upcard ++
    optionSuitBytes g.trump ++
    [optionSeatByte g.maker] ++
    [optionSeatByte g.orderedUpBy] ++
    u16LEBytes (g.score .zero) ++
    u16LEBytes (g.score .one) ++
    [byteOfNat (g.tricksWon (Game.teamFin .zero)),
     byteOfNat (g.tricksWon (Game.teamFin .one))] ++
    handsHashBytes g ++
    buriedHashBytes g ++
    biddingHashBytes g ++
    currentTrickHashBytes g ++
    trickHistoryHashBytes g ++
    handResultHashBytes g.handResult ++
    [optionTeamByte g.winningTeam]

/-- Deterministic FNV-1a 64-bit hash of the complete game state. -/
def stateHash (g : Game) : UInt64 :=
  fnvBytes (stateHashInput g)

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexU64 (x : UInt64) : String :=
  let rec go (n : Nat) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => go (n / 16) k (hexDigitLower (n % 16) :: acc)
  String.ofList (go x.toNat 16 [])

end LdltEuchre
