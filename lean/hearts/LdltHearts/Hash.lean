import Std
import LdltHearts.State

/-!
# Canonical state hash for `ldlt-hearts`

Exact mirror of `crates/ldlt-hearts/src/hash.rs`: FNV-1a 64 over the canonical
byte encoding documented in `crates/ldlt-hearts/docs/HEARTS.md`.
-/

namespace LdltHearts

def FNV64_OFFSET : UInt64 := 0xcbf29ce484222325
def FNV64_PRIME : UInt64 := 0x100000001b3

def fnv64Step (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * FNV64_PRIME

def fnv64Bytes (init : UInt64) (bytes : List UInt8) : UInt64 :=
  bytes.foldl fnv64Step init

def fnv64StringFrom (init : UInt64) (s : String) : UInt64 :=
  fnv64Bytes init s.toUTF8.toList

def writeByte (h : UInt64) (n : Nat) : UInt64 :=
  fnv64Step h (UInt8.ofNat n)

def writeBool (h : UInt64) (b : Bool) : UInt64 :=
  writeByte h (if b then 1 else 0)

def writeU8 (h : UInt64) (n : Nat) : UInt64 :=
  writeByte h (n % 256)

def writeU16 (h : UInt64) (n : Nat) : UInt64 :=
  let n := n % 65536
  let h := writeByte h (n % 256)
  writeByte h (n / 256)

def writeU32 (h : UInt64) (n : Nat) : UInt64 :=
  let n := n % 4294967296
  let h := writeByte h (n % 256)
  let h := writeByte h ((n / 256) % 256)
  let h := writeByte h ((n / 65536) % 256)
  writeByte h ((n / 16777216) % 256)

def writeU64 (h : UInt64) (n : Nat) : UInt64 :=
  let n := n % 18446744073709551616
  let h := writeByte h (n % 256)
  let h := writeByte h ((n / 256) % 256)
  let h := writeByte h ((n / 65536) % 256)
  let h := writeByte h ((n / 16777216) % 256)
  let h := writeByte h ((n / 4294967296) % 256)
  let h := writeByte h ((n / 1099511627776) % 256)
  let h := writeByte h ((n / 281474976710656) % 256)
  writeByte h ((n / 72057594037927936) % 256)

def writeOptionSeat (h : UInt64) : Option Seat → UInt64
  | none => writeByte h 0
  | some s => writeByte h (s.index + 1)

def passDirectionTag : PassDirection → Nat
  | .left => 0
  | .right => 1
  | .across => 2
  | .hold => 3

def moonRuleTag : MoonRule → Nat
  | .addToOpponents => 0
  | .addToShooter => 1

def defaultCard : Card := ⟨0, by decide⟩

def cardAt (cards : List Card) (i : Nat) : Card := cards.getD i defaultCard

def cardIndexAt (cards : List Card) (i : Nat) : Nat := (cardAt cards i).val

def writeCards (h : UInt64) : List Card → UInt64
  | [] => h
  | c :: cs => writeCards (writeByte h c.val) cs

def writeTriple (h : UInt64) (cards : List Card) : UInt64 :=
  writeByte (writeByte (writeByte h (cardIndexAt cards 0)) (cardIndexAt cards 1))
    (cardIndexAt cards 2)

def writeHandResult (h : UInt64) : Option HandResult → UInt64
  | none => writeByte h 0
  | some r =>
      let h := writeByte h 1
      let h := writeU32 h r.handNumber
      let h := Seat.all.foldl (fun acc s => writeU8 acc (r.pointsTaken s)) h
      let h := Seat.all.foldl (fun acc s => writeU16 acc (r.scoreDeltas s)) h
      let h := writeOptionSeat h r.shooter
      let h := Seat.all.foldl (fun acc s => writeU16 acc (r.scores s)) h
      let h := writeBool h r.matchOver
      writeOptionSeat h r.winner

def writePassedCards (h : UInt64) : Option PassedCards → UInt64
  | none => writeByte h 0
  | some p =>
      let h := writeByte h 1
      Seat.all.foldl (fun acc s => writeTriple acc (p.cardsFor s)) h

def writeTrickPlay (h : UInt64) (play : TrickPlay) : UInt64 :=
  writeByte (writeByte h play.player.index) play.card.val

def writePlays4 (h : UInt64) (plays : List TrickPlay) : UInt64 :=
  let h := match plays[0]? with | some p => writeTrickPlay h p | none => writeTrickPlay h { player := .zero, card := defaultCard }
  let h := match plays[1]? with | some p => writeTrickPlay h p | none => writeTrickPlay h { player := .zero, card := defaultCard }
  let h := match plays[2]? with | some p => writeTrickPlay h p | none => writeTrickPlay h { player := .zero, card := defaultCard }
  match plays[3]? with | some p => writeTrickPlay h p | none => writeTrickPlay h { player := .zero, card := defaultCard }

def writeTrickHistory (h : UInt64) (history : List TrickRecord) : UInt64 :=
  let h := writeU8 h history.length
  history.foldl (fun acc r =>
    let acc := writeByte acc r.leader.index
    let acc := writeByte acc r.winner.index
    let acc := writeByte acc r.ledSuit.index
    let acc := writeByte acc r.points
    writePlays4 acc r.plays) h

def gameStateHash (g : Game) : UInt64 :=
  let h := fnv64StringFrom FNV64_OFFSET "ldlt-hearts:state:v1"
  let cfg := g.config
  let h := writeU64 h cfg.seed
  let h := writeU8 h cfg.dealer.index
  let h := writeU16 h cfg.winningScore
  let h := writeBool h cfg.passingEnabled
  let h := writeU8 h (passDirectionTag cfg.firstPassDirection)
  let h := writeU32 h cfg.maxHands
  let h := writeU8 h (moonRuleTag cfg.moonRule)
  let h := writeU64 h g.seed
  let h := writeU32 h g.handNumber
  let h := writeU8 h g.phase.tag
  let h := writeU8 h g.dealer.index
  let h := writeOptionSeat h g.leader
  let h := writeOptionSeat h g.currentPlayer
  let h := writeU8 h (passDirectionTag g.passDirection)
  let h := writeBool h g.heartsBroken
  let h := Seat.all.foldl (fun acc s => writeU16 acc (g.scores s)) h
  let h := Seat.all.foldl (fun acc s => writeU8 acc (g.tricksWon s)) h
  let h := Seat.all.foldl (fun acc s => writeU8 acc (g.pointsTaken s)) h
  let h := Seat.all.foldl (fun acc s =>
    let acc := writeU8 acc (g.hands s).cards.length
    writeCards acc (g.hands s).cards) h
  let h := Seat.all.foldl (fun acc s =>
    let submitted := g.passSubmitted s
    let acc := writeBool acc submitted
    match g.pendingPass s with
    | none => writeByte acc 0
    | some cards =>
        let acc := writeByte acc 3
        writeTriple acc cards) h
  let h := writePassedCards h g.passedCards
  let h := writeU8 h g.currentTrick.plays.length
  let h := g.currentTrick.plays.foldl (fun acc p => writeTrickPlay acc p) h
  let h := writeTrickHistory h g.trickHistory
  let h := writeHandResult h g.handResult
  let h := writeOptionSeat h g.winner
  writeBool h g.isMatchOver

def Game.stateHash (g : Game) : UInt64 := gameStateHash g

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexFixed (digits : Nat) (n : Nat) : String :=
  let rec go (m : Nat) (k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go (m / 16) k' (hexDigitLower (m % 16) :: acc)
  String.ofList (go n digits [])

def hexU64 (x : UInt64) : String := "0x" ++ hexFixed 16 x.toNat
def hexU64Bare (x : UInt64) : String := hexFixed 16 x.toNat

end LdltHearts
