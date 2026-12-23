import LdltSolitaire.Types

/-!
# State hashing

FNV-1a 64 over the exact byte layout documented by the crate: seed
little-endian bytes, draw count byte, each tableau column length plus
`(card index, face-up)` bytes bottom-to-top, stock length and indices, waste
length and indices, and each foundation in canonical suit order with length
and indices.
-/

namespace LdltSolitaire

def fnvOffsetBasis : Nat := 0xcbf29ce484222325

def fnvPrime : Nat := 0x00000100000001b3

def fnvStep (hash byte : Nat) : Nat :=
  ((hash ^^^ byte) * fnvPrime) % 2^64

def fnv1a64Bytes (init : Nat) : List Nat → Nat
  | [] => init
  | byte :: rest => fnv1a64Bytes (fnvStep init byte) rest

def fnv1a64 (bytes : List Nat) : Nat := fnv1a64Bytes fnvOffsetBasis bytes

def hex16 (n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  let padded := List.replicate (16 - digits.length) '0' ++ digits
  "0x" ++ String.ofList padded

/-- Eight little-endian bytes of a 64-bit seed. -/
def seedBytes (seed : Nat) : List Nat :=
  (List.range 8).map (fun i => (seed / 2^(8 * i)) % 256)

def boolByte (flag : Bool) : Nat :=
  if flag then 1 else 0

/-- Exact byte stream hashed by `Game::state_hash`. -/
def stateHashBytes (g : Game) : List Nat :=
  seedBytes g.config.seed ++
    [g.config.drawMode.count] ++
    (g.tableau.flatMap (fun column =>
      [column.length] ++
        column.flatMap (fun slot =>
          [slot.card.val, boolByte slot.faceUp]))) ++
    [g.stock.length] ++
    g.stock.map Card.index ++
    [g.waste.length] ++
    g.waste.map Card.index ++
    g.foundations.flatMap (fun pile =>
      [pile.length] ++ pile.map Card.index)

/-- FNV-1a 64 state hash. -/
def stateHash (g : Game) : Nat :=
  fnv1a64 (stateHashBytes g)

theorem fnv1a64Bytes_nil (init : Nat) :
    fnv1a64Bytes init [] = init := rfl

theorem fnv1a64Bytes_append (init : Nat) (xs ys : List Nat) :
    fnv1a64Bytes init (xs ++ ys) =
      fnv1a64Bytes (fnv1a64Bytes init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons byte rest ih =>
      simp only [List.cons_append, fnv1a64Bytes]
      exact ih (fnvStep init byte)

theorem fnvStep_lt (hash byte : Nat) : fnvStep hash byte < 2^64 := by
  unfold fnvStep
  exact Nat.mod_lt _ (by decide)

theorem fnv1a64Bytes_lt (init : Nat) (bytes : List Nat) (hinit : init < 2^64) :
    fnv1a64Bytes init bytes < 2^64 := by
  induction bytes generalizing init with
  | nil => exact hinit
  | cons byte rest ih =>
      exact ih (fnvStep init byte) (fnvStep_lt init byte)

theorem fnv1a64_lt (bytes : List Nat) : fnv1a64 bytes < 2^64 :=
  fnv1a64Bytes_lt fnvOffsetBasis bytes (by decide)

theorem stateHash_lt (g : Game) : stateHash g < 2^64 :=
  fnv1a64_lt (stateHashBytes g)

theorem fnv1a64_empty : fnv1a64 [] = 0xcbf29ce484222325 := rfl

theorem fnv1a64_a : fnv1a64 [97] = 0xaf63dc4c8601ec8c := by decide

theorem fnv1a64_foobar :
    fnv1a64 [102, 111, 111, 98, 97, 114] = 0x85944171f73967e8 := by decide

theorem stateHash_congr {g₁ g₂ : Game}
    (h : stateHashBytes g₁ = stateHashBytes g₂) :
    stateHash g₁ = stateHash g₂ := by
  simp [stateHash, h]

end LdltSolitaire
