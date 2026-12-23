import Init

/-!
# FNV-1a 64-bit model

This module mirrors the byte-oriented FNV-1a hashing used by
`crates/ldlt-poker/src/hash.rs`.  Values are represented as `Nat` reduced
modulo `2^64` after every byte and multiplication step.  Structural lemmas
(append/composition, boundedness, golden vectors) are kernel-checked.
-/

namespace LdltPoker

def fnvOffsetBasis : Nat := 0xcbf29ce484222325
def fnvPrime : Nat := 0x00000100000001b3
def mod64 : Nat := 18446744073709551616

def fnvStep (h byte : Nat) : Nat :=
  ((h ^^^ byte) * fnvPrime) % mod64

def fnvBytes (init : Nat) : List Nat → Nat
  | [] => init
  | b :: rest => fnvBytes (fnvStep init b) rest

def fnv1a64 (bytes : List Nat) : Nat := fnvBytes fnvOffsetBasis bytes

theorem fnvBytes_nil (init : Nat) : fnvBytes init [] = init := rfl

theorem fnvBytes_append (init : Nat) (xs ys : List Nat) :
    fnvBytes init (xs ++ ys) = fnvBytes (fnvBytes init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.cons_append, fnvBytes]
      exact ih (fnvStep init b)

theorem fnvStep_lt (h b : Nat) : fnvStep h b < mod64 := by
  unfold fnvStep
  exact Nat.mod_lt _ (by decide)

theorem fnvBytes_lt (init : Nat) (bytes : List Nat) (hinit : init < mod64) :
    fnvBytes init bytes < mod64 := by
  induction bytes generalizing init with
  | nil => exact hinit
  | cons b rest ih => exact ih (fnvStep init b) (fnvStep_lt init b)

theorem fnv1a64_lt (bytes : List Nat) : fnv1a64 bytes < mod64 :=
  fnvBytes_lt fnvOffsetBasis bytes (by decide)

theorem fnv1a64_empty : fnv1a64 [] = 0xcbf29ce484222325 := rfl

theorem fnv1a64_a : fnv1a64 [97] = 0xaf63dc4c8601ec8c := by decide

theorem fnv1a64_foobar :
    fnv1a64 [102, 111, 111, 98, 97, 114] = 0x85944171f73967e8 := by decide

theorem fnvBytes_deterministic (init : Nat) (bytes : List Nat) :
    fnvBytes init bytes = fnvBytes init bytes := rfl

/-- Lower-case hexadecimal with zero padding to width `w`. -/
def hexPad (w n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  let padded := List.replicate (w - digits.length) '0' ++ digits
  String.ofList padded

def hexU64 (n : Nat) : String := "0x" ++ hexPad 16 n

def hexU32 (n : Nat) : String := hexPad 8 n

end LdltPoker
