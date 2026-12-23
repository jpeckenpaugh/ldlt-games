import Std
import Init.Omega
import LdltBlackjack.Shoe
import LdltBlackjack.Game

/-!
# Canonical state encoding, FNV-1a 64 hash, and golden vectors

Mirrors `crates/ldlt-blackjack/src/hash.rs` and `Game::state_hash`.  All
multi-byte integers are little-endian over the exact byte sequence hashed by
the Rust implementation; FNV-1a is modelled with wrapping arithmetic modulo
`2^64`.
-/

namespace LdltBlackjack

def fnvOffsetBasis : Nat := 0xcbf29ce484222325
def fnvPrime : Nat := 0x00000100000001b3

def fnvStep (h b : Nat) : Nat := ((h ^^^ b) * fnvPrime) % 2^64

def fnvBytes (init : Nat) : List Nat → Nat
  | [] => init
  | b :: rest => fnvBytes (fnvStep init b) rest

def fnv1a64 (bytes : List Nat) : Nat := fnvBytes fnvOffsetBasis bytes

theorem fnvBytes_append (init : Nat) (xs ys : List Nat) :
    fnvBytes init (xs ++ ys) = fnvBytes (fnvBytes init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.cons_append, fnvBytes]
      exact ih (fnvStep init b)

theorem fnvStep_lt (h b : Nat) : fnvStep h b < 2^64 := by
  unfold fnvStep
  exact Nat.mod_lt _ (by decide)

theorem fnvBytes_lt (init : Nat) (bytes : List Nat) (hinit : init < 2^64) :
    fnvBytes init bytes < 2^64 := by
  induction bytes generalizing init with
  | nil => exact hinit
  | cons b rest ih => exact ih (fnvStep init b) (fnvStep_lt init b)

theorem fnv1a64_lt (bytes : List Nat) : fnv1a64 bytes < 2^64 :=
  fnvBytes_lt fnvOffsetBasis bytes (by decide)

theorem fnv1a64_empty : fnv1a64 [] = fnvOffsetBasis := rfl

theorem fnv1a64_a : fnv1a64 [97] = 0xaf63dc4c8601ec8c := by decide

theorem fnv1a64_foobar :
    fnv1a64 [102, 111, 111, 98, 97, 114] = 0x85944171f73967e8 := by decide

def stringBytes (s : String) : List Nat :=
  s.toUTF8.toList.map (fun b => b.toNat)

def leBytes (n : Nat) (count : Nat) : List Nat :=
  (List.range count).map (fun i => (n / 2 ^ (8 * i)) % 256)

theorem leBytes_length (n count : Nat) : (leBytes n count).length = count := by
  unfold leBytes
  simp

theorem leBytes_lt_256 (n count : Nat) :
    ∀ b ∈ leBytes n count, b < 256 := by
  intro b hb
  unfold leBytes at hb
  simp only [List.mem_map, List.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  exact Nat.mod_lt _ (by decide)

def stateTagBytes : List Nat := stringBytes "ldlt-blackjack|state|1"

def handHashBytes (h : Hand) : List Nat :=
  [h.cards.length % 256, if h.doubled then 1 else 0] ++
    h.cards.map (fun c => c.val)

theorem handHashBytes_length (h : Hand) :
    (handHashBytes h).length = h.cards.length + 2 := by
  unfold handHashBytes
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

def State.stateHashBytes (s : State) : List Nat :=
  stateTagBytes ++
  leBytes s.config.seed.toNat 8 ++
  [s.config.decks % 256, s.config.dealerRule.code % 256,
    if s.config.allowDoubleDown then 1 else 0] ++
  leBytes s.config.cutCard 2 ++
  [s.status.code % 256, Outcome.hashCode s.outcome] ++
  leBytes s.handNumber 4 ++
  leBytes s.shoeReshuffles 4 ++
  handHashBytes s.player ++
  handHashBytes s.dealer ++
  leBytes s.rng.state.toNat 8 ++
  leBytes s.shoe.length 2 ++
  s.shoe.map (fun c => c.val)

def State.stateHash (s : State) : Nat :=
  fnv1a64 s.stateHashBytes

theorem State.stateHash_congr {s₁ s₂ : State}
    (h : s₁.stateHashBytes = s₂.stateHashBytes) :
    s₁.stateHash = s₂.stateHash := by
  rw [State.stateHash, State.stateHash, h]

theorem State.stateHash_deterministic (s : State) :
    s.stateHash = s.stateHash := rfl

/-- Lower-case hexadecimal with `0x` prefix, padded to 16 digits. -/
def hex16 (n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  let padded := List.replicate (16 - digits.length) '0' ++ digits
  "0x" ++ String.ofList padded

-- Golden SplitMix64 (kernel decide) and finite shuffle/state vectors
-- (compiled-evaluator native_decide, documented in README.md).
theorem rng_nextU64_seed0_golden :
    (SplitMix64.new 0).nextU64.1 = 0xE220A8397B1DCDAF ∧
    (SplitMix64.new 0).nextU64.2.state = 0x9E3779B97F4A7C15 := by
  decide

theorem shuffle_seed0_state_golden :
    (shuffle (freshShoe 1) (SplitMix64.new 0)).2.state =
      0x850D3FF45BD6B82F := by native_decide

theorem shuffle_seed0_first_eight_golden :
    ((shuffle (freshShoe 1) (SplitMix64.new 0)).1.take 8).map Fin.val =
      [46, 36, 8, 40, 14, 24, 44, 9] := by native_decide

theorem shuffle_seed0_last_eight_golden :
    ((shuffle (freshShoe 1) (SplitMix64.new 0)).1.drop 44).map Fin.val =
      [51, 3, 32, 43, 18, 29, 12, 35] := by native_decide

/-- Golden initial state hash for single-deck seed 0. -/
theorem initial_seed0_hash_golden :
    (State.newState (Config.new 0)).stateHash = 0xfc8b356727fd04d4 := by
  native_decide

/-- Golden single-deck seed 0 deal and post-Hit hash. -/
theorem initial_seed0_deal_golden :
    let s := State.newState (Config.new 0)
    s.player.cards.map Fin.val = [35, 29] ∧
      s.dealer.cards.map Fin.val = [12, 18] := by
  native_decide

theorem hit_seed0_hash_golden :
    let s := State.newState (Config.new 0)
    (s.apply .hit).1.stateHash = 0xee919c8313a29d85 := by
  native_decide

/-- Golden two-deck seed 42 initial state hash. -/
theorem initial_seed42_decks2_hash_golden :
    (State.newState (((Config.new 42).withDecks 2).withCutCard 26)).stateHash =
      0x6732e82754e875dc := by
  native_decide

end LdltBlackjack
