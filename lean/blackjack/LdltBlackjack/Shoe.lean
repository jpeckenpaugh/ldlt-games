import Std
import Init.Omega
import Init.Data.List.Nat.Perm
import LdltBlackjack.Hand
import LdltBlackjack.Rng

/-!
# Multi-deck shoe, deterministic Fisher–Yates shuffle, and conservation

Mirrors `crates/ldlt-blackjack/src/shoe.rs` and `ldlt_cards::shuffle`.
The shoe is a list of cards ordered bottom-to-top; the top/end card is drawn
from the end.  Swapping two live indices is proved to be a list permutation,
so shuffling preserves the length and the count of every card.
-/

namespace LdltBlackjack

/-- One standard 52-card deck in canonical card-index order. -/
def standardDeck : List Card := List.finRange 52

/-- `decks` concatenated standard decks. -/
def freshShoe : Nat → List Card
  | 0 => []
  | n + 1 => freshShoe n ++ standardDeck

theorem standardDeck_length : standardDeck.length = 52 := by
  simp [standardDeck]

theorem freshShoe_length (decks : Nat) :
    (freshShoe decks).length = 52 * decks := by
  induction decks with
  | zero => rfl
  | succ n ih =>
      unfold freshShoe
      rw [List.length_append, ih, standardDeck_length]
      omega

theorem standardDeck_count (c : Card) :
    standardDeck.count c = 1 := by
  unfold standardDeck
  exact (List.nodup_finRange 52).count_of_mem (List.mem_finRange c)

theorem freshShoe_count (decks : Nat) (c : Card) :
    (freshShoe decks).count c = decks := by
  induction decks with
  | zero => rfl
  | succ n ih =>
      unfold freshShoe
      rw [List.count_append, ih, standardDeck_count]

/-- Swap positions `i` and `j` when both are live, else leave the list as-is. -/
def swapAt (xs : List Card) (i j : Nat) : List Card :=
  if h : i < xs.length ∧ j < xs.length then
    let a := xs[i]'h.1
    let b := xs[j]'h.2
    (xs.set i b).set j a
  else
    xs

theorem swapAt_perm (xs : List Card) (i j : Nat) :
    List.Perm (swapAt xs i j) xs := by
  unfold swapAt
  split
  · rename_i h
    exact List.set_set_perm h.1 h.2
  · exact List.Perm.refl xs

theorem swapAt_length (xs : List Card) (i j : Nat) :
    (swapAt xs i j).length = xs.length :=
  (swapAt_perm xs i j).length_eq

theorem swapAt_count (xs : List Card) (i j : Nat) (c : Card) :
    (swapAt xs i j).count c = xs.count c :=
  (swapAt_perm xs i j).count_eq c

/-- Fisher–Yates loop over positions `i, i-1, ..., 1`. -/
def shuffleAux (xs : List Card) (i : Nat) (rng : SplitMix64) :
    List Card × SplitMix64 :=
  match i with
  | 0 => (xs, rng)
  | k + 1 =>
      let (j, rng1) := rng.nextBounded (k + 2)
      shuffleAux (swapAt xs (k + 1) j) k rng1

/-- Shuffle a live shoe with the crate's SplitMix64 stream. -/
def shuffle (xs : List Card) (rng : SplitMix64) : List Card × SplitMix64 :=
  shuffleAux xs (xs.length - 1) rng

theorem shuffleAux_perm (xs : List Card) (i : Nat) (rng : SplitMix64)
    (hi : i < xs.length) :
    List.Perm (shuffleAux xs i rng).1 xs := by
  induction i generalizing xs rng with
  | zero =>
      simp [shuffleAux]
  | succ k ih =>
      unfold shuffleAux
      let res := rng.nextBounded (k + 2)
      let j := res.1
      let rng1 := res.2
      have hj : j < k + 2 := by
        exact SplitMix64.nextBounded_lt rng (by omega : 0 < k + 2)
      have hperm : List.Perm (swapAt xs (k + 1) j) xs := swapAt_perm xs (k + 1) j
      have hlen : (swapAt xs (k + 1) j).length = xs.length :=
        swapAt_length xs (k + 1) j
      have hk : k < (swapAt xs (k + 1) j).length := by omega
      have ih' := ih (swapAt xs (k + 1) j) rng1 hk
      exact ih'.trans hperm

theorem shuffle_perm (xs : List Card) (rng : SplitMix64) :
    List.Perm (shuffle xs rng).1 xs := by
  unfold shuffle
  by_cases h : xs.length = 0
  · have hsub : xs.length - 1 = 0 := by omega
    rw [hsub]
    simp [shuffleAux]
  · have hi : xs.length - 1 < xs.length := by omega
    exact shuffleAux_perm xs (xs.length - 1) rng hi

theorem shuffle_length (xs : List Card) (rng : SplitMix64) :
    (shuffle xs rng).1.length = xs.length :=
  (shuffle_perm xs rng).length_eq

theorem shuffle_count (xs : List Card) (rng : SplitMix64) (c : Card) :
    (shuffle xs rng).1.count c = xs.count c :=
  (shuffle_perm xs rng).count_eq c

/-- Pop the top/end card of the shoe (bottom-to-top list). -/
def drawTop (xs : List Card) : Option (Card × List Card) :=
  match xs.getLast? with
  | none => none
  | some c => some (c, xs.dropLast)

theorem drawTop_append_single (rest : List Card) (c : Card) :
    drawTop (rest ++ [c]) = some (c, rest) := by
  unfold drawTop
  simp [List.dropLast_append_of_ne_nil]

theorem drawTop_spec {xs : List Card} {c : Card} {rest : List Card}
    (h : drawTop xs = some (c, rest)) :
    xs = rest ++ [c] := by
  unfold drawTop at h
  split at h
  · cases h
  · rename_i c' hlast
    injection h with hpair
    injection hpair with hc hrest
    subst hc
    subst hrest
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    simp [List.dropLast_append_of_ne_nil]

theorem drawTop_length {xs : List Card} {c : Card} {rest : List Card}
    (h : drawTop xs = some (c, rest)) :
    rest.length + 1 = xs.length := by
  have hs := drawTop_spec h
  rw [hs]
  simp

theorem drawTop_count {xs : List Card} {c : Card} {rest : List Card}
    (h : drawTop xs = some (c, rest)) (x : Card) :
    xs.count x = rest.count x + (if x = c then 1 else 0) := by
  have hs := drawTop_spec h
  rw [hs, List.count_append]
  simp [List.count_cons]
  by_cases hx : x = c
  · subst hx
    simp
  · have hcx : c ≠ x := fun h => hx h.symm
    simp [hx, hcx]

theorem drawTop_none_of_empty : drawTop ([] : List Card) = none := by
  simp [drawTop]

theorem drawTop_some_of_ne_nil {xs : List Card} (h : xs ≠ []) :
    ∃ c rest, drawTop xs = some (c, rest) := by
  cases xs with
  | nil => contradiction
  | cons x xt =>
      have hlast : (x :: xt).getLast? ≠ none := by
        cases hg : (x :: xt).getLast? with
        | none =>
            have := (List.getLast?_eq_none_iff).mp hg
            contradiction
        | some c => simp
      unfold drawTop
      cases hg : (x :: xt).getLast? with
      | none => contradiction
      | some c => exact ⟨c, (x :: xt).dropLast, rfl⟩

end LdltBlackjack
