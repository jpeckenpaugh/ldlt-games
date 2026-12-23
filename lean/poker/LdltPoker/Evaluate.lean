import LdltPoker.Cards

/-!
# Five-to-seven card Texas Hold'em hand evaluator

Mirrors `crates/ldlt-poker/src/evaluate.rs`: categories ordered high card
through straight flush, wheel `A-2-3-4-5` as a five-high straight, raw rank
kickers, and deterministic best-five-of-seven selection.
-/

namespace LdltPoker

inductive HandCategory where
  | highCard
  | onePair
  | twoPair
  | threeOfAKind
  | straight
  | flush
  | fullHouse
  | fourOfAKind
  | straightFlush
  deriving DecidableEq, BEq, Repr, Inhabited

def HandCategory.index : HandCategory → Nat
  | .highCard => 0
  | .onePair => 1
  | .twoPair => 2
  | .threeOfAKind => 3
  | .straight => 4
  | .flush => 5
  | .fullHouse => 6
  | .fourOfAKind => 7
  | .straightFlush => 8

def HandCategory.name : HandCategory → String
  | .highCard => "high_card"
  | .onePair => "one_pair"
  | .twoPair => "two_pair"
  | .threeOfAKind => "three_of_a_kind"
  | .straight => "straight"
  | .flush => "flush"
  | .fullHouse => "full_house"
  | .fourOfAKind => "four_of_a_kind"
  | .straightFlush => "straight_flush"

def HandCategory.all : List HandCategory :=
  [.highCard, .onePair, .twoPair, .threeOfAKind, .straight,
   .flush, .fullHouse, .fourOfAKind, .straightFlush]

theorem HandCategory.index_lt_nine (c : HandCategory) : c.index < 9 := by
  cases c <;> decide

theorem HandCategory.index_injective {a b : HandCategory}
    (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> simp [HandCategory.index] at h ⊢

theorem HandCategory.name_nonempty (c : HandCategory) : c.name ≠ "" := by
  cases c <;> decide

abbrev Kicker := Fin 13

def fin13 (n : Nat) : Kicker := ⟨n % 13, Nat.mod_lt _ (by decide)⟩

/-- A comparable hand value: category plus five raw rank kickers. -/
structure HandValue where
  category : HandCategory
  k0 : Kicker
  k1 : Kicker
  k2 : Kicker
  k3 : Kicker
  k4 : Kicker
  deriving DecidableEq, BEq, Repr, Inhabited

def HandValue.kickers (v : HandValue) : List Nat :=
  [v.k0.val, v.k1.val, v.k2.val, v.k3.val, v.k4.val]

/-- Base-13 lexicographic code: category dominates all kickers. -/
def HandValue.code (v : HandValue) : Nat :=
  v.category.index * 371293 + v.k0.val * 28561 + v.k1.val * 2197 +
    v.k2.val * 169 + v.k3.val * 13 + v.k4.val

def HandValue.mkWith (category : HandCategory) (ks : List Nat) : HandValue :=
  { category := category
    k0 := fin13 (ks.getD 0 0)
    k1 := fin13 (ks.getD 1 0)
    k2 := fin13 (ks.getD 2 0)
    k3 := fin13 (ks.getD 3 0)
    k4 := fin13 (ks.getD 4 0) }

def HandValue.lt (a b : HandValue) : Prop := a.code < b.code
def HandValue.le (a b : HandValue) : Prop := a.code ≤ b.code

instance (a b : HandValue) : Decidable (a.lt b) :=
  Nat.decLt a.code b.code

instance (a b : HandValue) : Decidable (a.le b) :=
  Nat.decLe a.code b.code

def HandValue.compare (a b : HandValue) : Ordering :=
  if a.code < b.code then .lt
  else if b.code < a.code then .gt
  else .eq

theorem HandValue.lt_irrefl (a : HandValue) : ¬ a.lt a :=
  Nat.lt_irrefl a.code

theorem HandValue.lt_trans {a b c : HandValue} (hab : a.lt b) (hbc : b.lt c) :
    a.lt c :=
  Nat.lt_trans hab hbc

theorem HandValue.le_refl (a : HandValue) : a.le a := Nat.le_refl a.code

theorem HandValue.le_trans {a b c : HandValue} (hab : a.le b) (hbc : b.le c) :
    a.le c :=
  Nat.le_trans hab hbc

theorem HandValue.le_antisymm_code {a b : HandValue} (hab : a.le b) (hba : b.le a) :
    a.code = b.code :=
  Nat.le_antisymm hab hba

theorem HandValue.lt_of_le_of_lt {a b c : HandValue} (hab : a.le b) (hbc : b.lt c) :
    a.lt c :=
  Nat.lt_of_le_of_lt hab hbc

theorem HandValue.lt_of_lt_of_le {a b c : HandValue} (hab : a.lt b) (hbc : b.le c) :
    a.lt c :=
  Nat.lt_of_lt_of_le hab hbc

theorem HandValue.le_of_lt {a b : HandValue} (h : a.lt b) : a.le b :=
  Nat.le_of_lt h

theorem HandValue.lt_trichotomy_code (a b : HandValue) :
    a.lt b ∨ a.code = b.code ∨ b.lt a := by
  unfold HandValue.lt
  rcases Nat.lt_trichotomy a.code b.code with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem HandValue.compare_eq_iff (a b : HandValue) :
    a.compare b = .eq ↔ a.code = b.code := by
  unfold HandValue.compare
  by_cases h1 : a.code < b.code
  · simp [h1, Nat.ne_of_lt h1]
  · by_cases h2 : b.code < a.code
    · simp [h1, h2, Nat.ne_of_gt h2]
    · have heq : a.code = b.code := by omega
      simp [heq]

theorem HandValue.compare_lt_iff (a b : HandValue) :
    a.compare b = .lt ↔ a.lt b := by
  unfold HandValue.compare HandValue.lt
  by_cases h1 : a.code < b.code
  · simp [h1]
  · by_cases h2 : b.code < a.code <;> simp [h1, h2]

theorem HandValue.compare_gt_iff (a b : HandValue) :
    a.compare b = .gt ↔ b.lt a := by
  unfold HandValue.compare HandValue.lt
  by_cases h1 : a.code < b.code
  · simp [h1, Nat.not_lt_of_lt h1]
  · by_cases h2 : b.code < a.code <;> simp [h1, h2]

theorem HandValue.lt_asymm {a b : HandValue} (h : a.lt b) : ¬ b.lt a :=
  Nat.lt_asymm h

theorem HandValue.eq_of_compare_eq {a b : HandValue} (h : a.compare b = .eq) :
    a.code = b.code :=
  (HandValue.compare_eq_iff a b).mp h

theorem HandValue.compare_eq_of_code_eq {a b : HandValue} (h : a.code = b.code) :
    a.compare b = .eq :=
  (HandValue.compare_eq_iff a b).mpr h

theorem HandValue.compare_antisymm_of_eq {a b : HandValue}
    (h : a.compare b = .eq) : b.compare a = .eq :=
  HandValue.compare_eq_of_code_eq (HandValue.eq_of_compare_eq h).symm

theorem HandValue.code_lt_of_category_lt {a b : HandValue}
    (h : a.category.index < b.category.index) : a.lt b := by
  unfold HandValue.lt HandValue.code
  have hk0 : a.k0.val < 13 := a.k0.isLt
  have hk1 : a.k1.val < 13 := a.k1.isLt
  have hk2 : a.k2.val < 13 := a.k2.isLt
  have hk3 : a.k3.val < 13 := a.k3.isLt
  have hk4 : a.k4.val < 13 := a.k4.isLt
  have hb0 : b.k0.val < 13 := b.k0.isLt
  have hb1 : b.k1.val < 13 := b.k1.isLt
  have hb2 : b.k2.val < 13 := b.k2.isLt
  have hb3 : b.k3.val < 13 := b.k3.isLt
  have hb4 : b.k4.val < 13 := b.k4.isLt
  omega

def countRank (cards : List Card) (r : Nat) : Nat :=
  cards.foldl (fun n c => if c.rank == r then n + 1 else n) 0

def countSuit (cards : List Card) (s : Nat) : Nat :=
  cards.foldl (fun n c => if c.suit == s then n + 1 else n) 0

def rankMask (cards : List Card) : Nat :=
  cards.foldl (fun m c => m ||| (1 <<< c.rank)) 0

def hasFlush (cards : List Card) : Bool :=
  match cards with
  | [] => false
  | c :: _ => countSuit cards c.suit == 5

def wheelMask : Nat :=
  (1 <<< 12) ||| (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 3)

def straightLoop (mask : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, high =>
      if high < 4 then none
      else
        let window := 31 <<< (high - 4)
        if mask &&& window == window then some high
        else straightLoop mask fuel (high - 1)

def straightHigh (mask : Nat) : Option Nat :=
  if mask &&& wheelMask == wheelMask then some 3
  else straightLoop mask 13 12

def descRanksAux (mask : Nat) : Nat → List Nat
  | 0 => if mask &&& 1 == 1 then [0] else []
  | r + 1 =>
      let rank := r + 1
      if mask &&& (1 <<< rank) == (1 <<< rank) then
        rank :: descRanksAux mask r
      else descRanksAux mask r

def descRanks (mask : Nat) : List Nat := descRanksAux mask 12

/-- Evaluate a five-card hand.  Kickers are raw rank indices with trailing
zeros; the function is total and agrees with the Rust evaluator on length-5
inputs. -/
def evaluateFive (cards : List Card) : HandValue :=
  let mask := rankMask cards
  let straight := straightHigh mask
  let flush := hasFlush cards
  if flush then
    match straight with
    | some high => HandValue.mkWith .straightFlush [high]
    | none => HandValue.mkWith .flush (descRanks mask)
  else
    match straight with
    | some high => HandValue.mkWith .straight [high]
    | none =>
        let ranks := descRanks mask
        let four := ranks.find? (fun r => countRank cards r == 4)
        match four with
        | some quad =>
            let singles := ranks.filter (fun r => countRank cards r == 1)
            HandValue.mkWith .fourOfAKind (quad :: singles.take 1)
        | none =>
            let three := ranks.find? (fun r => countRank cards r == 3)
            let pairs := (ranks.filter (fun r => countRank cards r == 2)).take 2
            match three with
            | some trips =>
                match pairs with
                | p :: _ => HandValue.mkWith .fullHouse [trips, p]
                | [] =>
                    let singles := ranks.filter (fun r => countRank cards r == 1)
                    HandValue.mkWith .threeOfAKind (trips :: singles.take 2)
            | none =>
                match pairs with
                | p1 :: p2 :: _ =>
                    let singles := ranks.filter (fun r => countRank cards r == 1)
                    HandValue.mkWith .twoPair (p1 :: p2 :: singles.take 1)
                | p1 :: [] =>
                    let singles := ranks.filter (fun r => countRank cards r == 1)
                    HandValue.mkWith .onePair (p1 :: singles.take 3)
                | [] => HandValue.mkWith .highCard (descRanks mask)

structure BestFive where
  value : HandValue
  cards : List Card
  deriving DecidableEq, Repr

/-- All `k`-card sublists of `cards`, in ascending combination order. -/
def sublistsLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, c :: cs =>
      (sublistsLen k cs).map (List.cons c) ++ sublistsLen (k + 1) cs
termination_by k cards => cards.length

inductive SublistOfLen {α : Type} : List α → Nat → List α → Prop where
  | nil (L : List α) : SublistOfLen L 0 []
  | take {c : α} {cs k l} :
      SublistOfLen cs k l → SublistOfLen (c :: cs) (k + 1) (c :: l)
  | skip {c : α} {cs k l} :
      SublistOfLen cs k l → SublistOfLen (c :: cs) k l

theorem SublistOfLen.length {α : Type} {L : List α} {k : Nat} {l : List α}
    (h : SublistOfLen L k l) : l.length = k := by
  induction h with
  | nil => rfl
  | take _ ih => simp [ih]
  | skip _ ih => exact ih

theorem SublistOfLen.mem {α : Type} {L : List α} {k : Nat} {l : List α}
    (h : SublistOfLen L k l) : ∀ x ∈ l, x ∈ L := by
  induction h with
  | nil => intro x hx; simp at hx
  | take _ ih =>
      intro x hx
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (ih x hx)
  | skip _ ih =>
      intro x hx
      simp only [List.mem_cons]
      exact Or.inr (ih x hx)

private theorem mem_sublistsLen_cons_take {α : Type} (c : α) (cs : List α)
    (k : Nat) (l : List α) (h : l ∈ sublistsLen k cs) :
    c :: l ∈ sublistsLen (k + 1) (c :: cs) := by
  unfold sublistsLen
  exact List.mem_append_left _ (List.mem_map.mpr ⟨l, h, rfl⟩)

private theorem mem_sublistsLen_cons_skip {α : Type} (c : α) (cs : List α)
    (k : Nat) (l : List α) (h : l ∈ sublistsLen k cs) :
    l ∈ sublistsLen k (c :: cs) := by
  cases k with
  | zero =>
      have hl : l = [] := by
        unfold sublistsLen at h
        simpa using h
      subst hl
      unfold sublistsLen
      simp
  | succ k' =>
      unfold sublistsLen
      exact List.mem_append_right _ h

theorem mem_sublistsLen_of_sublistOfLen {α : Type} {L : List α} {k : Nat} {l : List α}
    (h : SublistOfLen L k l) : l ∈ sublistsLen k L := by
  induction h with
  | nil L => unfold sublistsLen; simp
  | take _ ih => exact mem_sublistsLen_cons_take _ _ _ _ ih
  | skip _ ih => exact mem_sublistsLen_cons_skip _ _ _ _ ih

theorem sublistOfLen_of_mem_sublistsLen {α : Type} {L : List α} {k : Nat} {l : List α}
    (h : l ∈ sublistsLen k L) : SublistOfLen L k l := by
  induction L generalizing k l with
  | nil =>
      cases k with
      | zero =>
          unfold sublistsLen at h
          simp at h
          subst h
          exact SublistOfLen.nil []
      | succ k' =>
          unfold sublistsLen at h
          simp at h
  | cons c cs ih =>
      cases k with
      | zero =>
          unfold sublistsLen at h
          simp at h
          subst h
          exact SublistOfLen.nil _
      | succ k' =>
          unfold sublistsLen at h
          simp only [List.mem_append, List.mem_map] at h
          rcases h with ⟨rest, hrest, rfl⟩ | hskip
          · exact SublistOfLen.take (ih hrest)
          · exact SublistOfLen.skip (ih hskip)

theorem sublistsLen_nonempty_of_le {α : Type} {L : List α} {k : Nat}
    (h : k ≤ L.length) : (sublistsLen k L).length > 0 := by
  induction L generalizing k with
  | nil =>
      have hk : k = 0 := Nat.eq_zero_of_le_zero h
      subst hk
      unfold sublistsLen
      simp
  | cons c cs ih =>
      cases k with
      | zero => unfold sublistsLen; simp
      | succ k' =>
          have hk : k' ≤ cs.length := by simpa using h
          have hrest := ih hk
          unfold sublistsLen
          have hmap : 0 < ((sublistsLen k' cs).map (List.cons c)).length := by
            simpa using hrest
          simp only [List.length_append]
          omega

/-- Combine one candidate subset with the best result of the remaining
subsets, preferring the earlier subset on equal values. -/
def bestAmongRest (s : List Card) (acc : Option BestFive) : Option BestFive :=
  match acc with
  | none => some { value := evaluateFive s, cards := s }
  | some best =>
      if hlt : (evaluateFive s).lt best.value then
        some best
      else if hgt : best.value.lt (evaluateFive s) then
        some { value := evaluateFive s, cards := s }
      else
        some { value := evaluateFive s, cards := s }

/-- Deterministic best-five selection over `sublistsLen 5`, keeping the first
subset on equal values. -/
def bestAmong : List (List Card) → Option BestFive
  | [] => none
  | s :: rest => bestAmongRest s (bestAmong rest)

theorem bestAmong_none_iff (subsets : List (List Card)) :
    bestAmong subsets = none ↔ subsets = [] := by
  cases subsets with
  | nil => simp [bestAmong]
  | cons s rest =>
      unfold bestAmong bestAmongRest
      split
      · simp
      · split <;> simp

theorem bestAmong_mem {subsets : List (List Card)} {best : BestFive}
    (h : bestAmong subsets = some best) : best.cards ∈ subsets := by
  revert best
  induction subsets with
  | nil => intro best h; simp [bestAmong] at h
  | cons s rest ih =>
      intro best h
      unfold bestAmong bestAmongRest at h
      split at h
      · injection h with hb
        subst hb
        exact List.mem_cons_self ..
      · next bestTail htail =>
          split at h
          · injection h with hb
            subst hb
            exact List.mem_cons_of_mem _ (ih htail)
          · split at h
            · injection h with hb
              subst hb
              exact List.mem_cons_self ..
            · injection h with hb
              subst hb
              exact List.mem_cons_self ..

theorem bestAmong_value {subsets : List (List Card)} {best : BestFive}
    (h : bestAmong subsets = some best) : best.value = evaluateFive best.cards := by
  revert best
  induction subsets with
  | nil => intro best h; simp [bestAmong] at h
  | cons s rest ih =>
      intro best h
      unfold bestAmong bestAmongRest at h
      split at h
      · injection h with hb
        subst hb
        rfl
      · next bestTail htail =>
          split at h
          · injection h with hb
            subst hb
            exact ih htail
          · split at h
            · injection h with hb
              subst hb
              rfl
            · injection h with hb
              subst hb
              rfl

theorem bestAmong_max {subsets : List (List Card)} {best : BestFive}
    (h : bestAmong subsets = some best) :
    ∀ s ∈ subsets, (evaluateFive s).code ≤ best.value.code := by
  revert best
  induction subsets with
  | nil => intro best h; simp [bestAmong] at h
  | cons s rest ih =>
      intro best h
      unfold bestAmong bestAmongRest at h
      split at h
      · next hnone =>
          injection h with hb
          subst hb
          have hrest : rest = [] := (bestAmong_none_iff rest).mp hnone
          subst hrest
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx
          exact Nat.le_refl _
      · next bestTail htail =>
          have htailmax := ih htail
          split at h
          · next hlt =>
            injection h with hb
            subst hb
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Nat.le_of_lt hlt
            · exact htailmax x hx
          · next hltneg =>
            split at h
            · next hgt =>
              injection h with hb
              subst hb
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact Nat.le_refl _
              · exact Nat.le_trans (htailmax x hx) (Nat.le_of_lt hgt)
            · next hnot =>
              injection h with hb
              subst hb
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact Nat.le_refl _
              · have hx' := htailmax x hx
                have h1 : ¬ (evaluateFive s).code < bestTail.value.code := by
                  intro hc
                  exact hltneg (by unfold HandValue.lt; exact hc)
                have h2 : ¬ bestTail.value.code < (evaluateFive s).code := by
                  intro hc
                  exact hnot (by unfold HandValue.lt; exact hc)
                have heq : bestTail.value.code = (evaluateFive s).code := by omega
                rw [heq] at hx'
                exact hx'

theorem bestAmong_isSome_of_nonempty {subsets : List (List Card)}
    (h : subsets ≠ []) : (bestAmong subsets).isSome = true := by
  cases subsets with
  | nil => contradiction
  | cons s rest =>
      unfold bestAmong bestAmongRest
      split
      · rfl
      · split
        · rfl
        · split <;> rfl

/-- Best five-card subset of 5, 6, or 7 cards, or `none` outside that range. -/
def bestFive (cards : List Card) : Option BestFive :=
  if 5 ≤ cards.length ∧ cards.length ≤ 7 then
    bestAmong (sublistsLen 5 cards)
  else none

def evaluate (cards : List Card) : Option HandValue :=
  (bestFive cards).map (fun b => b.value)

def evaluateSeven (cards : List Card) : HandValue :=
  match bestFive cards with
  | some b => b.value
  | none => HandValue.mkWith .highCard []

theorem bestFive_none_of_length {cards : List Card}
    (h : cards.length < 5 ∨ cards.length > 7) : bestFive cards = none := by
  unfold bestFive
  rcases h with h | h
  · have hn : ¬ (5 ≤ cards.length ∧ cards.length ≤ 7) := by omega
    simp [hn]
  · have hn : ¬ (5 ≤ cards.length ∧ cards.length ≤ 7) := by omega
    simp [hn]

theorem bestFive_some_of_length {cards : List Card}
    (h : 5 ≤ cards.length ∧ cards.length ≤ 7) :
    ∃ best, bestFive cards = some best := by
  unfold bestFive
  simp only [h, true_and, ite_true]
  have hne : sublistsLen 5 cards ≠ [] := by
    intro hempty
    have hlen := sublistsLen_nonempty_of_le (L := cards) (k := 5) h.1
    simp [hempty] at hlen
  have hs := bestAmong_isSome_of_nonempty hne
  cases hb : bestAmong (sublistsLen 5 cards) with
  | none => simp [hb] at hs
  | some b => exact ⟨b, rfl⟩

theorem bestFive_spec {cards : List Card} {best : BestFive}
    (h : bestFive cards = some best) :
    best.cards ∈ sublistsLen 5 cards ∧
      best.cards.length = 5 ∧
      SublistOfLen cards 5 best.cards ∧
      best.value = evaluateFive best.cards ∧
      ∀ s ∈ sublistsLen 5 cards, (evaluateFive s).code ≤ best.value.code := by
  unfold bestFive at h
  split at h
  · have hmem := bestAmong_mem h
    have hval := bestAmong_value h
    have hmax := bestAmong_max h
    have hsub := sublistOfLen_of_mem_sublistsLen hmem
    exact ⟨hmem, hsub.length, hsub, hval, hmax⟩
  · simp at h

theorem bestFive_sound {cards : List Card} {best : BestFive}
    (h : bestFive cards = some best) :
    SublistOfLen cards 5 best.cards ∧
      best.cards.length = 5 ∧
      best.value = evaluateFive best.cards ∧
      ∀ s ∈ sublistsLen 5 cards, (evaluateFive s).code ≤ best.value.code := by
  have hs := bestFive_spec h
  exact ⟨hs.2.2.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-- Concrete evaluator category chain used as a kernel-checked sanity vector. -/
theorem evaluator_category_chain :
    (evaluateFive (cardsFromCodes ["AS", "KD", "9H", "6S", "3C"])).category = .highCard ∧
    (evaluateFive (cardsFromCodes ["QS", "QD", "AH", "9S", "4C"])).category = .onePair ∧
    (evaluateFive (cardsFromCodes ["6S", "6D", "3H", "3S", "KC"])).category = .twoPair ∧
    (evaluateFive (cardsFromCodes ["KS", "KD", "KH", "AS", "QS"])).category = .threeOfAKind ∧
    (evaluateFive (cardsFromCodes ["6S", "7D", "8H", "9S", "TC"])).category = .straight ∧
    (evaluateFive (cardsFromCodes ["AS", "JS", "9S", "6S", "4S"])).category = .flush ∧
    (evaluateFive (cardsFromCodes ["5S", "5D", "5H", "2S", "2D"])).category = .fullHouse ∧
    (evaluateFive (cardsFromCodes ["7S", "7D", "7H", "7C", "AS"])).category = .fourOfAKind ∧
    (evaluateFive (cardsFromCodes ["AS", "KS", "QS", "JS", "TS"])).category = .straightFlush := by
  decide

theorem evaluator_wheel_values :
    (evaluateFive (cardsFromCodes ["AS", "2D", "3H", "4S", "5C"])).code =
      (HandValue.mkWith .straight [3]).code ∧
    (evaluateFive (cardsFromCodes ["AS", "2S", "3S", "4S", "5S"])).code =
      (HandValue.mkWith .straightFlush [3]).code := by
  decide

end LdltPoker
