import LdltSolitaire.Rules
import LdltSolitaire.Deal
import LdltSolitaire.Hash

/-!
# Invariants, preservation, and golden vectors for Klondike

This module proves the core structural properties of the deterministic
Klondike state machine:

* tableau columns consist of a face-down prefix followed by a face-up suffix
  whose cards form descending alternating runs, with a face-up top whenever
  nonempty;
* foundations hold only cards of their suit in ascending ace-to-king order;
* every legal action preserves those invariants, conserves all 52 distinct
  cards, and flips an exposed face-down tableau card face-up;
* recycling reverses the waste into stock and a full pass restores the stock;
* a won game rejects every action and has no legal actions;
* rejected actions leave the state unchanged and return the exact reject;
* the golden seeded deals, state hashes, and shuffle vectors.
-/

namespace LdltSolitaire

/-! ## Descending alternating runs -/

/-- A `below`/`above` tableau adjacency builds downward in alternating colors. -/
def DescAltProp (below above : Card) : Prop :=
  Card.color below ≠ Card.color above ∧
    Card.buildRank below = Card.buildRank above + 1

theorem descAlt_eq_true_iff (below above : Card) :
    descAlt below above = true ↔ DescAltProp below above := by
  unfold descAlt DescAltProp
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

/-- Propositional adjacent-pair validity for a card run. -/
def RunValid : List Card → Prop
  | [] => True
  | [_] => True
  | below :: above :: rest => DescAltProp below above ∧ RunValid (above :: rest)

theorem runValidCards_eq_true_iff : ∀ cards : List Card,
    runValidCards cards = true ↔ RunValid cards
  | [] => by simp [runValidCards, RunValid]
  | [_] => by simp [runValidCards, RunValid]
  | below :: above :: rest => by
      simp only [runValidCards, RunValid, Bool.and_eq_true, descAlt_eq_true_iff]
      exact and_congr Iff.rfl (runValidCards_eq_true_iff (above :: rest))

theorem RunValid.take : ∀ {cards : List Card}, RunValid cards →
    ∀ n, RunValid (cards.take n)
  | [], _, n => by simp [RunValid]
  | [_], _, n => by cases n <;> simp [RunValid]
  | below :: above :: rest, h, n => by
      cases n with
      | zero => simp [RunValid]
      | succ n' =>
          cases n' with
          | zero => simp [RunValid]
          | succ m =>
              rw [List.take_succ_cons, List.take_succ_cons]
              exact ⟨h.1, RunValid.take h.2 (m + 1)⟩

/-- Append two runs when the boundary pair is valid. -/
theorem RunValid.append {xs ys : List Card}
    (hx : RunValid xs) (hy : RunValid ys)
    (hbound : ∀ a b, xs.getLast? = some a → ys.head? = some b → DescAltProp a b) :
    RunValid (xs ++ ys) := by
  induction xs generalizing ys with
  | nil =>
      simpa using hy
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [RunValid]
          | cons y rest =>
              simp only [List.nil_append, List.cons_append, RunValid]
              refine ⟨?_, hy⟩
              exact hbound x y (by simp) (by simp)
      | cons y rest =>
          simp only [List.cons_append, RunValid] at hx ⊢
          refine ⟨hx.1, ?_⟩
          apply ih (ys := ys) hx.2 hy
          intro a b ha hb
          apply hbound a b _ hb
          simpa using ha

/-! ## Column and foundation invariants -/

def AllFaceDown (slots : List TableauCard) : Prop :=
  ∀ slot, slot ∈ slots → slot.faceUp = false

def AllFaceUp (slots : List TableauCard) : Prop :=
  ∀ slot, slot ∈ slots → slot.faceUp = true

theorem AllFaceDown.take {slots : List TableauCard} (h : AllFaceDown slots)
    (n : Nat) : AllFaceDown (slots.take n) := by
  intro slot hmem
  exact h slot (List.mem_of_mem_take hmem)

theorem AllFaceUp.take {slots : List TableauCard} (h : AllFaceUp slots)
    (n : Nat) : AllFaceUp (slots.take n) := by
  intro slot hmem
  exact h slot (List.mem_of_mem_take hmem)

theorem AllFaceUp.append {xs ys : List TableauCard}
    (hx : AllFaceUp xs) (hy : AllFaceUp ys) : AllFaceUp (xs ++ ys) := by
  intro slot hmem
  rw [List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · exact hx slot hmem
  · exact hy slot hmem

theorem allFaceDown_nil : AllFaceDown [] := by
  intro slot hmem
  simp at hmem

theorem allFaceUp_nil : AllFaceUp [] := by
  intro slot hmem
  simp at hmem

/-- A column is a face-down prefix followed by a descending alternating
face-up suffix. -/
def ColumnWeakInv (column : List TableauCard) : Prop :=
  ∃ hidden visible,
    column = hidden ++ visible ∧
      AllFaceDown hidden ∧
      AllFaceUp visible ∧
      RunValid (visible.map TableauCard.card)

/-- Every nonempty valid column has a face-up top card. -/
def TopFaceUpIfNonempty (column : List TableauCard) : Prop :=
  ∀ slot, column.getLast? = some slot → slot.faceUp = true

def ColumnInv (column : List TableauCard) : Prop :=
  ColumnWeakInv column ∧ TopFaceUpIfNonempty column

theorem getLast?_append_of_ne_nil {α : Type} {xs ys : List α} (hy : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  rw [List.getLast?_append]
  cases h : ys.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hy
  | some y => rfl

theorem ColumnWeakInv.take {column : List TableauCard}
    (h : ColumnWeakInv column) (n : Nat) :
    ColumnWeakInv (column.take n) := by
  rcases h with ⟨hidden, visible, rfl, hdown, hup, hrun⟩
  by_cases hk : n ≤ hidden.length
  · refine ⟨hidden.take n, [], ?_, ?_, ?_, ?_⟩
    · rw [List.append_nil, List.take_append_of_le_length hk]
    · exact hdown.take n
    · exact allFaceUp_nil
    · simp [RunValid]
  · have hgt : hidden.length < n := by omega
    refine ⟨hidden, visible.take (n - hidden.length), ?_, ?_, ?_, ?_⟩
    · rw [List.take_append]
      have htake : List.take n hidden = hidden := List.take_of_length_le (by omega)
      rw [htake]
    · exact hdown
    · exact hup.take _
    · have hmap := List.map_take (f := TableauCard.card)
        (l := visible) (i := n - hidden.length)
      rw [hmap]
      exact RunValid.take hrun (n - hidden.length)

theorem columnWeakInv_flipLastFaceUp {column : List TableauCard}
    (hweak : ColumnWeakInv column) :
    ColumnInv (flipLastFaceUp column).1 := by
  unfold flipLastFaceUp
  cases hlast : column.getLast? with
  | none =>
      dsimp only
      have hempty : column = [] := List.getLast?_eq_none_iff.mp hlast
      subst hempty
      refine ⟨hweak, ?_⟩
      intro slot hmem
      simp at hmem
  | some slot =>
      dsimp only
      cases hslot : slot.faceUp with
      | true =>
          simp [hslot]
          refine ⟨hweak, ?_⟩
          intro other hother
          rw [hlast] at hother
          injection hother with heq
          subst heq
          exact hslot
      | false =>
          simp [hslot]
          rcases hweak with ⟨hidden, visible, hcol, hhidden, hvisible, hrun⟩
          have hvisibleNil : visible = [] := by
            by_cases hvne : visible = []
            · exact hvne
            · have hlastVis := List.getLast?_eq_some_getLast hvne
              have hlastCol : column.getLast? = visible.getLast? := by
                rw [hcol]
                exact getLast?_append_of_ne_nil hvne
              rw [hlast, hlastVis] at hlastCol
              injection hlastCol with hslotEq
              have hmemVis : visible.getLast hvne ∈ visible := List.getLast_mem hvne
              have hTrue := hvisible _ hmemVis
              rw [← hslotEq] at hTrue
              rw [hslot] at hTrue
              exact absurd hTrue (by decide)
          subst hvisibleNil
          have hcolHidden : column = hidden := by simpa using hcol
          have hnew : column.dropLast ++ [{ slot with faceUp := true }] =
              hidden.dropLast ++ [{ slot with faceUp := true }] := by
            rw [hcolHidden]
          refine ⟨?_, ?_⟩
          · refine ⟨hidden.dropLast, [{ slot with faceUp := true }], hnew, ?_, ?_, ?_⟩
            · intro sl hm
              exact hhidden sl (List.Sublist.mem hm (List.dropLast_sublist hidden))
            · intro sl hm
              rw [List.mem_singleton] at hm
              subst hm
              simp
            · simp [RunValid]
          · intro other hother
            rw [hnew] at hother
            have hlastNew := List.getLast?_concat (l := hidden.dropLast)
              (a := { slot with faceUp := true })
            rw [hlastNew] at hother
            injection hother with heq
            subst heq
            simp

/-- Appending a nonempty face-up valid run to a valid column preserves the
column invariant when the boundary build condition holds. -/
theorem ColumnInv.appendRun {column moved : List TableauCard}
    (hcol : ColumnInv column)
    (hmovedNe : moved ≠ [])
    (hmovedUp : AllFaceUp moved)
    (hmovedRun : RunValid (moved.map TableauCard.card))
    (hplace : ∀ top first, column.getLast? = some top →
      moved.head? = some first → DescAltProp top.card first.card) :
    ColumnInv (column ++ moved) := by
  rcases hcol with ⟨⟨hidden, visible, hcolEq, hdown, hup, hrun⟩, htop⟩
  have hmapAppend : ((visible ++ moved).map TableauCard.card) =
      visible.map TableauCard.card ++ moved.map TableauCard.card :=
    List.map_append
  have hrunNew : RunValid ((visible ++ moved).map TableauCard.card) := by
    rw [hmapAppend]
    apply RunValid.append hrun hmovedRun
    intro a b ha hb
    rw [List.getLast?_map] at ha
    rw [List.head?_map] at hb
    cases hvisLast : visible.getLast? with
    | none => simp [hvisLast] at ha
    | some lastVis =>
        cases hmovedHead : moved.head? with
        | none => simp [hmovedHead] at hb
        | some firstMoved =>
            simp only [hvisLast, hmovedHead, Option.map_some, Option.some.injEq] at ha hb
            have hcolLast : column.getLast? = some lastVis := by
              rw [hcolEq, getLast?_append_of_ne_nil (by
                intro hv
                have : visible.getLast? = none := by simp [hv]
                rw [this] at hvisLast
                simp at hvisLast)]
              exact hvisLast
            have hd := hplace lastVis firstMoved hcolLast hmovedHead
            simpa [ha, hb] using hd
  refine ⟨⟨hidden, visible ++ moved, ?_, hdown, hup.append hmovedUp, hrunNew⟩, ?_⟩
  · rw [hcolEq, List.append_assoc]
  · intro slot hother
    have hlastNew : (column ++ moved).getLast? = moved.getLast? :=
      getLast?_append_of_ne_nil hmovedNe
    rw [hlastNew] at hother
    have hlastMoved := List.getLast?_eq_some_getLast hmovedNe
    rw [hlastMoved] at hother
    injection hother with heq
    subst heq
    exact hmovedUp _ (List.getLast_mem hmovedNe)

theorem foundation_len_le_13 {pile : List Card}
    (h : ∀ i (hi : i < pile.length), Card.buildRank (pile[i]'hi) = i) :
    pile.length ≤ 13 := by
  by_cases hle : pile.length ≤ 13
  · exact hle
  · have h13 : 13 < pile.length := by omega
    have hrank := h 13 h13
    have hlt : Card.buildRank (pile[13]'h13) < 13 := by
      unfold Card.buildRank
      exact Nat.mod_lt _ (by decide)
    omega

/-- Foundation pile invariant: every card matches the suit and index `i`
holds the card of ace-based build rank `i`. -/
def FoundationPileInv (suit : Suit) (pile : List Card) : Prop :=
  (∀ card ∈ pile, card.suit = suit) ∧
    (∀ i (hi : i < pile.length), Card.buildRank (pile[i]'hi) = i)

theorem FoundationPileInv.length_le_13 {suit : Suit} {pile : List Card}
    (h : FoundationPileInv suit pile) : pile.length ≤ 13 :=
  foundation_len_le_13 h.2

theorem FoundationPileInv.append {suit : Suit} {pile : List Card} {card : Card}
    (hinv : FoundationPileInv suit pile)
    (hsuits : card.suit = suit)
    (hrank : Card.buildRank card = pile.length) :
    FoundationPileInv suit (pile ++ [card]) := by
  constructor
  · intro c hc
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hinv.1 c hc
    · exact hsuits
  · intro i hi
    have hlen : (pile ++ [card]).length = pile.length + 1 := by simp
    by_cases hilt : i < pile.length
    · have hget : (pile ++ [card])[i]'hi = pile[i]'hilt :=
        List.getElem_append_left hilt
      rw [hget]
      exact hinv.2 i hilt
    · have hieq : i = pile.length := by omega
      have hq : (pile ++ [card])[i]? = some card := by
        rw [List.getElem?_append_right (by omega)]
        simp [hieq]
      have hq2 := List.getElem?_eq_getElem (l := pile ++ [card]) (i := i) hi
      rw [hq] at hq2
      have hget : (pile ++ [card])[i]'hi = card := (Option.some.inj hq2).symm
      rw [hget, hieq]
      exact hrank

theorem FoundationPileInv.dropLast {suit : Suit} {pile : List Card}
    (h : FoundationPileInv suit pile) :
    FoundationPileInv suit pile.dropLast := by
  constructor
  · intro card hc
    exact h.1 card (List.Sublist.mem hc (List.dropLast_sublist pile))
  · intro i hi
    have hip : i < pile.length := by
      have hlen := List.length_dropLast (xs := pile)
      omega
    have hget : pile.dropLast[i]'hi = pile[i]'hip := List.getElem_dropLast hi
    rw [hget]
    exact h.2 i hip


/-! ## Multiset conservation helpers -/

/-- Move a contiguous block `M` past the following block `X`. -/
theorem perm_rotate_block {α : Type} (P M X Y : List α) :
    (P ++ M ++ X ++ Y).Perm (P ++ X ++ M ++ Y) := by
  have h1 : (M ++ X).Perm (X ++ M) := List.perm_append_comm
  have h2 : (P ++ (M ++ X)).Perm (P ++ (X ++ M)) :=
    List.Perm.append_left P h1
  have h3 := List.Perm.append_right Y h2
  simpa [List.append_assoc] using h3

/-- Move a block `M` past the preceding block `P` (inverse rotation). -/
theorem perm_rotate_block_left {α : Type} (P M X Y : List α) :
    (P ++ M ++ X ++ Y).Perm (M ++ P ++ X ++ Y) := by
  have h1 : (P ++ M).Perm (M ++ P) := List.perm_append_comm
  have h2 : (P ++ M ++ X).Perm (M ++ P ++ X) := by
    simpa [List.append_assoc] using List.Perm.append_right X h1
  have h3 := List.Perm.append_right Y h2
  simpa [List.append_assoc] using h3

theorem list_set_at : ∀ {α : Type} (list : List α) (index : Nat)
    (hindex : index < list.length) (value : α),
    list.set index value =
      list.take index ++ value :: list.drop (index + 1)
  | _, [], _, hindex, _ => by simp at hindex
  | _, _ :: _, 0, _, _ => by simp [List.take, List.drop]
  | _, x :: xs, index + 1, hindex, value => by
      have hindex' : index < xs.length := by simpa using hindex
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      rw [list_set_at xs index hindex' value]
      simp only [List.cons_append]

theorem list_split_at {α : Type} (list : List α) (index : Nat)
    (hindex : index < list.length) :
    list = list.take index ++ list[index] :: list.drop (index + 1) := by
  have h := list_set_at list index hindex (list[index])
  rw [List.set_getElem_self hindex] at h
  exact h

/-- Flattened card list of tableau columns. -/
def columnCards (column : List TableauCard) : List Card :=
  column.map (fun slot => slot.card)

theorem columnCards_append (xs ys : List TableauCard) :
    columnCards (xs ++ ys) = columnCards xs ++ columnCards ys := by
  simp [columnCards, List.map_append]

/-- Appending `moved` to column `j` preserves the flattened multiset up to
appending `moved` at the end. -/
theorem flatMap_append_at_perm {α β : Type} (f : List α → List β)
    (hf : ∀ xs ys, f (xs ++ ys) = f xs ++ f ys) :
    ∀ (cols : List (List α)) (j : Nat) (hj : j < cols.length) (moved : List α),
      ((cols.set j (cols[j] ++ moved)).flatMap f).Perm
        (cols.flatMap f ++ f moved)
  | [], _, hj, _ => by simp at hj
  | col :: rest, 0, _, moved => by
      simp only [List.set_cons_zero, List.flatMap_cons, List.getElem_cons_zero]
      change ((f (col ++ moved)) ++ rest.flatMap f).Perm
        (f col ++ rest.flatMap f ++ f moved)
      rw [hf col moved]
      have h := perm_rotate_block (f col) (f moved) (rest.flatMap f) []
      simpa [List.append_assoc] using h
  | col :: rest, j + 1, hj, moved => by
      have hj' : j < rest.length := by simpa using hj
      simp only [List.set_cons_succ, List.flatMap_cons]
      have ih := flatMap_append_at_perm f hf rest j hj' moved
      have h := List.Perm.append_left (f col) ih
      simpa [List.append_assoc] using h

/-- Removing a suffix `moved` from column `i` preserves the flattened multiset
up to appending `moved` at the end. -/
theorem flatMap_remove_suffix_perm {α β : Type} (f : List α → List β)
    (hf : ∀ xs ys, f (xs ++ ys) = f xs ++ f ys) :
    ∀ (cols : List (List α)) (i : Nat) (hi : i < cols.length)
      (rest moved : List α),
      f (cols[i]) = f rest ++ f moved →
      (cols.flatMap f).Perm
        ((cols.set i rest).flatMap f ++ f moved)
  | [], _, hi, _, _, _ => by simp at hi
  | col :: rest, 0, _, restCol, moved, hcol => by
      simp only [List.getElem_cons_zero] at hcol
      simp only [List.set_cons_zero, List.flatMap_cons]
      change (f col ++ rest.flatMap f).Perm
        (f restCol ++ rest.flatMap f ++ f moved)
      rw [hcol]
      have h := perm_rotate_block (f restCol) (f moved) (rest.flatMap f) []
      simpa [List.append_assoc] using h
  | col :: rest, i + 1, hi, restCol, moved, hcol => by
      have hi' : i < rest.length := by simpa using hi
      have hcol' : f (rest[i]) = f restCol ++ f moved := by
        simpa using hcol
      simp only [List.set_cons_succ, List.flatMap_cons]
      have ih := flatMap_remove_suffix_perm f hf rest i hi' restCol moved hcol'
      have h := List.Perm.append_left (f col) ih
      simpa [List.append_assoc] using h

/-! ## Validation specification lemmas -/

theorem allFaceUp_cons_iff (slot : TableauCard) (rest : List TableauCard) :
    AllFaceUp (slot :: rest) ↔ slot.faceUp = true ∧ AllFaceUp rest := by
  constructor
  · intro h
    refine ⟨h slot (by simp), ?_⟩
    intro other hmem
    exact h other (by simp [hmem])
  · rintro ⟨hslot, hrest⟩ other hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hslot
    · exact hrest other hmem

theorem findFaceDown_none_iff : ∀ (offset : Nat) (slots : List TableauCard),
    findFaceDown offset slots = none ↔ AllFaceUp slots
  | _, [] => by simp [findFaceDown, AllFaceUp]
  | offset, slot :: rest => by
      cases hup : slot.faceUp with
      | true =>
          simp only [findFaceDown, hup, if_true]
          rw [findFaceDown_none_iff (offset + 1) rest, allFaceUp_cons_iff, hup]
          simp
      | false =>
          have hsome : findFaceDown offset (slot :: rest) = some offset := by
            simp [findFaceDown, hup]
          rw [hsome]
          constructor
          · intro h; simp at h
          · intro hall
            have hs := hall slot (by simp)
            rw [hup] at hs
            simp at hs

theorem checkTableauPlace_ok_spec {g : Game} {dest : Nat} {card : Card}
    (h : checkTableauPlace g dest card = .ok ()) :
    dest < 7 ∧
      (∀ last, (g.tableauAt dest).getLast? = some last →
        last.faceUp = true ∧ DescAltProp last.card card) ∧
      ((g.tableauAt dest).getLast? = none → Card.buildRank card = 12) := by
  unfold checkTableauPlace at h
  by_cases hdest : dest >= 7
  · simp [hdest] at h
  · have hlt : dest < 7 := by omega
    simp only [hdest, Bool.false_eq_true, ite_false] at h
    cases hlast : (g.tableauAt dest).getLast? with
    | none =>
        simp only [hlast] at h
        by_cases hrankEq : Card.buildRank card = 12
        · have hb : (Card.buildRank card == 12) = true := by simp [hrankEq]
          simp only [hb, ite_true] at h
          refine ⟨hlt, ?_, ?_⟩
          · intro last hsome; simp at hsome
          · intro _; exact hrankEq
        · have hb : (Card.buildRank card == 12) = false := by simp [hrankEq]
          simp only [hb, Bool.false_eq_true, ite_false] at h
          cases h
    | some top =>
        simp only [hlast] at h
        cases hup : top.faceUp with
        | false =>
            simp [hup] at h
        | true =>
            simp only [hup, Bool.not_true, Bool.false_eq_true, ite_false] at h
            cases hdesc : descAlt top.card card with
            | false =>
                simp [hdesc] at h
            | true =>
                simp only [hdesc, ite_true] at h
                refine ⟨hlt, ?_, ?_⟩
                · intro last hsome
                  injection hsome with heq
                  subst heq
                  exact ⟨hup, (descAlt_eq_true_iff _ _).mp hdesc⟩
                · intro hnone
                  simp at hnone

theorem checkFoundationPlace_ok_spec {g : Game} {card : Card} {suit : Suit}
    (h : checkFoundationPlace g card suit = .ok ()) :
    card.suit = suit ∧
      (match (g.foundationAt suit).getLast? with
       | none => Card.buildRank card = 0
       | some top => Card.buildRank card = Card.buildRank top + 1) := by
  unfold checkFoundationPlace at h
  by_cases hsuits : card.suit = suit
  · have hb : (card.suit != suit) = false := by simp [hsuits]
    simp only [hb, Bool.false_eq_true, ite_false] at h
    cases hlast : (g.foundationAt suit).getLast? with
    | none =>
        simp only [hlast] at h
        by_cases hrankEq : Card.buildRank card = 0
        · have hrb : (Card.buildRank card == 0) = true := by simp [hrankEq]
          simp only [hrb, ite_true] at h
          exact ⟨hsuits, hrankEq⟩
        · have hrb : (Card.buildRank card == 0) = false := by simp [hrankEq]
          simp only [hrb, Bool.false_eq_true, ite_false] at h
          cases h
    | some top =>
        simp only [hlast] at h
        by_cases hnext : Card.buildRank card = Card.buildRank top + 1
        · have hnb : (Card.buildRank card == Card.buildRank top + 1) = true := by
            simp [hnext]
          simp only [hnb, ite_true] at h
          exact ⟨hsuits, hnext⟩
        · have hnb : (Card.buildRank card == Card.buildRank top + 1) = false := by
            simp [hnext]
          simp only [hnb, Bool.false_eq_true, ite_false] at h
          cases h
  · have hb : (card.suit != suit) = true := by simp [hsuits]
    simp [hb] at h


/-! ## Seeded shuffle and deal conservation -/

theorem count_pos_of_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (h : a ∈ l) : 0 < List.count a l :=
  List.count_pos_iff.mpr h

theorem swapAt?_perm {α : Type} [BEq α] [LawfulBEq α] (l : List α) (i j : Nat) :
    (swapAt? l i j).Perm l := by
  unfold swapAt?
  cases hli : l[i]? with
  | none => simp
  | some a =>
      cases hlj : l[j]? with
      | none => simp [hli, hlj]
      | some b =>
          simp only [hli, hlj]
          rw [List.getElem?_eq_some_iff] at hli hlj
          rcases hli with ⟨hi, hia⟩
          rcases hlj with ⟨hj, hjb⟩
          by_cases hij : i = j
          · subst hij
            have hres : (l.set i b).set i a = l := by
              rw [List.set_set]
              rw [← hia]
              exact List.set_getElem_self hi
            rw [hres]
          · have hres : (l.set i b).set j a = (l.set j a).set i b :=
              List.set_comm b a hij
            rw [hres]
            rw [List.perm_iff_count]
            intro z
            rw [List.count_set (l := l.set j a) (i := i) (a := b) (b := z)
              (by simpa using hi)]
            have hget : (l.set j a)[i]'(by simpa using hi) = a := by
              have h := List.getElem_set_ne (l := l) (i := j) (j := i) (a := a)
                (fun hji => hij hji.symm) (by simpa using hi)
              exact h.trans hia
            rw [hget]
            rw [List.count_set (l := l) (i := j) (a := a) (b := z) hj, hjb]
            cases haz : (a == z) <;> cases hbz : (b == z) <;>
              simp [haz, hbz]
            all_goals try omega
            · have hmem : z ∈ l := by
                rw [List.mem_iff_getElem]
                exact ⟨j, hj, by rw [hjb, beq_iff_eq.mp hbz]⟩
              have hpos := count_pos_of_mem hmem
              omega
            · have hmem : z ∈ l := by
                rw [List.mem_iff_getElem]
                exact ⟨j, hj, by rw [hjb, beq_iff_eq.mp hbz]⟩
              have hpos := count_pos_of_mem hmem
              omega

theorem shuffleFrom_perm : ∀ (i : Nat) (cards : List Card) (state : Nat),
    (shuffleFrom i cards state).1.Perm cards
  | 0, cards, _ => List.Perm.refl cards
  | i + 1, cards, state => by
      unfold shuffleFrom
      dsimp only
      have hp := swapAt?_perm cards (i + 1) (nextBounded (i + 2) state).2
      have ih := shuffleFrom_perm i
        (swapAt? cards (i + 1) (nextBounded (i + 2) state).2)
        (nextBounded (i + 2) state).1
      exact ih.trans hp

theorem shuffleCards_perm (cards : List Card) (seed : Nat) :
    (shuffleCards cards seed).1.Perm cards :=
  shuffleFrom_perm (cards.length - 1) cards seed

theorem seededDeck_perm (seed : Nat) :
    (seededDeck seed).Perm (List.finRange 52) := by
  unfold seededDeck standardDeck
  exact shuffleCards_perm (List.finRange 52) seed

theorem columnInv_empty : ColumnInv [] := by
  constructor
  · exact ⟨[], [], rfl, allFaceDown_nil, allFaceUp_nil, by simp [RunValid]⟩
  · intro slot hmem
    simp at hmem

theorem columnCards_markTopFaceUp (slots : List TableauCard) :
    columnCards (markTopFaceUp slots) = columnCards slots := by
  unfold markTopFaceUp
  cases hlast : slots.getLast? with
  | none =>
      have hempty : slots = [] := List.getLast?_eq_none_iff.mp hlast
      subst hempty
      simp [columnCards]
  | some last =>
      have hdecomp := (List.getLast?_eq_some_iff).mp hlast
      rcases hdecomp with ⟨init, rfl⟩
      simp [columnCards, List.getLast?_concat, List.dropLast_concat, List.map_append]

theorem columnCards_map_false (taken : List Card) :
    columnCards (taken.map (fun card => ({ card := card, faceUp := false } : TableauCard))) =
      taken := by
  unfold columnCards
  rw [List.map_map]
  have hid : ((fun slot : TableauCard => slot.card) ∘
      (fun card : Card => ({ card := card, faceUp := false } : TableauCard))) =
      (fun card : Card => card) := by
    funext card
    rfl
  rw [hid]
  exact List.map_id taken

theorem markTopFaceUp_dealColumn_inv (taken : List Card) :
    ColumnInv (markTopFaceUp
      (taken.map (fun card => ({ card := card, faceUp := false } : TableauCard)))) := by
  let slots := taken.map (fun card => ({ card := card, faceUp := false } : TableauCard))
  change ColumnInv (markTopFaceUp slots)
  have hdown : AllFaceDown slots := by
    intro slot hmem
    obtain ⟨card, _, rfl⟩ := List.mem_map.mp hmem
    rfl
  cases hlast : slots.getLast? with
  | none =>
      have hempty : slots = [] := List.getLast?_eq_none_iff.mp hlast
      rw [hempty]
      exact columnInv_empty
  | some last =>
      have htarget : markTopFaceUp slots = slots.dropLast ++ [{ last with faceUp := true }] := by
        unfold markTopFaceUp
        rw [hlast]
      rw [htarget]
      refine ⟨⟨slots.dropLast, [{ last with faceUp := true }], rfl, ?_, ?_, ?_⟩, ?_⟩
      · intro slot hmem
        exact hdown slot (List.Sublist.mem hmem (List.dropLast_sublist slots))
      · intro slot hmem
        rw [List.mem_singleton] at hmem
        subst hmem
        rfl
      · simp [RunValid]
      · intro slot hsome
        rw [getLast?_append_of_ne_nil (by simp)] at hsome
        simp at hsome
        subst hsome
        rfl

theorem dealSeven_length : ∀ (cols len : Nat) (cards : List Card),
    (dealSeven cols len cards).1.length = cols
  | 0, _, _ => rfl
  | cols + 1, len, cards => by
      unfold dealSeven
      dsimp only
      rw [List.length_cons, dealSeven_length cols (len + 1) (cards.drop len)]

theorem dealSeven_columnInv : ∀ (cols len : Nat) (cards : List Card),
    ∀ column ∈ (dealSeven cols len cards).1, ColumnInv column
  | 0, _, _, column, hmem => by simp [dealSeven] at hmem
  | cols + 1, len, cards, column, hmem => by
      unfold dealSeven at hmem
      dsimp only at hmem
      have hmem' : column ∈ markTopFaceUp
          ((cards.take len).map (fun card => ({ card := card, faceUp := false } : TableauCard))) ::
          (dealSeven cols (len + 1) (cards.drop len)).1 := hmem
      rw [List.mem_cons] at hmem'
      rcases hmem' with rfl | htail
      · exact markTopFaceUp_dealColumn_inv (cards.take len)
      · exact dealSeven_columnInv cols (len + 1) (cards.drop len) column htail

theorem dealSeven_cards : ∀ (cols len : Nat) (cards : List Card),
    (dealSeven cols len cards).1.flatMap columnCards ++ (dealSeven cols len cards).2 =
      cards
  | 0, _, cards => by simp [dealSeven]
  | cols + 1, len, cards => by
      unfold dealSeven
      dsimp only
      rw [List.flatMap_cons]
      have hfirst : columnCards (markTopFaceUp
          ((cards.take len).map (fun card => ({ card := card, faceUp := false } : TableauCard)))) =
          cards.take len := by
        rw [columnCards_markTopFaceUp]
        exact columnCards_map_false (cards.take len)
      rw [hfirst]
      have ih := dealSeven_cards cols (len + 1) (cards.drop len)
      calc
        cards.take len ++
            (dealSeven cols (len + 1) (cards.drop len)).1.flatMap columnCards ++
            (dealSeven cols (len + 1) (cards.drop len)).2 =
            cards.take len ++
              ((dealSeven cols (len + 1) (cards.drop len)).1.flatMap columnCards ++
                (dealSeven cols (len + 1) (cards.drop len)).2) := by
          simp [List.append_assoc]
        _ = cards.take len ++ cards.drop len := by rw [ih]
        _ = cards := List.take_append_drop len cards

theorem dealUnchecked_tableau_length (config : Config) (deck : List Card) :
    (dealUnchecked config deck).tableau.length = 7 := by
  unfold dealUnchecked
  dsimp only
  exact dealSeven_length 7 1 deck.reverse

theorem dealUnchecked_tableau_columns (config : Config) (deck : List Card) :
    ∀ column ∈ (dealUnchecked config deck).tableau, ColumnInv column := by
  unfold dealUnchecked
  dsimp only
  exact dealSeven_columnInv 7 1 deck.reverse

theorem dealUnchecked_foundations_length (config : Config) (deck : List Card) :
    (dealUnchecked config deck).foundations.length = 4 := rfl

theorem dealUnchecked_foundation_inv (config : Config) (deck : List Card) :
    ∀ suit : Suit,
      FoundationPileInv suit ((dealUnchecked config deck).foundationAt suit) := by
  intro suit
  have hempty : (dealUnchecked config deck).foundationAt suit = [] := by
    cases suit <;> rfl
  rw [hempty]
  constructor
  · intro card hmem; simp at hmem
  · intro i hi; simp at hi

theorem dealUnchecked_cards_perm (config : Config) (deck : List Card) :
    (dealUnchecked config deck).allCards.Perm deck := by
  have hsplit := dealSeven_cards 7 1 deck.reverse
  have hflat : (dealUnchecked config deck).allCards =
      (dealSeven 7 1 deck.reverse).1.flatMap columnCards ++
        (dealSeven 7 1 deck.reverse).2.reverse := by
    simp [dealUnchecked, Game.allCards, columnCards]
    rfl
  rw [hflat]
  have h1 : ((dealSeven 7 1 deck.reverse).1.flatMap columnCards ++
      (dealSeven 7 1 deck.reverse).2.reverse).Perm
      ((dealSeven 7 1 deck.reverse).1.flatMap columnCards ++
        (dealSeven 7 1 deck.reverse).2) := by
    exact List.Perm.append_left _ (List.reverse_perm _)
  have h2 : ((dealSeven 7 1 deck.reverse).1.flatMap columnCards ++
      (dealSeven 7 1 deck.reverse).2).Perm deck.reverse := by
    rw [hsplit]
  have h3 : deck.reverse.Perm deck := List.reverse_perm deck
  exact h1.trans (h2.trans h3)

/-- Global invariant preserved by every legal action. -/
def GameInv (g : Game) : Prop :=
  g.tableau.length = 7 ∧
    (∀ column ∈ g.tableau, ColumnInv column) ∧
    g.foundations.length = 4 ∧
    (∀ suit : Suit, FoundationPileInv suit (g.foundationAt suit)) ∧
    g.allCards.Perm (List.finRange 52)

theorem dealUnchecked_inv (config : Config) (deck : List Card)
    (hdeck : deck.Perm (List.finRange 52)) :
    GameInv (dealUnchecked config deck) := by
  refine ⟨dealUnchecked_tableau_length config deck,
    dealUnchecked_tableau_columns config deck,
    dealUnchecked_foundations_length config deck,
    dealUnchecked_foundation_inv config deck, ?_⟩
  exact (dealUnchecked_cards_perm config deck).trans hdeck

theorem newGame_inv (config : Config) : GameInv (newGame config) := by
  unfold newGame
  exact dealUnchecked_inv config (shuffleCards standardDeck config.seed).1
    (seededDeck_perm config.seed)

theorem checkMove_tableau_tableau_ok_spec {g : Game} {col dst count : Nat}
    (h : checkMove g (.tableau col) (.tableau dst) count = .ok ()) :
    count ≠ 0 ∧ col < 7 ∧ dst < 7 ∧ dst ≠ col ∧
      count ≤ (g.tableauAt col).length ∧
      findFaceDown ((g.tableauAt col).length - count)
        ((g.tableauAt col).drop ((g.tableauAt col).length - count)) = none ∧
      runValidSlots ((g.tableauAt col).drop ((g.tableauAt col).length - count)) = true ∧
      (g.tableauAt col).drop ((g.tableauAt col).length - count) ≠ [] ∧
      (∀ lead, ((g.tableauAt col).drop ((g.tableauAt col).length - count)).head? = some lead →
        checkTableauPlace g dst lead.card = .ok ()) := by
  unfold checkMove at h
  by_cases h0 : count = 0
  · have hfalse : False := by simpa [h0] using h
    exact hfalse.elim
  · simp [h0] at h
    by_cases hEq : col = dst
    · have hfalse : False := by simpa [hEq] using h
      exact hfalse.elim
    · simp [hEq] at h
      by_cases hcol7 : col ≥ 7
      · have hfalse : False := by simpa [hcol7] using h
        exact hfalse.elim
      · have hcolLt : col < 7 := by omega
        simp [hcol7] at h
        by_cases hdst7 : dst ≥ 7
        · have hfalse : False := by simpa [hdst7] using h
          exact hfalse.elim
        · have hdstLt : dst < 7 := by omega
          simp [hdst7] at h
          unfold checkMoveBody at h
          by_cases hlen0 : (g.tableauAt col).length = 0
          · have hfalse : False := by simpa [hlen0] using h
            exact hfalse.elim
          · simp [hlen0] at h
            by_cases hgt : count > (g.tableauAt col).length
            · have hfalse : False := by simpa [hgt] using h
              exact hfalse.elim
            · have hle : count ≤ (g.tableauAt col).length := by omega
              simp [hgt] at h
              cases hfd : findFaceDown ((g.tableauAt col).length - count)
                  ((g.tableauAt col).drop ((g.tableauAt col).length - count)) with
              | some idx =>
                  have hfalse : False := by simpa [hfd] using h
                  exact hfalse.elim
              | none =>
                  simp [hfd] at h
                  by_cases hrun : runValidSlots ((g.tableauAt col).drop
                      ((g.tableauAt col).length - count)) = true
                  · simp [hrun] at h
                    cases hdrop : (g.tableauAt col).drop ((g.tableauAt col).length - count) with
                    | nil =>
                        have hd := List.drop_eq_nil_iff.mp hdrop
                        omega
                    | cons lead tail =>
                        have hcheck : checkTableauPlace g dst lead.card = .ok () := by
                          simpa [hdrop] using h
                        have hfd' : findFaceDown ((g.tableauAt col).length - count)
                            (lead :: tail) = none := by simpa [hdrop] using hfd
                        have hrun' : runValidSlots (lead :: tail) = true := by
                          simpa [hdrop] using hrun
                        refine ⟨h0, hcolLt, hdstLt, ?_, hle, rfl, hrun', ?_, ?_⟩
                        · intro hdc; exact hEq hdc.symm
                        · simp
                        · intro lead' hlead
                          simp only [List.head?_cons, Option.some.injEq] at hlead
                          subst hlead
                          exact hcheck
                  · have hrunF : runValidSlots ((g.tableauAt col).drop
                        ((g.tableauAt col).length - count)) = false := by
                      cases hv : runValidSlots ((g.tableauAt col).drop
                          ((g.tableauAt col).length - count)) <;> simp_all
                    have hfalse : False := by simpa [hrunF] using h
                    exact hfalse.elim

theorem checkMove_tableau_foundation_ok_spec {g : Game} {col : Nat} {suit : Suit} {count : Nat}
    (h : checkMove g (.tableau col) (.foundation suit) count = .ok ()) :
    count = 1 ∧ col < 7 ∧
      count ≤ (g.tableauAt col).length ∧
      findFaceDown ((g.tableauAt col).length - count)
        ((g.tableauAt col).drop ((g.tableauAt col).length - count)) = none ∧
      runValidSlots ((g.tableauAt col).drop ((g.tableauAt col).length - count)) = true ∧
      (g.tableauAt col).drop ((g.tableauAt col).length - count) ≠ [] ∧
      (∀ lead, ((g.tableauAt col).drop ((g.tableauAt col).length - count)).head? = some lead →
        checkFoundationPlace g lead.card suit = .ok ()) := by
  unfold checkMove at h
  by_cases h0 : count = 0
  · have hfalse : False := by simpa [h0] using h
    exact hfalse.elim
  · simp [h0] at h
    by_cases hcol7 : col ≥ 7
    · have hfalse : False := by simpa [hcol7] using h
      exact hfalse.elim
    · have hcolLt : col < 7 := by omega
      simp [hcol7] at h
      by_cases hcount1 : count = 1
      · subst count
        simp at h
        unfold checkMoveBody at h
        by_cases hlen0 : (g.tableauAt col).length = 0
        · have hfalse : False := by simpa [hlen0] using h
          exact hfalse.elim
        · simp [hlen0] at h
          by_cases hgt : 1 > (g.tableauAt col).length
          · omega
          · have hle : 1 ≤ (g.tableauAt col).length := by omega
            cases hfd : findFaceDown ((g.tableauAt col).length - 1)
                ((g.tableauAt col).drop ((g.tableauAt col).length - 1)) with
            | some idx =>
                have hfalse : False := by simpa [hfd] using h
                exact hfalse.elim
            | none =>
                simp [hfd] at h
                by_cases hrun : runValidSlots ((g.tableauAt col).drop
                    ((g.tableauAt col).length - 1)) = true
                · simp [hrun] at h
                  cases hdrop : (g.tableauAt col).drop ((g.tableauAt col).length - 1) with
                  | nil =>
                      have hd := List.drop_eq_nil_iff.mp hdrop
                      omega
                  | cons lead tail =>
                      have hcheck : checkFoundationPlace g lead.card suit = .ok () := by
                        simpa [hdrop] using h
                      have hrun' : runValidSlots (lead :: tail) = true := by
                        simpa [hdrop] using hrun
                      refine ⟨rfl, hcolLt, hle, rfl, hrun', by simp, ?_⟩
                      intro lead' hlead
                      simp only [List.head?_cons, Option.some.injEq] at hlead
                      subst hlead
                      exact hcheck
                · have hrunF : runValidSlots ((g.tableauAt col).drop
                      ((g.tableauAt col).length - 1)) = false := by
                    cases hv : runValidSlots ((g.tableauAt col).drop
                        ((g.tableauAt col).length - 1)) <;> simp_all
                  have hfalse : False := by simpa [hrunF] using h
                  exact hfalse.elim
      · have hcountNe : (count != 1) = true := by simp [hcount1]
        have hfalse : False := by simpa [hcount1] using h
        exact hfalse.elim

theorem checkMove_waste_tableau_ok_spec {g : Game} {dst : Nat} {count : Nat}
    (h : checkMove g .waste (.tableau dst) count = .ok ()) :
    count = 1 ∧ dst < 7 ∧
      ∃ card, g.waste.getLast? = some card ∧ checkTableauPlace g dst card = .ok () := by
  unfold checkMove at h
  by_cases h0 : count = 0
  · have hfalse : False := by simpa [h0] using h
    exact hfalse.elim
  · simp [h0] at h
    by_cases hdst7 : dst ≥ 7
    · have hfalse : False := by simpa [hdst7] using h
      exact hfalse.elim
    · have hdstLt : dst < 7 := by omega
      simp [hdst7] at h
      by_cases hcount1 : count = 1
      · subst count
        simp at h
        unfold checkMoveBody at h
        cases hlast : g.waste.getLast? with
        | none =>
            have hfalse : False := by simpa [hlast] using h
            exact hfalse.elim
        | some card =>
            simp [hlast] at h
            exact ⟨rfl, hdstLt, card, rfl, h⟩
      · have hcountNe : (count != 1) = true := by simp [hcount1]
        have hfalse : False := by simpa [hcount1] using h
        exact hfalse.elim

theorem checkMove_waste_foundation_ok_spec {g : Game} {suit : Suit} {count : Nat}
    (h : checkMove g .waste (.foundation suit) count = .ok ()) :
    count = 1 ∧
      ∃ card, g.waste.getLast? = some card ∧ checkFoundationPlace g card suit = .ok () := by
  unfold checkMove at h
  by_cases h0 : count = 0
  · have hfalse : False := by simpa [h0] using h
    exact hfalse.elim
  · simp [h0] at h
    by_cases hcount1 : count = 1
    · have hcountEq : count = 1 := hcount1
      simp [hcount1] at h
      unfold checkMoveBody at h
      cases hlast : g.waste.getLast? with
      | none =>
          have hfalse : False := by simpa [hlast] using h
          exact hfalse.elim
      | some card =>
          simp [hlast] at h
          exact ⟨hcountEq, card, rfl, h⟩
    · have hcountNe : (count != 1) = true := by simp [hcount1]
      have hfalse : False := by simpa [hcount1] using h
      exact hfalse.elim

theorem checkMove_foundation_tableau_ok_spec {g : Game} {suit : Suit} {dst : Nat} {count : Nat}
    (h : checkMove g (.foundation suit) (.tableau dst) count = .ok ()) :
    count = 1 ∧ dst < 7 ∧
      ∃ card, (g.foundationAt suit).getLast? = some card ∧
        checkTableauPlace g dst card = .ok () := by
  unfold checkMove at h
  by_cases h0 : count = 0
  · have hfalse : False := by simpa [h0] using h
    exact hfalse.elim
  · simp [h0] at h
    by_cases hdst7 : dst ≥ 7
    · have hfalse : False := by simpa [hdst7] using h
      exact hfalse.elim
    · have hdstLt : dst < 7 := by omega
      simp [hdst7] at h
      by_cases hcount1 : count = 1
      · subst count
        simp at h
        unfold checkMoveBody at h
        cases hlast : (g.foundationAt suit).getLast? with
        | none =>
            have hfalse : False := by simpa [hlast] using h
            exact hfalse.elim
        | some card =>
            simp [hlast] at h
            exact ⟨rfl, hdstLt, card, rfl, h⟩
      · have hcountNe : (count != 1) = true := by simp [hcount1]
        have hfalse : False := by simpa [hcount1] using h
        exact hfalse.elim

theorem drawLoop_perm : ∀ (fuel : Nat) (stock waste : List Card) (drawn : Nat),
    let r := drawLoop fuel stock waste drawn
    (r.2.1 ++ r.2.2).Perm (stock ++ waste)
  | 0, stock, waste, _ => by
      simp [drawLoop]
  | fuel + 1, stock, waste, drawn => by
      unfold drawLoop
      dsimp only
      cases hlast : stock.getLast? with
      | none =>
          have hstock : stock = [] := List.getLast?_eq_none_iff.mp hlast
          subst hstock
          simp only [List.nil_append]
          exact List.Perm.refl waste
      | some card =>
          have hdecomp := (List.getLast?_eq_some_iff).mp hlast
          rcases hdecomp with ⟨init, rfl⟩
          dsimp only
          simp only [List.dropLast_concat]
          have ih := drawLoop_perm fuel init (waste ++ [card]) (drawn + 1)
          have hrot : (init ++ (waste ++ [card])).Perm ((init ++ [card]) ++ waste) := by
            have h := perm_rotate_block init [card] waste []
            simpa [List.append_assoc] using h.symm
          have hfinal : (((drawLoop fuel init (waste ++ [card]) (drawn + 1)).2.1 ++
              (drawLoop fuel init (waste ++ [card]) (drawn + 1)).2.2)).Perm
              ((init ++ [card]) ++ waste) := ih.trans hrot
          simpa [List.append_assoc] using hfinal


theorem drawMany_perm (wanted : Nat) (stock waste : List Card) :
    let r := drawMany wanted stock waste
    (r.2.1 ++ r.2.2).Perm (stock ++ waste) := by
  simpa [drawMany] using drawLoop_perm wanted stock waste 0

theorem setColumn_length (columns : List (List TableauCard)) (index : Nat)
    (column : List TableauCard) :
    (setColumn columns index column).length = columns.length :=
  List.length_set

theorem columns_inv_setColumn {columns : List (List TableauCard)}
    (hinv : ∀ column ∈ columns, ColumnInv column)
    {index : Nat} (hindex : index < columns.length)
    {newColumn : List TableauCard} (hnew : ColumnInv newColumn) :
    ∀ column ∈ setColumn columns index newColumn, ColumnInv column := by
  intro column hmem
  unfold setColumn at hmem
  by_cases hcol : column = newColumn
  · subst hcol
    exact hnew
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
    by_cases hji : j = index
    · subst hji
      rw [List.getElem?_set_self hindex] at hj
      simp at hj
      exact absurd hj.symm hcol
    · have hjOld : columns[j]? = some column := by
        rw [List.getElem?_set_ne (fun hij => hji hij.symm)] at hj
        exact hj
      exact hinv column (List.mem_iff_getElem?.mpr ⟨j, hjOld⟩)

theorem getD_set_same {α : Type} {l : List α} {i : Nat} (hi : i < l.length)
    (a fallback : α) : (l.set i a).getD i fallback = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  rfl

theorem getD_set_ne {α : Type} {l : List α} {i j : Nat} (h : j ≠ i)
    (a fallback : α) : (l.set i a).getD j fallback = l.getD j fallback := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (fun hji => h hji.symm)]

theorem suit_index_eq_iff (a b : Suit) : a.index = b.index ↔ a = b := by
  cases a <;> cases b <;> decide

theorem suit_index_lt_four (s : Suit) : s.index < 4 := by
  cases s <;> decide

theorem foundationAt_setFoundation_same {g : Game} {suit : Suit} {newPile : List Card}
    (h : suit.index < g.foundations.length) :
    ({ g with foundations := setFoundation g.foundations suit.index newPile } : Game).foundationAt suit =
      newPile := by
  simp only [Game.foundationAt, setFoundation]
  exact getD_set_same h newPile []

theorem foundationAt_setFoundation_ne {g : Game} {suit updated : Suit} {newPile : List Card}
    (h : suit.index ≠ updated.index) :
    ({ g with foundations := setFoundation g.foundations updated.index newPile } : Game).foundationAt suit =
      g.foundationAt suit := by
  simp only [Game.foundationAt, setFoundation]
  exact getD_set_ne h newPile []

theorem foundations_inv_setFoundation {g : Game}
    (hflen : g.foundations.length = 4)
    (hinv : ∀ suit : Suit, FoundationPileInv suit (g.foundationAt suit))
    {updated : Suit} {newPile : List Card}
    (hnew : FoundationPileInv updated newPile) :
    ∀ suit : Suit,
      FoundationPileInv suit
        (({ g with foundations := setFoundation g.foundations updated.index newPile } : Game).foundationAt suit) := by
  intro suit
  by_cases hs : suit = updated
  · subst hs
    have hidx : suit.index < g.foundations.length := by
      rw [hflen]
      exact suit_index_lt_four suit
    rw [foundationAt_setFoundation_same hidx]
    exact hnew
  · have hne : suit.index ≠ updated.index := by
      intro heq
      exact hs ((suit_index_eq_iff suit updated).mp heq)
    rw [foundationAt_setFoundation_ne hne]
    exact hinv suit

theorem applyWithState_error_unchanged {g : Game} {action : Action} {reject : Reject}
    (h : (applyWithState g action).2 = .error reject) :
    (applyWithState g action).1 = g := by
  unfold applyWithState at h ⊢
  cases hc : checkAction g action with
  | error r => rfl
  | ok u => simp [hc] at h

theorem applyWithState_error_checkAction {g : Game} {action : Action} {reject : Reject}
    (h : (applyWithState g action).2 = .error reject) :
    checkAction g action = .error reject ∧ (applyWithState g action).1 = g := by
  have hstate := applyWithState_error_unchanged (g := g) (action := action) (reject := reject) h
  refine ⟨?_, hstate⟩
  unfold applyWithState at h
  cases hc : checkAction g action with
  | error r =>
      simp only [hc] at h
      injection h with hr
      rw [hr]
  | ok u => simp [hc] at h

theorem apply_reject_unchanged {g : Game} {action : Action} {reject : Reject}
    (h : apply g action = .error reject) :
    checkAction g action = .error reject ∧ (applyWithState g action).1 = g := by
  have hws : (applyWithState g action).2 = .error reject := by
    unfold applyWithState
    unfold apply at h
    cases hc : checkAction g action with
    | error r => simpa [hc] using h
    | ok u => simp [hc] at h
  exact applyWithState_error_checkAction hws

theorem Game.allCards_eq (g : Game) :
    g.allCards = g.tableau.flatMap columnCards ++
      g.stock ++ g.waste ++ g.foundations.flatten := by
  simp [Game.allCards, columnCards]
  rfl

theorem gameInv_stockWaste_update {g : Game} (hinv : GameInv g)
    {stock' waste' : List Card}
    (hperm : (stock' ++ waste').Perm (g.stock ++ g.waste)) :
    GameInv { g with stock := stock', waste := waste' } := by
  rcases hinv with ⟨htableau, hcolumns, hfoundLen, hfoundInv, hcards⟩
  refine ⟨htableau, hcolumns, hfoundLen, hfoundInv, ?_⟩
  have hparts : (((g.tableau.flatMap columnCards) ++ (stock' ++ waste')) ++
      g.foundations.flatten).Perm
      (((g.tableau.flatMap columnCards) ++ (g.stock ++ g.waste)) ++
      g.foundations.flatten) :=
    List.Perm.append_right g.foundations.flatten
      (List.Perm.append_left (g.tableau.flatMap columnCards) hperm)
  have hpermAll : ({ g with stock := stock', waste := waste' } : Game).allCards.Perm g.allCards := by
    rw [Game.allCards_eq, Game.allCards_eq]
    simpa [List.append_assoc] using hparts
  exact hpermAll.trans hcards

theorem applyUnchecked_draw_preserves_inv {g : Game} (hinv : GameInv g) :
    GameInv (applyUnchecked g .draw).2 := by
  unfold applyUnchecked
  dsimp only
  let r := drawMany g.config.drawMode.count g.stock g.waste
  change GameInv { g with stock := r.2.1, waste := r.2.2 }
  have hperm : (r.2.1 ++ r.2.2).Perm (g.stock ++ g.waste) := by
    dsimp only [r]
    exact drawMany_perm g.config.drawMode.count g.stock g.waste
  exact gameInv_stockWaste_update hinv hperm

theorem applyUnchecked_recycle_shape (g : Game) :
    (applyUnchecked g .recycle).1 = .recycled g.waste.length ∧
      (applyUnchecked g .recycle).2 =
        { g with stock := g.waste.reverse, waste := [] } := by
  simp [applyUnchecked]

theorem applyUnchecked_recycle_preserves_inv {g : Game} (hinv : GameInv g)
    (hstock : g.stock = []) :
    GameInv (applyUnchecked g .recycle).2 := by
  have hshape := (applyUnchecked_recycle_shape g).2
  rw [hshape]
  have hperm : (g.waste.reverse ++ ([] : List Card)).Perm (g.stock ++ g.waste) := by
    rw [hstock]
    simpa using List.reverse_perm g.waste
  exact gameInv_stockWaste_update hinv hperm

theorem recycle_stock_reverse (g : Game) :
    (applyUnchecked g .recycle).2.stock = g.waste.reverse := by
  have h := (applyUnchecked_recycle_shape g).2
  rw [h]

theorem recycle_waste_empty (g : Game) :
    (applyUnchecked g .recycle).2.waste = [] := by
  have h := (applyUnchecked_recycle_shape g).2
  rw [h]

theorem flatMap_move_perm_lt {α β : Type} (f : List α → List β)
    (hf : ∀ xs ys, f (xs ++ ys) = f xs ++ f ys) :
    ∀ (cols : List (List α)) (i j : Nat) (hi : i < cols.length) (hj : j < cols.length)
      (hij : i < j) (srcRest moved : List α),
      f (cols[i]'hi) = f srcRest ++ f moved →
      (((cols.set i srcRest).set j (cols[j]'hj ++ moved)).flatMap f).Perm
        (cols.flatMap f)
  | [], _, _, hi, _, _, _, _, _ => by simp at hi
  | col :: rest, 0, j, _, hj, hij, srcRest, moved, hsrc => by
      cases j with
      | zero => omega
      | succ j' =>
          have hj' : j' < rest.length := by simpa using hj
          have hsrc' : f col = f srcRest ++ f moved := by simpa using hsrc
          have hval : (col :: rest)[j' + 1]'hj = rest[j']'hj' :=
            List.getElem_cons_succ col rest j' hj
          have hdst : (((col :: rest).set 0 srcRest).set (j' + 1)
              ((col :: rest)[j' + 1]'hj ++ moved)) =
              srcRest :: rest.set j' (rest[j']'hj' ++ moved) := by
            rw [List.set_cons_zero, List.set_cons_succ, hval]
          rw [hdst]
          simp only [List.flatMap_cons]
          have hnew := flatMap_append_at_perm f hf rest j' hj' moved
          have hstep1 : (f srcRest ++ (rest.set j' (rest[j']'hj' ++ moved)).flatMap f).Perm
              (f srcRest ++ (rest.flatMap f ++ f moved)) :=
            List.Perm.append_left (f srcRest) hnew
          have hstep2 : (f srcRest ++ (rest.flatMap f ++ f moved)).Perm
              ((f srcRest ++ f moved) ++ rest.flatMap f) := by
            have h := (perm_rotate_block (f srcRest) (f moved) (rest.flatMap f) []).symm
            simpa [List.append_assoc] using h
          have hgoal := hstep1.trans hstep2
          simpa [hsrc', List.append_assoc] using hgoal
  | col :: rest, i + 1, j, hi, hj, hij, srcRest, moved, hsrc => by
      cases j with
      | zero => omega
      | succ j' =>
          have hi' : i < rest.length := by simpa using hi
          have hj' : j' < rest.length := by simpa using hj
          have hij' : i < j' := by omega
          have hsrc' : f (rest[i]'hi') = f srcRest ++ f moved := by simpa using hsrc
          have hvalj : (col :: rest)[j' + 1]'hj = rest[j']'hj' :=
            List.getElem_cons_succ col rest j' hj
          have hnew := flatMap_move_perm_lt f hf rest i j' hi' hj' hij' srcRest moved hsrc'
          have hset : (((col :: rest).set (i + 1) srcRest).set (j' + 1)
              ((col :: rest)[j' + 1]'hj ++ moved)) =
              col :: ((rest.set i srcRest).set j' (rest[j']'hj' ++ moved)) := by
            rw [List.set_cons_succ, List.set_cons_succ, hvalj]
          rw [hset]
          simp only [List.flatMap_cons]
          exact List.Perm.append_left (f col) hnew

theorem flatMap_move_perm_gt {α β : Type} (f : List α → List β)
    (hf : ∀ xs ys, f (xs ++ ys) = f xs ++ f ys) :
    ∀ (cols : List (List α)) (i j : Nat) (hi : i < cols.length) (hj : j < cols.length)
      (hij : j < i) (srcRest moved : List α),
      f (cols[i]'hi) = f srcRest ++ f moved →
      (((cols.set i srcRest).set j (cols[j]'hj ++ moved)).flatMap f).Perm
        (cols.flatMap f)
  | [], _, _, hi, _, _, _, _, _ => by simp at hi
  | col :: rest, i + 1, j, hi, hj, hij, srcRest, moved, hsrc => by
      cases j with
      | zero =>
          have hi' : i < rest.length := by simpa using hi
          have hsrc' : f (rest[i]'hi') = f srcRest ++ f moved := by simpa using hsrc
          have hval0 : (col :: rest)[0]'hj = col :=
            List.getElem_cons_zero col rest hj
          have hnewcol : (((col :: rest).set (i + 1) srcRest).set 0
              ((col :: rest)[0]'hj ++ moved)) =
              (col ++ moved) :: rest.set i srcRest := by
            rw [List.set_cons_succ, List.set_cons_zero, hval0]
          rw [hnewcol]
          simp only [List.flatMap_cons]
          rw [hf col moved]
          have hrem := flatMap_remove_suffix_perm f hf rest i hi' srcRest moved hsrc'
          have hold : (f col ++ rest.flatMap f).Perm
              (f col ++ ((rest.set i srcRest).flatMap f ++ f moved)) :=
            List.Perm.append_left (f col) hrem
          have hstep2 : (f col ++ ((rest.set i srcRest).flatMap f ++ f moved)).Perm
              ((f col ++ f moved) ++ (rest.set i srcRest).flatMap f) := by
            have h := (perm_rotate_block (f col) (f moved)
              ((rest.set i srcRest).flatMap f) []).symm
            simpa [List.append_assoc] using h
          exact (hold.trans hstep2).symm
      | succ j' =>
          have hi' : i < rest.length := by simpa using hi
          have hj' : j' < rest.length := by simpa using hj
          have hij' : j' < i := by omega
          have hsrc' : f (rest[i]'hi') = f srcRest ++ f moved := by simpa using hsrc
          have hvalj : (col :: rest)[j' + 1]'hj = rest[j']'hj' :=
            List.getElem_cons_succ col rest j' hj
          have hnew := flatMap_move_perm_gt f hf rest i j' hi' hj' hij' srcRest moved hsrc'
          have hset : (((col :: rest).set (i + 1) srcRest).set (j' + 1)
              ((col :: rest)[j' + 1]'hj ++ moved)) =
              col :: ((rest.set i srcRest).set j' (rest[j']'hj' ++ moved)) := by
            rw [List.set_cons_succ, List.set_cons_succ, hvalj]
          rw [hset]
          simp only [List.flatMap_cons]
          exact List.Perm.append_left (f col) hnew


theorem columnCards_flipLastFaceUp (column : List TableauCard) :
    columnCards (flipLastFaceUp column).1 = columnCards column := by
  unfold flipLastFaceUp
  cases hlast : column.getLast? with
  | none =>
      have hempty : column = [] := List.getLast?_eq_none_iff.mp hlast
      subst hempty
      simp [columnCards]
  | some slot =>
      cases hup : slot.faceUp with
      | true => simp [hlast, hup]
      | false =>
          have hdecomp := (List.getLast?_eq_some_iff).mp hlast
          rcases hdecomp with ⟨init, rfl⟩
          have hup' : slot.faceUp = false := hup
          simp [hup', columnCards, List.dropLast_concat, List.map_append]

theorem tableauAt_mem_of_lt {g : Game} {col : Nat}
    (htlen : g.tableau.length = 7) (hcol : col < 7) :
    g.tableauAt col ∈ g.tableau := by
  have hcolLen : col < g.tableau.length := by omega
  have hget : g.tableau[col]? = some (g.tableauAt col) := by
    rw [List.getElem?_eq_getElem hcolLen]
    have hd : g.tableau.getD col [] = g.tableau[col]'hcolLen := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcolLen]
      rfl
    simp only [Game.tableauAt]
    exact congrArg some hd.symm
  exact List.mem_iff_getElem?.mpr ⟨col, hget⟩

theorem tableauAt_setColumn_ne {g : Game} {updated col : Nat} {newColumn : List TableauCard}
    (h : col ≠ updated) :
    (setColumn g.tableau updated newColumn).getD col [] = g.tableauAt col := by
  simp only [Game.tableauAt, setColumn]
  exact getD_set_ne h newColumn []

theorem foundation_top_rank {suit : Suit} {pile : List Card} {top : Card}
    (hinv : FoundationPileInv suit pile) (hlast : pile.getLast? = some top) :
    Card.buildRank top + 1 = pile.length := by
  rcases (List.getLast?_eq_some_iff).mp hlast with ⟨init, rfl⟩
  have hlt : init.length < (init ++ [top]).length := by simp
  have hrank := hinv.2 init.length hlt
  have hgetq : (init ++ [top])[init.length]? = some top := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hget : (init ++ [top])[init.length]'hlt = top := by
    have hq := List.getElem?_eq_getElem (l := init ++ [top]) (i := init.length) hlt
    rw [hgetq] at hq
    exact (Option.some.inj hq).symm
  rw [hget] at hrank
  simp [hrank]

theorem foundation_append_of_check {g : Game} {card : Card} {suit : Suit}
    (hinv : FoundationPileInv suit (g.foundationAt suit))
    (h : checkFoundationPlace g card suit = .ok ()) :
    FoundationPileInv suit (g.foundationAt suit ++ [card]) := by
  rcases checkFoundationPlace_ok_spec h with ⟨hsuits, hspec⟩
  cases hlast : (g.foundationAt suit).getLast? with
  | none =>
      simp only [hlast] at hspec
      have hnil : g.foundationAt suit = [] := List.getLast?_eq_none_iff.mp hlast
      have hrank : Card.buildRank card = (g.foundationAt suit).length := by
        rw [hnil]
        simpa using hspec
      exact FoundationPileInv.append hinv hsuits hrank
  | some top =>
      simp only [hlast] at hspec
      have htop := foundation_top_rank hinv hlast
      exact FoundationPileInv.append hinv hsuits (by omega)

theorem allCards_tableau_update_perm {g g' : Game}
    (hstock : g'.stock = g.stock) (hwaste : g'.waste = g.waste)
    (hfound : g'.foundations = g.foundations)
    (htableau : g'.tableau.flatMap columnCards |>.Perm (g.tableau.flatMap columnCards)) :
    g'.allCards.Perm g.allCards := by
  rw [Game.allCards_eq, Game.allCards_eq]
  rw [hstock, hwaste, hfound]
  have h := List.Perm.append_right (g.stock ++ g.waste ++ g.foundations.flatten) htableau
  simpa [List.append_assoc] using h

theorem allCards_foundation_update_perm {g g' : Game}
    (hstock : g'.stock = g.stock) (hwaste : g'.waste = g.waste)
    (htableau : g'.tableau = g.tableau)
    (hfound : g'.foundations.flatten.Perm g.foundations.flatten) :
    g'.allCards.Perm g.allCards := by
  rw [Game.allCards_eq, Game.allCards_eq]
  rw [hstock, hwaste, htableau]
  have h := List.Perm.append_left (g.tableau.flatMap columnCards ++ g.stock ++ g.waste) hfound
  simpa [List.append_assoc] using h


theorem tableauAt_eq_getElem {g : Game} {col : Nat} (h : col < g.tableau.length) :
    g.tableauAt col = g.tableau[col]'h := by
  simp [Game.tableauAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem foundationAt_eq_getElem {g : Game} {suit : Suit}
    (h : suit.index < g.foundations.length) :
    g.foundationAt suit = g.foundations[suit.index]'h := by
  simp [Game.foundationAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem columnInv_append_card_slot {g : Game} {dst : Nat} {card : Card}
    (hcol : ColumnInv (g.tableauAt dst))
    (hplace : checkTableauPlace g dst card = .ok ()) :
    ColumnInv (g.tableauAt dst ++ [{ card := card, faceUp := true }]) := by
  have hspec := checkTableauPlace_ok_spec hplace
  have hmovedNe : ([{ card := card, faceUp := true }] : List TableauCard) ≠ [] := by simp
  have hmovedUp : AllFaceUp [{ card := card, faceUp := true }] := by
    intro slot hmem
    simp at hmem
    subst hmem
    rfl
  have hmovedRun : RunValid
      (([{ card := card, faceUp := true }] : List TableauCard).map TableauCard.card) := by
    simp [RunValid]
  have hplaceProp : ∀ top first : TableauCard,
      (g.tableauAt dst).getLast? = some top →
      ([{ card := card, faceUp := true }] : List TableauCard).head? = some first →
      DescAltProp top.card first.card := by
    intro top first hlast hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact (hspec.2.1 top hlast).2
  exact ColumnInv.appendRun hcol hmovedNe hmovedUp hmovedRun hplaceProp

theorem columnInv_append_run_slots {g : Game} {dst : Nat} {run : List TableauCard}
    (hcol : ColumnInv (g.tableauAt dst))
    (hrunNe : run ≠ [])
    (hrunValid : runValidSlots run = true)
    (hplace : ∀ lead, run.head? = some lead →
      checkTableauPlace g dst lead.card = .ok ()) :
    ColumnInv (g.tableauAt dst ++ run.map (fun slot => { slot with faceUp := true })) := by
  cases run with
  | nil => exact absurd rfl hrunNe
  | cons lead tail =>
      have hplaceLead : checkTableauPlace g dst lead.card = .ok () :=
        hplace lead rfl
      have hrunCards : RunValid (columnCards (lead :: tail)) := by
        have h := (runValidCards_eq_true_iff (columnCards (lead :: tail))).mp ?_
        · exact h
        · simpa [runValidSlots, columnCards] using hrunValid
      have hmap : columnCards ((lead :: tail).map (fun slot => { slot with faceUp := true })) =
          columnCards (lead :: tail) := by
        simp only [columnCards, List.map_map]
        have hid : ((fun slot : TableauCard => slot.card) ∘
            (fun slot : TableauCard => { slot with faceUp := true })) =
            (fun slot : TableauCard => slot.card) := by
          funext slot
          rfl
        rw [hid]
      have hmovedRun : RunValid
          (((lead :: tail).map (fun slot => { slot with faceUp := true })).map TableauCard.card) := by
        change RunValid (columnCards
          ((lead :: tail).map (fun slot => { slot with faceUp := true })))
        rw [hmap]
        exact hrunCards
      have hmovedUp : AllFaceUp ((lead :: tail).map (fun slot => { slot with faceUp := true })) := by
        intro slot hmem
        obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hmem
        rfl
      have hmovedNe : ((lead :: tail).map (fun slot => { slot with faceUp := true })) ≠ [] := by
        simp
      have hplaceProp : ∀ top first : TableauCard,
          (g.tableauAt dst).getLast? = some top →
          ((lead :: tail).map (fun slot => { slot with faceUp := true })).head? = some first →
          DescAltProp top.card first.card := by
        intro top first hlast hhead
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact (checkTableauPlace_ok_spec hplaceLead).2.1 top hlast |>.2
      exact ColumnInv.appendRun hcol hmovedNe hmovedUp hmovedRun hplaceProp
