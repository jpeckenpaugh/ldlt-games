import LdltSolitaire.Invariants

/-!
# Move transition preservation proofs

Per-source/destination preservation of `GameInv` for Klondike moves, followed
by the global transition, win, recycling, and golden-vector theorems.
-/

namespace LdltSolitaire

theorem takeFrom_waste_shape {g : Game} {card : Card}
    (hlast : g.waste.getLast? = some card) :
    (takeFrom g .waste 1).1 = ({ g with waste := g.waste.dropLast } : Game) ∧
      (takeFrom g .waste 1).2.1 = [card] ∧
      (takeFrom g .waste 1).2.2 = none := by
  simp [takeFrom, hlast]

theorem takeFrom_foundation_shape {g : Game} {suit : Suit} {card : Card}
    (hlast : (g.foundationAt suit).getLast? = some card) :
    (takeFrom g (.foundation suit) 1).1 =
        ({ g with foundations := (setFoundation g.foundations suit.index
            (g.foundationAt suit).dropLast) } : Game) ∧
      (takeFrom g (.foundation suit) 1).2.1 = [card] ∧
      (takeFrom g (.foundation suit) 1).2.2 = none := by
  simp [takeFrom, hlast]

theorem takeFrom_tableau_shape (g : Game) (column count : Nat) :
    (takeFrom g (.tableau column) count).1 =
        ({ g with tableau := (setColumn g.tableau column
            (flipLastFaceUp ((g.tableauAt column).take
              ((g.tableauAt column).length - count))).1) } : Game) ∧
      (takeFrom g (.tableau column) count).2.1 =
        ((g.tableauAt column).drop ((g.tableauAt column).length - count)).map
          TableauCard.card ∧
      (takeFrom g (.tableau column) count).2.2 =
        (flipLastFaceUp ((g.tableauAt column).take
          ((g.tableauAt column).length - count))).2 := by
  simp [takeFrom]

theorem placeTo_tableau_shape (g : Game) (dst : Nat) (moved : List Card) :
    placeTo g (.tableau dst) moved =
      ({ g with tableau := (setColumn g.tableau dst
          (g.tableauAt dst ++ moved.map (fun card =>
            ({ card := card, faceUp := true } : TableauCard)))) } : Game) := by
  simp [placeTo]

theorem placeTo_foundation_shape (g : Game) (suit : Suit) (card : Card)
    (rest : List Card) :
    placeTo g (.foundation suit) (card :: rest) =
      ({ g with foundations := (setFoundation g.foundations suit.index
          (g.foundationAt suit ++ [card])) } : Game) := by
  simp [placeTo]

theorem move_waste_tableau_preserves_inv {g : Game} {dst count : Nat}
    (hinv : GameInv g)
    (hok : checkMove g .waste (.tableau dst) count = .ok ()) :
    GameInv (applyUnchecked g (.move .waste (.tableau dst) count)).2 := by
  rcases checkMove_waste_tableau_ok_spec hok with
    ⟨hcount, hdst, card, hlast, hplace⟩
  subst hcount
  rcases hinv with ⟨htlen, hcols, hflen, hfinv, hcards⟩
  have hdstLen : dst < g.tableau.length := by omega
  have hmem : g.tableauAt dst ∈ g.tableau := tableauAt_mem_of_lt htlen hdst
  have hdestInv : ColumnInv (g.tableauAt dst) := hcols _ hmem
  have hnewDestInv : ColumnInv (g.tableauAt dst ++ [{ card := card, faceUp := true }]) :=
    columnInv_append_card_slot hdestInv hplace
  have hdstEq : g.tableauAt dst = g.tableau[dst]'hdstLen := tableauAt_eq_getElem hdstLen
  let g' : Game := { g with
    waste := g.waste.dropLast
    tableau := setColumn g.tableau dst
      (g.tableauAt dst ++ [{ card := card, faceUp := true }]) }
  have hres : (applyUnchecked g (.move .waste (.tableau dst) 1)).2 = g' := by
    rcases takeFrom_waste_shape hlast with ⟨h1, h2, h3⟩
    unfold applyUnchecked
    dsimp only
    rw [h1, h2]
    rw [placeTo_tableau_shape]
    simp [g', setColumn, Game.tableauAt]
  rw [hres]
  have htableau : g'.tableau.length = 7 := by
    simp only [g', setColumn_length]
    exact htlen
  have hcolumns : ∀ column ∈ g'.tableau, ColumnInv column := by
    have := columns_inv_setColumn (columns := g.tableau) hcols hdstLen hnewDestInv
    simpa [g', setColumn] using this
  have hfoundLen : g'.foundations.length = 4 := hflen
  have hfoundInv : ∀ suit : Suit, FoundationPileInv suit (g'.foundationAt suit) := hfinv
  have hcards' : g'.allCards.Perm g.allCards := by
    rcases (List.getLast?_eq_some_iff).mp hlast with ⟨winit, hwinit⟩
    have hwasteDrop : g.waste.dropLast = winit := by
      rw [hwinit, List.dropLast_concat]
    have hTperm : (g'.tableau.flatMap columnCards).Perm
        (g.tableau.flatMap columnCards ++ [card]) := by
      have hsetEq : g'.tableau = g.tableau.set dst
          (g.tableau[dst]'hdstLen ++ [{ card := card, faceUp := true }]) := by
        simp [g', setColumn, hdstEq]
      rw [hsetEq]
      have h := flatMap_append_at_perm columnCards columnCards_append g.tableau dst hdstLen
        ([{ card := card, faceUp := true }] : List TableauCard)
      have hc : columnCards ([{ card := card, faceUp := true }] : List TableauCard) = [card] := by
        simp [columnCards]
      simpa [hc] using h
    have hg'parts : g'.allCards =
        g'.tableau.flatMap columnCards ++ g.stock ++ winit ++ g.foundations.flatten := by
      rw [Game.allCards_eq]
      simp [g', hwasteDrop]
    have hgparts : g.allCards =
        g.tableau.flatMap columnCards ++ g.stock ++ winit ++ [card] ++
          g.foundations.flatten := by
      rw [Game.allCards_eq, hwinit]
      simp [List.append_assoc]
    have hleft : g'.allCards.Perm
        ((g.tableau.flatMap columnCards ++ [card]) ++ g.stock ++ winit ++
          g.foundations.flatten) := by
      rw [hg'parts]
      have h := List.Perm.append_right (g.stock ++ winit ++ g.foundations.flatten) hTperm
      simpa [List.append_assoc] using h
    have hrot := perm_rotate_block (g.tableau.flatMap columnCards) [card]
      (g.stock ++ winit) g.foundations.flatten
    have hrot' : ((g.tableau.flatMap columnCards ++ [card]) ++ g.stock ++ winit ++
        g.foundations.flatten).Perm
        (g.tableau.flatMap columnCards ++ g.stock ++ winit ++ [card] ++
          g.foundations.flatten) := by
      simpa [List.append_assoc] using hrot
    rw [hgparts]
    exact hleft.trans hrot'
  refine ⟨htableau, hcolumns, hfoundLen, hfoundInv, hcards'.trans hcards⟩

theorem move_waste_foundation_preserves_inv {g : Game} {suit : Suit} {count : Nat}
    (hinv : GameInv g)
    (hok : checkMove g .waste (.foundation suit) count = .ok ()) :
    GameInv (applyUnchecked g (.move .waste (.foundation suit) count)).2 := by
  rcases checkMove_waste_foundation_ok_spec hok with
    ⟨hcount, card, hlast, hplace⟩
  subst hcount
  rcases hinv with ⟨htlen, hcols, hflen, hfinv, hcards⟩
  let g' : Game := { g with
    waste := g.waste.dropLast
    foundations := setFoundation g.foundations suit.index
      (g.foundationAt suit ++ [card]) }
  have hres : (applyUnchecked g (.move .waste (.foundation suit) 1)).2 = g' := by
    rcases takeFrom_waste_shape hlast with ⟨h1, h2, h3⟩
    unfold applyUnchecked
    dsimp only
    rw [h1, h2]
    rw [placeTo_foundation_shape]
    simp [g', setFoundation, Game.foundationAt]
  rw [hres]
  have htableau : g'.tableau.length = 7 := htlen
  have hcolumns : ∀ column ∈ g'.tableau, ColumnInv column := hcols
  have hfoundLen : g'.foundations.length = 4 := by
    simp only [g', setFoundation, List.length_set]
    exact hflen
  have hidx : suit.index < g.foundations.length := by
    rw [hflen]
    exact suit_index_lt_four suit
  have hpileInv : FoundationPileInv suit (g.foundationAt suit ++ [card]) :=
    foundation_append_of_check (hfinv suit) hplace
  have hfoundInv : ∀ s : Suit, FoundationPileInv s (g'.foundationAt s) := by
    have := foundations_inv_setFoundation hflen hfinv hpileInv
    simpa [g', Game.foundationAt] using this
  have hcards' : g'.allCards.Perm g.allCards := by
    rcases (List.getLast?_eq_some_iff).mp hlast with ⟨winit, hwinit⟩
    have hwasteDrop : g.waste.dropLast = winit := by
      rw [hwinit, List.dropLast_concat]
    have hget : g.foundations[suit.index]'hidx = g.foundationAt suit :=
      (foundationAt_eq_getElem hidx).symm
    have hFperm : (g'.foundations.flatten).Perm (g.foundations.flatten ++ [card]) := by
      have hsetEq : g'.foundations = g.foundations.set suit.index
          (g.foundations[suit.index]'hidx ++ [card]) := by
        simp [g', setFoundation, hget]
      rw [hsetEq]
      have h := flatMap_append_at_perm (f := id) (by intro xs ys; rfl)
        g.foundations suit.index hidx [card]
      simpa [List.flatMap_id] using h
    have hg'parts : g'.allCards =
        g.tableau.flatMap columnCards ++ g.stock ++ winit ++ g'.foundations.flatten := by
      rw [Game.allCards_eq]
      simp [g', hwasteDrop]
    have hgparts : g.allCards =
        g.tableau.flatMap columnCards ++ g.stock ++ winit ++ [card] ++
          g.foundations.flatten := by
      rw [Game.allCards_eq, hwinit]
      simp [List.append_assoc]
    have hnewPerm : g'.allCards.Perm
        (g.tableau.flatMap columnCards ++ g.stock ++ winit ++
          g.foundations.flatten ++ [card]) := by
      rw [hg'parts]
      have h := List.Perm.append_left
        (g.tableau.flatMap columnCards ++ g.stock ++ winit) hFperm
      simpa [List.append_assoc] using h
    have hrot := perm_rotate_block (g.tableau.flatMap columnCards ++ g.stock ++ winit)
      [card] g.foundations.flatten []
    have hrot' : (g.tableau.flatMap columnCards ++ g.stock ++ winit ++ [card] ++
        g.foundations.flatten).Perm
        (g.tableau.flatMap columnCards ++ g.stock ++ winit ++
          g.foundations.flatten ++ [card]) := by
      simpa [List.append_assoc] using hrot
    have holdPerm : g.allCards.Perm
        (g.tableau.flatMap columnCards ++ g.stock ++ winit ++
          g.foundations.flatten ++ [card]) := by
      rw [hgparts]
      exact hrot' 
    exact hnewPerm.trans holdPerm.symm
  refine ⟨htableau, hcolumns, hfoundLen, hfoundInv, hcards'.trans hcards⟩

theorem move_foundation_tableau_preserves_inv {g : Game} {suit : Suit} {dst count : Nat}
    (hinv : GameInv g)
    (hok : checkMove g (.foundation suit) (.tableau dst) count = .ok ()) :
    GameInv (applyUnchecked g (.move (.foundation suit) (.tableau dst) count)).2 := by
  rcases checkMove_foundation_tableau_ok_spec hok with
    ⟨hcount, hdst, card, hlast, hplace⟩
  subst hcount
  rcases hinv with ⟨htlen, hcols, hflen, hfinv, hcards⟩
  have hdstLen : dst < g.tableau.length := by omega
  have hidx : suit.index < g.foundations.length := by
    rw [hflen]
    exact suit_index_lt_four suit
  have hmem : g.tableauAt dst ∈ g.tableau := tableauAt_mem_of_lt htlen hdst
  have hdestInv : ColumnInv (g.tableauAt dst) := hcols _ hmem
  have hnewDestInv : ColumnInv (g.tableauAt dst ++ [{ card := card, faceUp := true }]) :=
    columnInv_append_card_slot hdestInv hplace
  have hdstEq : g.tableauAt dst = g.tableau[dst]'hdstLen := tableauAt_eq_getElem hdstLen
  let g' : Game := { g with
    tableau := setColumn g.tableau dst
      (g.tableauAt dst ++ [{ card := card, faceUp := true }])
    foundations := setFoundation g.foundations suit.index (g.foundationAt suit).dropLast }
  have hres : (applyUnchecked g (.move (.foundation suit) (.tableau dst) 1)).2 = g' := by
    rcases takeFrom_foundation_shape hlast with ⟨h1, h2, h3⟩
    unfold applyUnchecked
    dsimp only
    rw [h1, h2]
    rw [placeTo_tableau_shape]
    simp [g', setColumn, setFoundation, Game.tableauAt]
  rw [hres]
  have htableau : g'.tableau.length = 7 := by
    simp only [g', setColumn_length]
    exact htlen
  have hcolumns : ∀ column ∈ g'.tableau, ColumnInv column := by
    have := columns_inv_setColumn (columns := g.tableau) hcols hdstLen hnewDestInv
    simpa [g', setColumn] using this
  have hfoundLen : g'.foundations.length = 4 := by
    simp only [g', setFoundation, List.length_set]
    exact hflen
  have hpileInv : FoundationPileInv suit (g.foundationAt suit).dropLast :=
    FoundationPileInv.dropLast (hfinv suit)
  have hfoundInv : ∀ s : Suit, FoundationPileInv s (g'.foundationAt s) := by
    have := foundations_inv_setFoundation hflen hfinv hpileInv
    simpa [g', Game.foundationAt] using this
  have hcards' : g'.allCards.Perm g.allCards := by
    have hTperm : (g'.tableau.flatMap columnCards).Perm
        (g.tableau.flatMap columnCards ++ [card]) := by
      have hsetEq : g'.tableau = g.tableau.set dst
          (g.tableau[dst]'hdstLen ++ [{ card := card, faceUp := true }]) := by
        simp [g', setColumn, hdstEq]
      rw [hsetEq]
      have h := flatMap_append_at_perm columnCards columnCards_append g.tableau dst hdstLen
        ([{ card := card, faceUp := true }] : List TableauCard)
      have hc : columnCards ([{ card := card, faceUp := true }] : List TableauCard) = [card] := by
        simp [columnCards]
      simpa [hc] using h
    have hget : g.foundations[suit.index]'hidx = g.foundationAt suit :=
      (foundationAt_eq_getElem hidx).symm
    have hFperm : g.foundations.flatten.Perm (g'.foundations.flatten ++ [card]) := by
      rcases (List.getLast?_eq_some_iff).mp hlast with ⟨pinit, hpinit⟩
      have hpileDrop : (g.foundationAt suit).dropLast = pinit := by
        rw [hpinit, List.dropLast_concat]
      have hsrcF : id (g.foundations[suit.index]'hidx) =
          id ((g.foundationAt suit).dropLast) ++ id [card] := by
        simp [hget, hpinit, hpileDrop]
      have h := flatMap_remove_suffix_perm (f := id) (by intro xs ys; rfl)
        g.foundations suit.index hidx (g.foundationAt suit).dropLast [card] hsrcF
      have hsetEq : g'.foundations = g.foundations.set suit.index
          (g.foundationAt suit).dropLast := by
        simp [g', setFoundation]
      rw [hsetEq]
      simpa [List.flatMap_id] using h
    have hX : g.stock ++ g.waste = g.stock ++ g.waste := rfl
    have hnewPerm : g'.allCards.Perm
        (g.tableau.flatMap columnCards ++ [card] ++ g.stock ++ g.waste ++
          g'.foundations.flatten) := by
      rw [Game.allCards_eq]
      have h := List.Perm.append_right (g.stock ++ g.waste ++ g'.foundations.flatten) hTperm
      simpa [List.append_assoc] using h
    have holdPerm : g.allCards.Perm
        (g.tableau.flatMap columnCards ++ g.stock ++ g.waste ++
          g'.foundations.flatten ++ [card]) := by
      rw [Game.allCards_eq]
      have h := List.Perm.append_left (g.tableau.flatMap columnCards ++ g.stock ++ g.waste) hFperm
      simpa [List.append_assoc] using h
    have hrot := perm_rotate_block (g.tableau.flatMap columnCards) [card]
      (g.stock ++ g.waste ++ g'.foundations.flatten) []
    have hrot' : (g.tableau.flatMap columnCards ++ [card] ++ g.stock ++ g.waste ++
        g'.foundations.flatten).Perm
        (g.tableau.flatMap columnCards ++ g.stock ++ g.waste ++
          g'.foundations.flatten ++ [card]) := by
      simpa [List.append_assoc] using hrot
    exact hnewPerm.trans (hrot'.trans holdPerm.symm)
  refine ⟨htableau, hcolumns, hfoundLen, hfoundInv, hcards'.trans hcards⟩

theorem move_tableau_foundation_preserves_inv {g : Game} {col : Nat} {suit : Suit} {count : Nat}
    (hinv : GameInv g)
    (hok : checkMove g (.tableau col) (.foundation suit) count = .ok ()) :
    GameInv (applyUnchecked g (.move (.tableau col) (.foundation suit) count)).2 := by
  rcases checkMove_tableau_foundation_ok_spec hok with
    ⟨hcount, hcolLt, hle, hfd, hrunValid, hrunNe, hplace⟩
  subst hcount
  rcases hinv with ⟨htlen, hcols, hflen, hfinv, hcards⟩
  have hcolLen : col < g.tableau.length := by omega
  have hmem : g.tableauAt col ∈ g.tableau := tableauAt_mem_of_lt htlen hcolLt
  have hsourceInv : ColumnInv (g.tableauAt col) := hcols _ hmem
  let start := (g.tableauAt col).length - 1
  let run := (g.tableauAt col).drop start
  let newSource := (flipLastFaceUp ((g.tableauAt col).take start)).1
  have hrunLen : run.length = 1 := by
    have hlen := List.length_drop (i := start) (l := g.tableauAt col)
    simp only [run]
    omega
  rcases List.length_eq_one_iff.mp hrunLen with ⟨lead, hrunEq⟩
  have hhead : ((g.tableauAt col).drop ((g.tableauAt col).length - 1)).head? = some lead := by
    change run.head? = some lead
    rw [hrunEq]
    rfl
  have hcheck : checkFoundationPlace g lead.card suit = .ok () := hplace lead hhead
  have hnewSourceInv : ColumnInv newSource := by
    have hweak : ColumnWeakInv ((g.tableauAt col).take start) :=
      ColumnWeakInv.take (column := g.tableauAt col) hsourceInv.left start
    simpa [newSource] using columnWeakInv_flipLastFaceUp hweak
  let g' : Game := { g with
    tableau := setColumn g.tableau col newSource
    foundations := setFoundation g.foundations suit.index
      (g.foundationAt suit ++ [lead.card]) }
  have hres : (applyUnchecked g (.move (.tableau col) (.foundation suit) 1)).2 = g' := by
    rcases takeFrom_tableau_shape g col 1 with ⟨h1, h2, h3⟩
    have hmoved : ((g.tableauAt col).drop ((g.tableauAt col).length - 1)).map
        TableauCard.card = [lead.card] := by
      change run.map TableauCard.card = [lead.card]
      rw [hrunEq]
      rfl
    unfold applyUnchecked
    dsimp only
    rw [h1, h2, hmoved]
    rw [placeTo_foundation_shape]
    simp [g', setColumn, setFoundation, newSource, start, Game.foundationAt]
  rw [hres]
  have htableau : g'.tableau.length = 7 := by
    simp only [g', setColumn_length]
    exact htlen
  have hcolumns : ∀ column ∈ g'.tableau, ColumnInv column := by
    have := columns_inv_setColumn (columns := g.tableau) hcols hcolLen hnewSourceInv
    simpa [g', setColumn] using this
  have hfoundLen : g'.foundations.length = 4 := by
    simp only [g', setFoundation, List.length_set]
    exact hflen
  have hpileInv : FoundationPileInv suit (g.foundationAt suit ++ [lead.card]) :=
    foundation_append_of_check (hfinv suit) hcheck
  have hfoundInv : ∀ s : Suit, FoundationPileInv s (g'.foundationAt s) := by
    have := foundations_inv_setFoundation hflen hfinv hpileInv
    simpa [g', Game.foundationAt] using this
  have hcards' : g'.allCards.Perm g.allCards := by
    have hgetSource : g.tableau[col]'hcolLen = g.tableauAt col :=
      (tableauAt_eq_getElem hcolLen).symm
    have hsrc : columnCards (g.tableau[col]'hcolLen) =
        columnCards newSource ++ columnCards run := by
      rw [hgetSource]
      have hflip := columnCards_flipLastFaceUp ((g.tableauAt col).take start)
      have htad := List.take_append_drop start (g.tableauAt col)
      calc
        columnCards (g.tableauAt col) =
            columnCards ((g.tableauAt col).take start ++ run) := by
          have : (g.tableauAt col).take start ++ run = g.tableauAt col := htad
          rw [this]
        _ = columnCards ((g.tableauAt col).take start) ++ columnCards run :=
          columnCards_append _ _
        _ = columnCards newSource ++ columnCards run := by
          rw [show newSource =
            (flipLastFaceUp ((g.tableauAt col).take start)).1 from rfl, hflip]
    have hTrun : columnCards run = [lead.card] := by
      rw [show run = [lead] from hrunEq]
      simp [columnCards]
    have hTold := flatMap_remove_suffix_perm columnCards columnCards_append
      g.tableau col hcolLen newSource run hsrc
    have hTperm : (g.tableau.flatMap columnCards).Perm
        ((g.tableau.set col newSource).flatMap columnCards ++ [lead.card]) := by
      simpa [hTrun, setColumn] using hTold
    have hidx : suit.index < g.foundations.length := by
      rw [hflen]
      exact suit_index_lt_four suit
    have hgetF : g.foundations[suit.index]'hidx = g.foundationAt suit :=
      (foundationAt_eq_getElem hidx).symm
    have hFperm : (g'.foundations.flatten).Perm
        (g.foundations.flatten ++ [lead.card]) := by
      have hsetEq : g'.foundations = g.foundations.set suit.index
          (g.foundations[suit.index]'hidx ++ [lead.card]) := by
        simp [g', setFoundation, hgetF]
      rw [hsetEq]
      have h := flatMap_append_at_perm (f := id) (by intro xs ys; rfl)
        g.foundations suit.index hidx [lead.card]
      simpa [List.flatMap_id] using h
    have hnewPerm : g'.allCards.Perm
        ((g.tableau.set col newSource).flatMap columnCards ++ g.stock ++ g.waste ++
          g.foundations.flatten ++ [lead.card]) := by
      rw [Game.allCards_eq]
      have h1 := List.Perm.append_left
        ((g.tableau.set col newSource).flatMap columnCards ++ g.stock ++ g.waste) hFperm
      simpa [g', setColumn, List.append_assoc] using h1
    have holdPerm : g.allCards.Perm
        ((g.tableau.set col newSource).flatMap columnCards ++ [lead.card] ++ g.stock ++
          g.waste ++ g.foundations.flatten) := by
      rw [Game.allCards_eq]
      have h1 := List.Perm.append_right (g.stock ++ g.waste ++ g.foundations.flatten) hTperm
      simpa [List.append_assoc] using h1
    have hrot := perm_rotate_block
      ((g.tableau.set col newSource).flatMap columnCards) [lead.card]
      (g.stock ++ g.waste ++ g.foundations.flatten) []
    have hrot' : ((g.tableau.set col newSource).flatMap columnCards ++ [lead.card] ++
        g.stock ++ g.waste ++ g.foundations.flatten).Perm
        ((g.tableau.set col newSource).flatMap columnCards ++ g.stock ++ g.waste ++
          g.foundations.flatten ++ [lead.card]) := by
      simpa [List.append_assoc] using hrot
    exact hnewPerm.trans (hrot'.symm.trans holdPerm.symm)
  refine ⟨htableau, hcolumns, hfoundLen, hfoundInv, hcards'.trans hcards⟩

theorem columnCards_map_faceUp (run : List TableauCard) :
    columnCards (run.map (fun slot => ({ slot with faceUp := true } : TableauCard))) =
      columnCards run := by
  simp only [columnCards, List.map_map]
  have hid : ((fun slot : TableauCard => slot.card) ∘
      (fun slot : TableauCard => ({ slot with faceUp := true } : TableauCard))) =
      (fun slot : TableauCard => slot.card) := by
    funext slot
    rfl
  rw [hid]

theorem slots_map_card (run : List TableauCard) :
    (run.map TableauCard.card).map
        (fun card => ({ card := card, faceUp := true } : TableauCard)) =
      run.map (fun slot => ({ slot with faceUp := true } : TableauCard)) := by
  simp only [List.map_map]
  have hid : ((fun card : Card => ({ card := card, faceUp := true } : TableauCard)) ∘
      (fun slot : TableauCard => slot.card)) =
      (fun slot : TableauCard => ({ slot with faceUp := true } : TableauCard)) := by
    funext slot
    rfl
  rw [hid]

theorem move_tableau_tableau_preserves_inv {g : Game} {col dst count : Nat}
    (hinv : GameInv g)
    (hok : checkMove g (.tableau col) (.tableau dst) count = .ok ()) :
    GameInv (applyUnchecked g (.move (.tableau col) (.tableau dst) count)).2 := by
  rcases checkMove_tableau_tableau_ok_spec hok with
    ⟨hcountNe, hcolLt, hdstLt, hdstNe, hle, hfd, hrunValid, hrunNe, hplace⟩
  rcases hinv with ⟨htlen, hcols, hflen, hfinv, hcards⟩
  have hcolLen : col < g.tableau.length := by omega
  have hdstLen : dst < g.tableau.length := by omega
  have hmemCol : g.tableauAt col ∈ g.tableau := tableauAt_mem_of_lt htlen hcolLt
  have hmemDst : g.tableauAt dst ∈ g.tableau := tableauAt_mem_of_lt htlen hdstLt
  have hsourceInv : ColumnInv (g.tableauAt col) := hcols _ hmemCol
  have hdestInv : ColumnInv (g.tableauAt dst) := hcols _ hmemDst
  let start := (g.tableauAt col).length - count
  let run := (g.tableauAt col).drop start
  let newSource := (flipLastFaceUp ((g.tableauAt col).take start)).1
  let slots := run.map (fun slot => ({ slot with faceUp := true } : TableauCard))
  have hnewSourceInv : ColumnInv newSource := by
    have hweak : ColumnWeakInv ((g.tableauAt col).take start) :=
      ColumnWeakInv.take (column := g.tableauAt col) hsourceInv.left start
    simpa [newSource] using columnWeakInv_flipLastFaceUp hweak
  have hnewDestInv : ColumnInv (g.tableauAt dst ++ slots) := by
    simpa [run, start, slots] using
      (columnInv_append_run_slots hdestInv hrunNe hrunValid hplace)
  let g1 : Game := { g with
    tableau := setColumn g.tableau col newSource }
  let g' : Game := { g1 with
    tableau := setColumn g1.tableau dst (g1.tableauAt dst ++ slots) }
  have hres : (applyUnchecked g (.move (.tableau col) (.tableau dst) count)).2 = g' := by
    rcases takeFrom_tableau_shape g col count with ⟨h1, h2, h3⟩
    have h2' : (takeFrom g (.tableau col) count).2.1 = run.map TableauCard.card := by
      simpa [run, start] using h2
    unfold applyUnchecked
    dsimp only
    rw [h1]
    change placeTo g1 (.tableau dst) (takeFrom g (.tableau col) count).2.1 = g'
    rw [h2']
    rw [placeTo_tableau_shape]
    rw [slots_map_card run]
  rw [hres]
  have hg1Len : g1.tableau.length = 7 := by
    simp only [g1, setColumn_length]
    exact htlen
  have hcolsG1 : ∀ column ∈ g1.tableau, ColumnInv column := by
    have := columns_inv_setColumn (columns := g.tableau) hcols hcolLen hnewSourceInv
    simpa [g1, setColumn] using this
  have hdstLen1 : dst < g1.tableau.length := by omega
  have hdestAt1 : g1.tableauAt dst = g.tableauAt dst := by
    have h := tableauAt_setColumn_ne (g := g) (updated := col) (col := dst)
      (newColumn := newSource) hdstNe
    simpa [g1, Game.tableauAt, setColumn] using h
  have hnewDestInvG1 : ColumnInv (g1.tableauAt dst ++ slots) := by
    rw [hdestAt1]
    exact hnewDestInv
  have htableau : g'.tableau.length = 7 := by
    simp only [g', setColumn_length]
    exact hg1Len
  have hcolumns : ∀ column ∈ g'.tableau, ColumnInv column := by
    have := columns_inv_setColumn (columns := g1.tableau) hcolsG1 hdstLen1 hnewDestInvG1
    simpa [g', setColumn] using this
  have hfoundLen : g'.foundations.length = 4 := hflen
  have hfoundInv : ∀ suit : Suit, FoundationPileInv suit (g'.foundationAt suit) := hfinv
  have hcards' : g'.allCards.Perm g.allCards := by
    have hgetSource : g.tableau[col]'hcolLen = g.tableauAt col :=
      (tableauAt_eq_getElem hcolLen).symm
    have hdstEq : g.tableauAt dst = g.tableau[dst]'hdstLen := tableauAt_eq_getElem hdstLen
    have hsrc : columnCards (g.tableau[col]'hcolLen) =
        columnCards newSource ++ columnCards slots := by
      rw [hgetSource]
      have hflip := columnCards_flipLastFaceUp ((g.tableauAt col).take start)
      have htad := List.take_append_drop start (g.tableauAt col)
      have hslotCards : columnCards slots = columnCards run := by
        simpa [slots] using columnCards_map_faceUp run
      calc
        columnCards (g.tableauAt col) =
            columnCards ((g.tableauAt col).take start ++ run) := by
          have : (g.tableauAt col).take start ++ run = g.tableauAt col := htad
          rw [this]
        _ = columnCards ((g.tableauAt col).take start) ++ columnCards run :=
          columnCards_append _ _
        _ = columnCards newSource ++ columnCards slots := by
          rw [show newSource =
            (flipLastFaceUp ((g.tableauAt col).take start)).1 from rfl, hflip, hslotCards]
    have hgetD : (g.tableau.set col newSource).getD dst [] = g.tableau[dst]'hdstLen := by
      have h := hdestAt1.trans hdstEq
      simpa [g1, Game.tableauAt, setColumn] using h
    have hg'eq : g'.tableau = (g.tableau.set col newSource).set dst
        (g.tableau[dst]'hdstLen ++ slots) := by
      simp only [g', g1, setColumn, Game.tableauAt]
      rw [hgetD]
    have hTperm : (g'.tableau.flatMap columnCards).Perm
        (g.tableau.flatMap columnCards) := by
      by_cases hlt : col < dst
      · have hmove := flatMap_move_perm_lt columnCards columnCards_append
          g.tableau col dst hcolLen hdstLen hlt newSource slots hsrc
        rwa [hg'eq]
      · have hgt : dst < col := by omega
        have hmove := flatMap_move_perm_gt columnCards columnCards_append
          g.tableau col dst hcolLen hdstLen hgt newSource slots hsrc
        rwa [hg'eq]
    exact allCards_tableau_update_perm (by rfl) (by rfl) (by rfl) hTperm
  refine ⟨htableau, hcolumns, hfoundLen, hfoundInv, hcards'.trans hcards⟩

theorem checkMove_stock_false {g : Game} {dst : PileRef} {count : Nat}
    (h : checkMove g .stock dst count = .ok ()) : False := by
  unfold checkMove at h
  split at h <;> cases h

theorem checkMove_dst_stock_false {g : Game} {src : PileRef} {count : Nat}
    (h : checkMove g src .stock count = .ok ()) : False := by
  cases src with
  | stock => exact checkMove_stock_false h
  | waste =>
      unfold checkMove at h
      split at h <;> cases h
  | foundation suit =>
      unfold checkMove at h
      split at h
      · cases h
      · split at h <;> cases h
  | tableau col =>
      unfold checkMove at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h

theorem checkMove_dst_waste_false {g : Game} {src : PileRef} {count : Nat}
    (h : checkMove g src .waste count = .ok ()) : False := by
  cases src with
  | stock => exact checkMove_stock_false h
  | waste =>
      unfold checkMove at h
      split at h <;> cases h
  | foundation suit =>
      unfold checkMove at h
      split at h
      · cases h
      · split at h <;> cases h
  | tableau col =>
      unfold checkMove at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h

theorem checkMove_same_false {g : Game} {src : PileRef} {count : Nat}
    (h : checkMove g src src count = .ok ()) : False := by
  unfold checkMove at h
  by_cases hc : count = 0
  · simp [hc] at h
  · simp [hc] at h
    cases src <;> cases h

theorem checkMove_foundation_foundation_false {g : Game} {s1 s2 : Suit} {count : Nat}
    (h : checkMove g (.foundation s1) (.foundation s2) count = .ok ()) : False := by
  unfold checkMove at h
  by_cases hc : count = 0
  · simp [hc] at h
  · simp [hc] at h
    by_cases hs : s1 = s2
    · simp [hs] at h
    · by_cases h1 : count = 1
      · simp [hs, h1] at h
        unfold checkMoveBody at h
        cases hlast : (g.foundationAt s1).getLast? with
        | none => simp [hlast] at h
        | some card => simp [hlast] at h
      · simp [hs, h1] at h

theorem checkAction_move_ok {g : Game} {src dst : PileRef} {count : Nat}
    (h : checkAction g (.move src dst count) = .ok ()) :
    checkMove g src dst count = .ok () := by
  unfold checkAction at h
  cases hw : g.isWon with
  | true => simp [hw] at h
  | false => simpa [hw] using h

theorem checkAction_recycle_ok_stock_empty {g : Game}
    (h : checkAction g .recycle = .ok ()) : g.stock = [] := by
  unfold checkAction at h
  cases hw : g.isWon with
  | true => simp [hw] at h
  | false =>
      simp only [hw] at h
      by_cases hs : g.stock.length = 0
      · exact List.length_eq_zero_iff.mp hs
      · have hb : (g.stock.length != 0) = true := by simp [hs]
        simp [hb] at h

theorem applyUnchecked_preserves_inv {g : Game} (hinv : GameInv g)
    {action : Action} (hok : checkAction g action = .ok ()) :
    GameInv (applyUnchecked g action).2 := by
  cases action with
  | draw => exact applyUnchecked_draw_preserves_inv hinv
  | recycle =>
      have hstock := checkAction_recycle_ok_stock_empty hok
      exact applyUnchecked_recycle_preserves_inv hinv hstock
  | move src dst count =>
      have hm := checkAction_move_ok hok
      cases src with
      | stock => exact False.elim (checkMove_stock_false hm)
      | waste =>
          cases dst with
          | stock => exact False.elim (checkMove_dst_stock_false hm)
          | waste => exact False.elim (checkMove_same_false hm)
          | foundation suit => exact move_waste_foundation_preserves_inv hinv hm
          | tableau dst => exact move_waste_tableau_preserves_inv hinv hm
      | foundation suit =>
          cases dst with
          | stock => exact False.elim (checkMove_dst_stock_false hm)
          | waste => exact False.elim (checkMove_dst_waste_false hm)
          | foundation suit2 => exact False.elim (checkMove_foundation_foundation_false hm)
          | tableau dst => exact move_foundation_tableau_preserves_inv hinv hm
      | tableau col =>
          cases dst with
          | stock => exact False.elim (checkMove_dst_stock_false hm)
          | waste => exact False.elim (checkMove_dst_waste_false hm)
          | foundation suit => exact move_tableau_foundation_preserves_inv hinv hm
          | tableau dst =>
              by_cases heq : col = dst
              · subst heq
                exact False.elim (checkMove_same_false hm)
              · exact move_tableau_tableau_preserves_inv hinv hm

theorem applyWithState_ok_preserves_inv {g : Game} {action : Action} {event : Event}
    {g' : Game} (hinv : GameInv g)
    (h : applyWithState g action = (g', .ok event)) : GameInv g' := by
  unfold applyWithState at h
  cases hc : checkAction g action with
  | error r => simp [hc] at h
  | ok u =>
      simp only [hc] at h
      injection h with hg hev
      subst hg
      exact applyUnchecked_preserves_inv hinv hc

theorem apply_ok_preserves_inv {g : Game} {action : Action} {event : Event}
    {g' : Game} (hinv : GameInv g)
    (h : apply g action = .ok (event, g')) : GameInv g' := by
  unfold apply at h
  cases hc : checkAction g action with
  | error r => simp [hc] at h
  | ok u =>
      simp only [hc] at h
      injection h with hpair
      injection hpair with hev hg
      subst hg
      exact applyUnchecked_preserves_inv hinv hc

/-! ## Recycling full-pass restoration -/

def transferAll : List Card → List Card → List Card × List Card
  | [], waste => ([], waste)
  | card :: rest, waste => transferAll rest (waste ++ [card])

theorem transferAll_spec : ∀ (feed waste : List Card),
    transferAll feed waste = ([], waste ++ feed)
  | [], waste => by simp [transferAll]
  | card :: rest, waste => by
      simp only [transferAll]
      rw [transferAll_spec rest (waste ++ [card])]
      simp [List.append_assoc]

def drainStock (stock : List Card) : List Card × List Card :=
  transferAll stock.reverse []

theorem drainStock_spec (stock : List Card) :
    (drainStock stock).1 = [] ∧ (drainStock stock).2 = stock.reverse := by
  unfold drainStock
  have h := transferAll_spec stock.reverse []
  rw [h]
  simp

theorem recycle_drained_stock_restores (g : Game) (stock : List Card)
    (_hstock : g.stock = []) (hwaste : g.waste = stock.reverse) :
    (applyUnchecked g .recycle).2.stock = stock ∧
      (applyUnchecked g .recycle).2.waste = [] := by
  constructor
  · rw [recycle_stock_reverse, hwaste, List.reverse_reverse]
  · rw [recycle_waste_empty]

theorem full_pass_recycle_restores (stock : List Card) :
    (drainStock stock).1 = [] ∧
      (drainStock stock).2 = stock.reverse ∧
      ((drainStock stock).2).reverse = stock := by
  have h := drainStock_spec stock
  exact ⟨h.1, h.2, by rw [h.2, List.reverse_reverse]⟩

/-! ## Win condition and game-over lockout -/

theorem isWon_eq_true_iff (g : Game) :
    g.isWon = true ↔
      g.foundations.length = 4 ∧
        ∀ pile ∈ g.foundations, pile.length = 13 := by
  unfold Game.isWon
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]

theorem isWon_checkAction_gameOver {g : Game} (hw : g.isWon = true) (action : Action) :
    checkAction g action = .error .gameOver := by
  unfold checkAction
  simp [hw]

theorem isWon_legalActions_empty {g : Game} (hw : g.isWon = true) :
    legalActions g = [] := by
  unfold legalActions
  simp [hw]

theorem isWon_apply_rejected {g : Game} (hw : g.isWon = true) (action : Action) :
    apply g action = .error .gameOver ∧
      (applyWithState g action).1 = g ∧
      (applyWithState g action).2 = .error .gameOver := by
  have hc := isWon_checkAction_gameOver hw action
  refine ⟨?_, ?_, ?_⟩
  · unfold apply
    rw [hc]
  · unfold applyWithState
    rw [hc]
  · unfold applyWithState
    rw [hc]

theorem sum_length_eq_52_of_length_four : ∀ (piles : List (List Card)),
    piles.length = 4 →
    (∀ pile ∈ piles, pile.length = 13) →
    (piles.map List.length).sum = 52 := by
  intro piles hlen hall
  cases piles with
  | nil => simp at hlen
  | cons a l1 =>
      cases l1 with
      | nil => simp at hlen
      | cons b l2 =>
          cases l2 with
          | nil => simp at hlen
          | cons c l3 =>
              cases l3 with
              | nil => simp at hlen
              | cons d l4 =>
                  cases l4 with
                  | cons e l5 => simp at hlen
                  | nil =>
                      have ha : a.length = 13 := hall a (by simp)
                      have hb : b.length = 13 := hall b (by simp)
                      have hc : c.length = 13 := hall c (by simp)
                      have hd : d.length = 13 := hall d (by simp)
                      simp [ha, hb, hc, hd]

theorem isWon_remaining_zero {g : Game} (hw : g.isWon = true) :
    g.remaining = 0 := by
  rcases (isWon_eq_true_iff g).mp hw with ⟨hlen, hall⟩
  have hsum : g.foundationCount = 52 :=
    sum_length_eq_52_of_length_four g.foundations hlen hall
  unfold Game.remaining
  rw [hsum]

theorem isWon_foundations_flat_length {g : Game} (hw : g.isWon = true) :
    g.foundations.flatten.length = 52 := by
  rcases (isWon_eq_true_iff g).mp hw with ⟨hlen, hall⟩
  have hsum : g.foundationCount = 52 :=
    sum_length_eq_52_of_length_four g.foundations hlen hall
  simpa [Game.foundationCount] using (List.length_flatten (L := g.foundations)).trans hsum

theorem isWon_cards_in_foundations {g : Game} (hinv : GameInv g) (hw : g.isWon = true) :
    (g.tableau.flatMap columnCards).length = 0 ∧
      g.stock.length = 0 ∧ g.waste.length = 0 := by
  have hcardsLen : g.allCards.length = 52 := by
    have p := hinv.2.2.2.2
    have h := p.length_eq
    simpa [List.length_finRange] using h
  have hflat : g.foundations.flatten.length = 52 := isWon_foundations_flat_length hw
  have htotal : g.allCards.length =
      (g.tableau.flatMap columnCards).length + g.stock.length +
        g.waste.length + g.foundations.flatten.length := by
    rw [Game.allCards_eq]
    simp [List.length_append, List.length_flatMap, columnCards]
    omega
  have hparts := hcardsLen
  rw [htotal, hflat] at hparts
  omega

/-! ## Golden vectors -/

set_option maxRecDepth 40000

theorem golden_seed_zero_draw_one_hash :
    stateHash (newGame { seed := 0, drawMode := .one }) = 0xE264835FB8F29391 := by
  decide

theorem golden_seed_42_draw_three_hash :
    stateHash (newGame { seed := 42, drawMode := .three }) = 0x31AF578EF5CB5EBB := by
  decide

theorem golden_seed_zero_draw_one_layout :
    (newGame { seed := 0, drawMode := .one }).tableau.map
        (fun column => column.map (fun slot => (slot.card.val, slot.faceUp))) =
      [[(35, true)],
       [(12, false), (29, true)],
       [(18, false), (43, false), (32, true)],
       [(3, false), (51, false), (31, false), (49, true)],
       [(19, false), (47, false), (45, false), (39, false), (25, true)],
       [(2, false), (21, false), (27, false), (16, false), (41, false), (23, true)],
       [(11, false), (48, false), (37, false), (13, false), (20, false),
        (33, false), (17, true)]] ∧
      (newGame { seed := 0, drawMode := .one }).stock.map Card.index =
        [46, 36, 8, 40, 14, 24, 44, 9, 15, 0, 10, 6, 34, 7, 50, 38, 30, 1,
         28, 4, 26, 5, 42, 22] := by
  decide

theorem golden_seed_42_draw_three_layout :
    (newGame { seed := 42, drawMode := .three }).tableau.map
        (fun column => column.map (fun slot => (slot.card.val, slot.faceUp))) =
      [[(9, true)],
       [(10, false), (8, true)],
       [(37, false), (34, false), (2, true)],
       [(11, false), (23, false), (21, false), (50, true)],
       [(5, false), (30, false), (38, false), (47, false), (24, true)],
       [(20, false), (41, false), (45, false), (44, false), (3, false), (49, true)],
       [(35, false), (15, false), (29, false), (48, false), (51, false),
        (32, false), (16, true)]] ∧
      (newGame { seed := 42, drawMode := .three }).stock.map Card.index =
        [6, 28, 12, 39, 40, 0, 26, 25, 22, 4, 46, 36, 27, 42, 31, 17, 14, 43,
         18, 13, 19, 1, 33, 7] := by
  decide

theorem golden_draw_one_seed_zero_hash :
    stateHash (match apply (newGame { seed := 0, drawMode := .one }) .draw with
      | .ok (_, g') => g'
      | .error _ => newGame { seed := 0, drawMode := .one }) =
      0x02F2A2063A494B5B := by
  decide

theorem golden_draw_three_seed_42_hash :
    stateHash (match apply (newGame { seed := 42, drawMode := .three }) .draw with
      | .ok (_, g') => g'
      | .error _ => newGame { seed := 42, drawMode := .three }) =
      0xEC96D5485CD5E607 := by
  decide

/-! ## Named corollaries and rule-specific facts -/

theorem GameInv.cards_nodup {g : Game} (hinv : GameInv g) : g.allCards.Nodup :=
  hinv.2.2.2.2.symm.nodup (List.nodup_finRange 52)

theorem GameInv.cards_length {g : Game} (hinv : GameInv g) : g.allCards.length = 52 := by
  have h := hinv.2.2.2.2.length_eq
  simpa [List.length_finRange] using h

theorem GameInv.cards_every_card {g : Game} (hinv : GameInv g) (card : Card) :
    card ∈ g.allCards :=
  hinv.2.2.2.2.mem_iff.mpr (List.mem_finRange card)

theorem newGame_cards_conserved (config : Config) :
    (newGame config).allCards.Nodup ∧ (newGame config).allCards.length = 52 :=
  ⟨(newGame_inv config).cards_nodup, (newGame_inv config).cards_length⟩

theorem legal_action_preserves_tableau_columns {g : Game} {action : Action}
    {event : Event} {g' : Game}
    (hinv : GameInv g) (h : applyWithState g action = (g', .ok event)) :
    g'.tableau.length = 7 ∧ ∀ column ∈ g'.tableau, ColumnInv column := by
  have h' := applyWithState_ok_preserves_inv hinv h
  exact ⟨h'.1, h'.2.1⟩

theorem legal_action_preserves_foundations {g : Game} {action : Action}
    {event : Event} {g' : Game}
    (hinv : GameInv g) (h : applyWithState g action = (g', .ok event)) :
    g'.foundations.length = 4 ∧
      ∀ suit : Suit, FoundationPileInv suit (g'.foundationAt suit) := by
  have h' := applyWithState_ok_preserves_inv hinv h
  exact ⟨h'.2.2.1, h'.2.2.2.1⟩

theorem legal_action_preserves_card_conservation {g : Game} {action : Action}
    {event : Event} {g' : Game}
    (hinv : GameInv g) (h : applyWithState g action = (g', .ok event)) :
    g'.allCards.Perm (List.finRange 52) :=
  (applyWithState_ok_preserves_inv hinv h).2.2.2.2

theorem flipLastFaceUp_exposes {column : List TableauCard} {slot : TableauCard}
    (hlast : column.getLast? = some slot) (hdown : slot.faceUp = false) :
    (flipLastFaceUp column).1 = column.dropLast ++ [{ slot with faceUp := true }] ∧
      (flipLastFaceUp column).2 = some slot.card := by
  simp [flipLastFaceUp, hlast, hdown]

theorem legal_tableau_tableau_run_face_up {g : Game} {col dst count : Nat}
    (h : checkMove g (.tableau col) (.tableau dst) count = .ok ()) :
    AllFaceUp ((g.tableauAt col).drop ((g.tableauAt col).length - count)) := by
  rcases checkMove_tableau_tableau_ok_spec h with
    ⟨_, _, _, _, _, hfd, _, _, _⟩
  exact (findFaceDown_none_iff _ _).mp hfd

theorem legal_tableau_foundation_run_face_up {g : Game} {col : Nat} {suit : Suit}
    {count : Nat}
    (h : checkMove g (.tableau col) (.foundation suit) count = .ok ()) :
    AllFaceUp ((g.tableauAt col).drop ((g.tableauAt col).length - count)) := by
  rcases checkMove_tableau_foundation_ok_spec h with
    ⟨_, _, _, hfd, _, _, _⟩
  exact (findFaceDown_none_iff _ _).mp hfd

theorem illegal_face_down_checked {g : Game} {col dst count : Nat}
    (h : checkMove g (.tableau col) (.tableau dst) count = .ok ()) :
    findFaceDown ((g.tableauAt col).length - count)
      ((g.tableauAt col).drop ((g.tableauAt col).length - count)) = none := by
  rcases checkMove_tableau_tableau_ok_spec h with
    ⟨_, _, _, _, _, hfd, _, _, _⟩
  exact hfd
