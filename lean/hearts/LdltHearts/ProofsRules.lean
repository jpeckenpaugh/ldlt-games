import LdltHearts.Basic
import LdltHearts.State
import LdltHearts.Hash
import LdltHearts.View
import LdltHearts.ProofsBasic

/-!
# Card conservation and rule proofs for `ldlt-hearts`

Kernel-checked proofs of card conservation across passing and playing, legal
play soundness/completeness, follow-suit / first-trick / hearts-broken rules,
and trick-winner properties.
-/

namespace LdltHearts

open Game

def HandsDisjoint (hands : Hands) : Prop :=
  ∀ s t c, s ≠ t → c ∈ (hands s).cards → c ∉ (hands t).cards

theorem count_le_of_subset_nodup (a : Card) :
    ∀ (l₁ l₂ : List Card), l₁.Nodup → (∀ c ∈ l₁, c ∈ l₂) →
      List.count a l₁ ≤ List.count a l₂
  | [], _, _, _ => by simp
  | x :: xs, l₂, hnod, hsub => by
      have hxmem : x ∈ l₂ := hsub x (by simp)
      have hnd := List.nodup_cons.mp hnod
      have hxs_sub : ∀ c ∈ xs, c ∈ l₂.erase x := by
        intro c hc
        have hcx : c ≠ x := by
          intro hcx
          apply hnd.1
          have hmem : x ∈ xs := by rw [← hcx]; exact hc
          exact hmem
        have hcl₂ : c ∈ l₂ := hsub c (by simp [hc])
        exact (List.mem_erase_of_ne hcx).mpr hcl₂
      have ih := count_le_of_subset_nodup a xs (l₂.erase x) hnd.2 hxs_sub
      have hcnt := List.count_cons (a := a) (b := x) (l := xs)
      have herase := List.count_erase (a := a) (b := x) (l := l₂)
      have hxbeq : ((x == a) = true) ↔ x = a := beq_iff_eq
      by_cases hxa : x = a
      · have hbx : (x == a) = true := beq_iff_eq.mpr hxa
        have herase' : List.count a (l₂.erase x) = List.count a l₂ - 1 := by
          simp [herase, hbx]
        have hpos0 : 0 < List.count a l₂ :=
          List.count_pos_iff.mpr (by simpa [hxa] using hxmem)
        simp only [List.count_cons, hbx, ite_true]
        omega
      · have hbx : (x == a) = false := by
          cases hb : (x == a) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hb) hxa
        have herase' : List.count a (l₂.erase x) = List.count a l₂ := by
          simp [herase, hbx]
        simp only [List.count_cons, hbx, Bool.false_eq_true, ite_false]
        omega

theorem Hand.count_removeCards_add (h : Hand) (cards : List Card) (a : Card)
    (hsub : ∀ c ∈ cards, c ∈ h.cards) (hnod : cards.Nodup) :
    List.count a (h.removeCards cards).cards + List.count a cards =
      List.count a h.cards := by
  have hc := Hand.count_removeCards h cards a
  have hle := count_le_of_subset_nodup a cards h.cards hnod hsub
  omega

theorem mem_foldl_remove (cards : List Card) :
    ∀ (h : Hand) (c : Card),
      c ∈ (cards.foldl (fun acc x => acc.remove x) h).cards → c ∈ h.cards
  | h, c, hm => by
      match cards with
      | [] => simpa using hm
      | x :: xs =>
          simp only [List.foldl_cons] at hm
          exact List.mem_of_mem_erase (mem_foldl_remove xs (h.remove x) c hm)

theorem Hand.mem_removeCards_of_mem (h : Hand) (cards : List Card) (c : Card)
    (hm : c ∈ (h.removeCards cards).cards) : c ∈ h.cards := by
  unfold Hand.removeCards at hm
  exact mem_foldl_remove cards h c hm

theorem PassDirection.upstream_ne (d : PassDirection) (hdir : d ≠ .hold)
    (s : Seat) : ∀ src, d.upstreamSeat s = some src → src ≠ s := by
  intro src hup
  cases d with
  | hold => exact absurd rfl hdir
  | left =>
      cases s <;> simp [PassDirection.upstreamSeat, Seat.previous] at hup ⊢
      all_goals (rw [← hup]; decide)
  | right =>
      cases s <;> simp [PassDirection.upstreamSeat, Seat.next] at hup ⊢
      all_goals (rw [← hup]; decide)
  | across =>
      cases s <;> simp [PassDirection.upstreamSeat, Seat.across, Seat.next] at hup ⊢
      all_goals (rw [← hup]; decide)

theorem PassDirection.upstream_exists (d : PassDirection) (hdir : d ≠ .hold)
    (s : Seat) : ∃ src, d.upstreamSeat s = some src := by
  cases d <;> simp_all [PassDirection.upstreamSeat]

theorem passDestHand_count (direction : PassDirection) (old : Hands)
    (bySeat : PerSeatCards) (dest src : Seat) (a : Card)
    (hup : direction.upstreamSeat dest = some src)
    (hsrc_ne : src ≠ dest)
    (hLen : ∀ s, (bySeat s).length = 3)
    (hNod : ∀ s, (bySeat s).Nodup)
    (hSub : ∀ s, ∀ c ∈ bySeat s, c ∈ (old s).cards)
    (hHandLen : ∀ s, (old s).len ≤ 13)
    (hDisj : HandsDisjoint old) :
    List.count a (passDestHand direction old bySeat dest).cards =
      List.count a ((old dest).removeCards (bySeat dest)).cards +
        List.count a (bySeat src) := by
  unfold passDestHand
  rw [hup]
  apply count_insertCardsHand
  · intro c hc
    have hc_old_src : c ∈ (old src).cards := hSub src c hc
    have hc_not_dest : c ∉ (old dest).cards := by
      intro hcd
      exact hDisj src dest c hsrc_ne hc_old_src hcd
    intro hc_base
    exact hc_not_dest (Hand.mem_removeCards_of_mem (old dest) (bySeat dest) c hc_base)
  · exact hNod src
  · have hbase_len := Hand.len_removeCards (old dest) (bySeat dest)
      (hSub dest) (hNod dest)
    have hp_len := hLen dest
    have hsrc_len := hLen src
    have hsub_len := List.Nodup.length_le_of_subset (hNod dest)
      (fun c hc => hSub dest c hc)
    have hdest_len : (bySeat dest).length = 3 := hLen dest
    have hle3 : 3 ≤ (old dest).cards.length := by omega
    have hdest_le : (old dest).cards.length ≤ 13 := hHandLen dest
    simp only [Hand.len] at hbase_len ⊢
    omega

def upstreamTotal : PassDirection → Seat → Seat
  | .left, s => s.previous
  | .right, s => s.next
  | .across, s => s.across
  | .hold, s => s

theorem passTransfer_preserves_cardCount
    (direction : PassDirection) (hdir : direction ≠ .hold)
    (old : Hands) (bySeat : PerSeatCards)
    (hLen : ∀ s, (bySeat s).length = 3)
    (hNod : ∀ s, (bySeat s).Nodup)
    (hSub : ∀ s, ∀ c ∈ bySeat s, c ∈ (old s).cards)
    (hHandLen : ∀ s, (old s).len ≤ 13)
    (hDisj : HandsDisjoint old)
    (a : Card) :
    List.count a
        (Seat.all.flatMap fun s => (passDestHand direction old bySeat s).cards) =
      List.count a (Seat.all.flatMap fun s => (old s).cards) := by
  have hup : ∀ s, PassDirection.upstreamSeat direction s =
      some (upstreamTotal direction s) := by
    intro s
    cases direction with
    | hold => exact absurd rfl hdir
    | left => rfl
    | right => rfl
    | across => rfl
  have hne : ∀ s, upstreamTotal direction s ≠ s := by
    intro s
    cases direction with
    | hold => exact absurd rfl hdir
    | left => cases s <;> decide
    | right => cases s <;> decide
    | across => cases s <;> decide
  have hdest : ∀ s, List.count a (passDestHand direction old bySeat s).cards =
      List.count a ((old s).removeCards (bySeat s)).cards +
        List.count a (bySeat (upstreamTotal direction s)) := by
    intro s
    exact passDestHand_count direction old bySeat s (upstreamTotal direction s) a (hup s) (hne s)
      hLen hNod hSub hHandLen hDisj
  have hbase : ∀ s, List.count a ((old s).removeCards (bySeat s)).cards +
      List.count a (bySeat s) = List.count a (old s).cards := by
    intro s
    exact Hand.count_removeCards_add (old s) (bySeat s) a (hSub s) (hNod s)
  have h0 := hdest .zero
  have h1 := hdest .one
  have h2 := hdest .two
  have h3 := hdest .three
  have hb0 := hbase .zero
  have hb1 := hbase .one
  have hb2 := hbase .two
  have hb3 := hbase .three
  simp only [List.count_flatMap, Seat.all, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Function.comp_apply]
  rw [h0, h1, h2, h3]
  cases direction with
  | hold => exact absurd rfl hdir
  | left =>
      simp only [upstreamTotal, Seat.previous] at h0 h1 h2 h3 ⊢
      omega
  | right =>
      simp only [upstreamTotal, Seat.next] at h0 h1 h2 h3 ⊢
      omega
  | across =>
      simp only [upstreamTotal, Seat.across, Seat.next] at h0 h1 h2 h3 ⊢
      omega


theorem betterPlay_suit (ledSuit : Suit) (win p : TrickPlay)
    (hwin : cardSuit win.card = ledSuit) :
    cardSuit (betterPlay ledSuit win p).card = ledSuit := by
  unfold betterPlay
  split
  · rename_i hcond
    by_cases hs : cardSuit p.card = ledSuit
    · exact hs
    · have hfalse : (cardSuit p.card == ledSuit) = false := by
        cases hb : (cardSuit p.card == ledSuit) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hb) hs
      simp [hfalse] at hcond
  · exact hwin

theorem betterPlay_rank_ge (ledSuit : Suit) (win p : TrickPlay) :
    cardRank win.card ≤ cardRank (betterPlay ledSuit win p).card := by
  unfold betterPlay
  split
  · rename_i hcond
    have hgt : cardRank p.card > cardRank win.card := by
      by_cases h1 : (cardSuit p.card == ledSuit) = true
      · have h2 : decide (cardRank p.card > cardRank win.card) = true := by
          simpa [h1] using hcond
        exact of_decide_eq_true h2
      · have hfalse : (cardSuit p.card == ledSuit &&
            decide (cardRank p.card > cardRank win.card)) = false := by
          simp [h1]
        simp [hfalse] at hcond
    omega
  · exact Nat.le_refl _

theorem trickWinnerAux_spec (ledSuit : Suit) (win : TrickPlay) (rest : List TrickPlay)
    (hwin : cardSuit win.card = ledSuit) :
    let w := trickWinnerAux ledSuit win rest
    cardSuit w.card = ledSuit ∧
    w.player ∈ win.player :: rest.map (fun p => p.player) ∧
    cardRank win.card ≤ cardRank w.card ∧
    (∀ p ∈ win :: rest, cardSuit p.card = ledSuit → cardRank p.card ≤ cardRank w.card) := by
  induction rest generalizing win with
  | nil =>
      simp [trickWinnerAux, hwin]
  | cons p ps ih =>
      unfold trickWinnerAux
      let win' := betterPlay ledSuit win p
      have hwin' : cardSuit win'.card = ledSuit := betterPlay_suit ledSuit win p hwin
      have hrank_mono : cardRank win.card ≤ cardRank win'.card :=
        betterPlay_rank_ge ledSuit win p
      have ih' := ih win' hwin'
      change (let w := trickWinnerAux ledSuit win' ps;
        cardSuit w.card = ledSuit ∧
        w.player ∈ win.player :: p.player :: ps.map (fun q => q.player) ∧
        cardRank win.card ≤ cardRank w.card ∧
        (∀ q ∈ win :: p :: ps, cardSuit q.card = ledSuit → cardRank q.card ≤ cardRank w.card))
      refine ⟨ih'.1, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp ih'.2.1 with hsame | hrest
        · by_cases hcond : (cardSuit p.card == ledSuit &&
              decide (cardRank p.card > cardRank win.card)) = true
          · have heq : win' = p := by unfold win' betterPlay; simp [hcond]
            rw [heq] at hsame ⊢
            simp [hsame]
          · have heq : win' = win := by unfold win' betterPlay; simp [hcond]
            rw [heq] at hsame ⊢
            simp [hsame]
        · simp [hrest]
      · exact Nat.le_trans hrank_mono ih'.2.2.1
      · intro r hr hrs
        rcases List.mem_cons.mp hr with hr_win | hr'
        · rw [hr_win]
          exact Nat.le_trans hrank_mono ih'.2.2.1
        · rcases List.mem_cons.mp hr' with hr_p | hr_ps
          · rw [hr_p] at hrs ⊢
            by_cases hcond : (cardSuit p.card == ledSuit &&
                decide (cardRank p.card > cardRank win.card)) = true
            · have heq : win' = p := by unfold win' betterPlay; simp [hcond]
              have h := ih'.2.2.1
              rw [heq] at h ⊢
              exact h
            · have heq : win' = win := by unfold win' betterPlay; simp [hcond]
              have hle_pw : cardRank p.card ≤ cardRank win.card := by
                have hsuit_eq : cardSuit p.card = ledSuit := hrs
                have hbeq : (cardSuit p.card == ledSuit) = true := beq_iff_eq.mpr hsuit_eq
                by_cases hgt : cardRank p.card > cardRank win.card
                · have hdt : decide (cardRank p.card > cardRank win.card) = true :=
                    decide_eq_true hgt
                  have htrue : (cardSuit p.card == ledSuit &&
                      decide (cardRank p.card > cardRank win.card)) = true := by
                    simp [hbeq, hdt]
                  exact absurd htrue hcond
                · omega
              have h := ih'.2.2.1
              rw [heq] at h ⊢
              omega
          · exact ih'.2.2.2 r (by simp [hr_ps]) hrs

theorem trickWinner_card_suit (p : TrickPlay) (ps : List TrickPlay) :
    let w := trickWinnerAux (cardSuit p.card) p ps
    cardSuit w.card = cardSuit p.card :=
  (trickWinnerAux_spec (cardSuit p.card) p ps rfl).1

theorem trickWinner_mem_players (p : TrickPlay) (ps : List TrickPlay) :
    let w := trickWinnerAux (cardSuit p.card) p ps
    w.player ∈ p.player :: ps.map (fun q => q.player) :=
  (trickWinnerAux_spec (cardSuit p.card) p ps rfl).2.1

theorem trickWinner_max_rank (p : TrickPlay) (ps : List TrickPlay)
    (q : TrickPlay) (hq : q ∈ p :: ps) (hsuit : cardSuit q.card = cardSuit p.card) :
    cardRank q.card ≤
      cardRank (trickWinnerAux (cardSuit p.card) p ps).card :=
  (trickWinnerAux_spec (cardSuit p.card) p ps rfl).2.2.2 q hq hsuit

theorem validatePlay_follow_suit (g : Game) (actor : Seat) (card : Card)
    (leading : TrickPlay)
    (hlead : g.currentTrick.first? = some leading)
    (hhas : Game.hasSuit (g.hand actor) (cardSuit leading.card) = true)
    (hvalid : g.validatePlay actor card = none) :
    cardSuit card = cardSuit leading.card := by
  unfold Game.validatePlay at hvalid
  rw [hlead] at hvalid
  simp only [hhas, ite_true] at hvalid
  by_cases hsu : cardSuit card = cardSuit leading.card
  · exact hsu
  · have hne : (cardSuit card != cardSuit leading.card) = true :=
      bne_iff_ne.mpr hsu
    simp [hne] at hvalid

theorem validatePlay_void_first_trick_point (g : Game) (actor : Seat) (card : Card)
    (leading : TrickPlay)
    (hlead : g.currentTrick.first? = some leading)
    (hvoid : Game.hasSuit (g.hand actor) (cardSuit leading.card) = false)
    (hfirst : g.trickHistory.isEmpty = true)
    (hpoint : isPointCard card = true)
    (hnonpoint : Game.hasNonPointCard (g.hand actor) = true) :
    g.validatePlay actor card = some (.firstTrickPointCard actor card) := by
  unfold Game.validatePlay
  rw [hlead]
  simp only [hvoid, Bool.false_eq_true, ite_false, hfirst, hpoint, hnonpoint,
    Bool.and_self, ite_true]

theorem validatePlay_leading_heart_unbroken (g : Game) (actor : Seat) (card : Card)
    (hlead : g.currentTrick.first? = none)
    (hheart : cardSuit card = .hearts)
    (hbroken : g.heartsBroken = false)
    (hnonheart : Game.hasNonHeart (g.hand actor) = true) :
    g.validatePlay actor card = some (.heartsNotBroken actor card) := by
  unfold Game.validatePlay
  rw [hlead]
  rw [hheart]
  have hbeq : (Suit.hearts == Suit.hearts) = true := by decide
  simp [hbeq, hbroken, hnonheart]

theorem validatePlay_leading_queen_first_trick (g : Game) (actor : Seat)
    (hlead : g.currentTrick.first? = none)
    (hfirst : g.trickHistory.isEmpty = true)
    (hnon : Game.hasNonPointCard (g.hand actor) = true) :
    g.validatePlay actor QUEEN_OF_SPADES =
      some (.firstTrickPointCard actor QUEEN_OF_SPADES) := by
  unfold Game.validatePlay
  rw [hlead]
  have hsuit : cardSuit QUEEN_OF_SPADES = .spades := by decide
  have hneq : (Suit.spades == Suit.hearts) = false := by decide
  have hnil : g.trickHistory = [] := by simpa using hfirst
  have hpoint : isPointCard QUEEN_OF_SPADES = true := by decide
  simp [hsuit, hneq, hnil, hnon, hpoint]

theorem mem_legalMovesFor_playing_iff (g : Game) (seat : Seat) (action : Action)
    (hnotover : g.isMatchOver = false) (hcur : g.currentPlayer = some seat)
    (hphase : g.phase = .playing) :
    action ∈ g.legalMovesFor seat ↔
      ∃ card, action = .playCard card ∧ card ∈ (g.hand seat).cards ∧
        g.validatePlay seat card = none := by
  unfold Game.legalMovesFor
  have hself : (some seat != some seat) = false := by cases seat <;> rfl
  simp only [hnotover, hcur, hphase, Bool.false_eq_true, Bool.false_or, ite_false,
    hself, List.mem_map, List.mem_filter, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨a, ⟨ha, hv⟩, hpa⟩
    exact ⟨a, hpa.symm, ha, hv⟩
  · rintro ⟨a, hpa, ha, hv⟩
    exact ⟨a, ⟨ha, hv⟩, hpa.symm⟩

end LdltHearts
