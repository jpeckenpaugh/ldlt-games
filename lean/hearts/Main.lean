import Std
import LdltHearts

/-!
# Rust/Lean conformance oracle for `ldlt-hearts`

Emits a deterministic report over golden seeded deals and hashes, pass
rotation/atomic transfer, legal move order, play restrictions/tricks, scoring
and match end, rejection immutability, scripted hands, and masked views.
`rust_conformance/src/main.rs` emits the exact same report directly from the
Rust crate; `check_conformance.sh` diffs them byte for byte.
-/

open LdltHearts

namespace HeartsConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def seatStr (s : Seat) : String := s.name

def optSeatStr : Option Seat → String
  | none => "-"
  | some s => seatStr s

def optSeatLower : Option Seat → String
  | none => "-"
  | some s => s.name.toLower

def natListStr (xs : List Nat) : String :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.map toString)

def cardListStr (cs : List Card) : String :=
  if cs.isEmpty then "-" else String.intercalate "," (cs.map cardName)

def optCardListStr : Option (List Card) → String
  | none => "-"
  | some cs => cardListStr cs

def seatScoresStr (f : Seat → Nat) : String :=
  s!"{f .zero},{f .one},{f .two},{f .three}"

def seatBoolsStr (f : Seat → Bool) : String :=
  s!"{boolStr (f .zero)},{boolStr (f .one)},{boolStr (f .two)},{boolStr (f .three)}"

def handsStr (g : Game) : String :=
  String.intercalate ";"
    (Seat.all.map fun s => cardListStr (g.hand s).cards)

def passedStr (g : Game) : String :=
  match g.passedCards with
  | none => "-"
  | some p => String.intercalate ";"
      (Seat.all.map fun s => cardListStr (p.cardsFor s))

def actionStr : Action → String
  | .pass a b c => s!"pass({cardName a},{cardName b},{cardName c})"
  | .playCard c => s!"play({cardName c})"

def legalStr (ms : List Action) : String :=
  if ms.isEmpty then "-" else String.intercalate ";" (ms.map actionStr)

def eventStr (ev : Event) : String :=
  s!"actor={seatStr ev.actor}|action={actionStr ev.action}|before={ev.phaseBefore.asString}|after={ev.phaseAfter.asString}|trickWinner={optSeatStr ev.trickWinner}|trickPoints={(match ev.trickPoints with | none => "-" | some p => toString p)}|hasResult={boolStr ev.handResult.isSome}|over={boolStr ev.matchOver}|winner={optSeatStr ev.winner}"

def resultStr (r : HandResult) : String :=
  s!"hand={r.handNumber}|points={seatScoresStr r.pointsTaken}|deltas={seatScoresStr r.scoreDeltas}|shooter={optSeatLower r.shooter}|scores={seatScoresStr r.scores}|over={boolStr r.matchOver}|winner={optSeatLower r.winner}"

def resultOptStr : Option HandResult → String
  | none => "-"
  | some r => resultStr r

def configStr (c : Config) : String :=
  s!"seed={c.seed}|dealer={c.dealer.name.toLower}|win={c.winningScore}|passing={boolStr c.passingEnabled}|first={c.firstPassDirection.asString}|max={c.maxHands}|moon={c.moonRule.asString}"

def gameKey (g : Game) : String :=
  s!"hand={g.handNumber}|seed={g.seed}|phase={g.phase.asString}|dealer={g.dealer.name.toLower}|leader={optSeatLower g.leader}|cur={optSeatLower g.currentPlayer}|dir={g.passDirection.asString}|broken={boolStr g.heartsBroken}|scores={seatScoresStr g.scores}|tricks={seatScoresStr g.tricksWon}|points={seatScoresStr g.pointsTaken}|hands={handsStr g}|submitted={seatBoolsStr g.passSubmitted}|pending={String.intercalate "," (Seat.all.map fun s => optCardListStr (g.pendingPass s))}|passed={passedStr g}|trickLen={g.currentTrick.plays.length}|hist={g.trickHistory.length}|result={resultOptStr g.handResult}|over={boolStr g.isMatchOver}|winner={optSeatLower g.winner}|hash={hexU64 g.stateHash}"

def rejectStr : Except IllegalMove α → String
  | .ok _ => "ok"
  | .error e => e.asString

def dealRejectStr : Except DealError α → String
  | .ok _ => "ok"
  | .error e => e.asString

def applyError (g : Game) (a : Action) : String × Bool :=
  let res := finishTransition g a
  let h0 := g.stateHash
  let h1 := res.1.stateHash
  match res.2 with
  | .ok _ => ("ok", h0 == h1)
  | .error e => (e.asString, h0 == h1)

def applyAsError (g : Game) (s : Seat) (a : Action) : String × Bool :=
  let res := finishTransitionAs g s a
  let h0 := g.stateHash
  let h1 := res.1.stateHash
  match res.2 with
  | .ok _ => ("ok", h0 == h1)
  | .error e => (e.asString, h0 == h1)

def mkCard (n : Nat) : Card := ⟨n % 52, Nat.mod_lt n (by decide)⟩

def suitHands : List (List Card) :=
  (List.range 4).map fun s =>
    (List.range 13).map fun r => mkCard (s * 13 + r)

def permFromHands (hs : List (List Card)) : List Card :=
  (List.range 13).flatMap fun r =>
    (List.range 4).map fun s =>
      ((hs.getD s []).getD r defaultCard)

def suitBlockPerm : List Card := permFromHands suitHands

def replaceInHand (fromCard toCard : Card) (hand : List Card) : List Card :=
  hand.map fun c => if c = fromCard then toCard else c

def swapHandsAux (s1 c1 s2 c2 : Nat) (idx : Nat) : List (List Card) → List (List Card)
  | [] => []
  | hand :: rest =>
      let hand' :=
        if idx = s1 then replaceInHand (mkCard c1) (mkCard c2) hand
        else if idx = s2 then replaceInHand (mkCard c2) (mkCard c1) hand
        else hand
      hand' :: swapHandsAux s1 c1 s2 c2 (idx + 1) rest

def swapHands (hs : List (List Card)) (s1 c1 s2 c2 : Nat) : List (List Card) :=
  swapHandsAux s1 c1 s2 c2 0 hs

def strContains (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def eventStrOf : Except IllegalMove Event → String
  | .ok ev => eventStr ev
  | .error e => "err:" ++ e.asString

def gameWithHands (cfg : Config) (hs : List (List Card)) : Game :=
  match Game.newWithPermutation cfg (permFromHands hs) with
  | .ok g => g
  | .error _ => Game.new cfg

def passFirstThree (g : Game) : Game × Bool :=
  match g.currentPlayer with
  | none => (g, false)
  | some s =>
      match (g.hand s).cards with
      | a :: b :: c :: _ =>
          match Game.passCards g s a b c with
          | .ok g' => (g', true)
          | .error _ => (g, false)
      | _ => (g, false)

partial def passAllFirstThree (fuel : Nat) (g : Game) : Game :=
  match fuel with
  | 0 => g
  | fuel + 1 =>
      if g.phase == .passing then
        let (g', ok) := passFirstThree g
        if ok then passAllFirstThree fuel g' else g
      else g

partial def autoPlayLoop (fuel : Nat) (g : Game) (steps : Nat) : Game × Nat :=
  match fuel with
  | 0 => (g, steps)
  | fuel + 1 =>
      if g.phase == .handComplete || g.isMatchOver then (g, steps)
      else
        match g.legalMoves with
        | [] => (g, steps)
        | a :: _ =>
            let res := finishTransition g a
            match res.2 with
            | .ok _ => autoPlayLoop fuel res.1 (steps + 1)
            | .error _ => (g, steps)

def autoPlay (g : Game) : Game × Nat := autoPlayLoop 200 g 0

def playCard (g : Game) (s : Seat) (c : Card) : Game × Except IllegalMove Event :=
  finishTransition g (.playCard c)

def passCards (g : Game) (s : Seat) (a b c : Card) : Game × Except IllegalMove Event :=
  finishTransition g (.pass a b c)

def viewKey (g : Game) (v : Seat) : String :=
  let mv := g.maskedView v
  let pending := match mv.viewerPendingPass with | none => "-" | some cs => cardListStr cs
  let passed := match mv.passedCards with
    | none => "-"
    | some p => String.intercalate ";" (Seat.all.map fun s => cardListStr (p.cardsFor s))
  s!"viewer={seatStr v}|phase={mv.phase.asString}|dealer={mv.dealer.name.toLower}|leader={optSeatLower mv.leader}|cur={optSeatLower mv.currentPlayer}|handNo={mv.handNumber}|passing={boolStr mv.passingEnabled}|dir={mv.passDirection.asString}|submitted={seatBoolsStr mv.passSubmitted}|pending={pending}|scores={seatScoresStr mv.scores}|tricks={seatScoresStr mv.tricksWon}|points={seatScoresStr mv.pointsTaken}|broken={boolStr mv.heartsBroken}|counts={seatScoresStr mv.handCounts}|hand={cardListStr mv.viewerHand.cards}|passed={passed}|legalCount={mv.legalMoves.length}|trickLen={mv.currentTrick.plays.length}|hist={mv.trickHistory.length}|hasResult={boolStr mv.handResult.isSome}|over={boolStr mv.isMatchOver}|winner={optSeatLower mv.winner}"

def viewPublicCards (g : Game) (v : Seat) : List Card :=
  let mv := g.maskedView v
  mv.viewerHand.cards ++
  (match mv.viewerPendingPass with | none => [] | some cs => cs) ++
  (match mv.passedCards with
   | none => []
   | some p => Seat.all.flatMap fun s => p.cardsFor s) ++
  mv.currentTrick.plays.map (fun p => p.card) ++
  mv.trickHistory.flatMap (fun r => r.plays.map fun p => p.card) ++
  mv.legalMoves.flatMap (fun a =>
    match a with | .pass a b c => [a, b, c] | .playCard c => [c])

def viewHiddenCards (g : Game) (v : Seat) : List Card :=
  Seat.all.flatMap fun s =>
    if s = v then []
    else (g.hand s).cards ++
      (match g.pendingPass s with | none => [] | some cs => cs)

def viewLeakCount (g : Game) (v : Seat) : Nat :=
  let publicCards := viewPublicCards g v
  let passedPublic := match g.passedCards with
    | none => []
    | some p => Seat.all.flatMap fun s => p.cardsFor s
  let debug := viewKey g v
  ((viewHiddenCards g v).filter (fun c =>
    !passedPublic.contains c &&
      (publicCards.contains c || strContains debug (cardName c)))).length

def viewLine (label : String) (g : Game) (v : Seat) : String :=
  let debug := viewKey g v
  s!"{label}|{viewKey g v}|leaks={viewLeakCount g v}|debug_no_seed={boolStr (!strContains debug "seed")}|debug_no_rng={boolStr (!strContains debug "rng")}"

def printAllViews (label : String) (g : Game) : List String :=
  Seat.all.map fun v => viewLine label g v

def configVariantLines : List (String × Config) :=
  [("default_seed0", Config.new 0),
   ("seed1", Config.new 1),
   ("dealer_one", (Config.new 0).withDealer .one),
   ("win50", (Config.new 0).withWinningScore 50),
   ("win0_normalized", (Config.new 0).withWinningScore 0),
   ("win1", (Config.new 0).withWinningScore 1),
   ("pass_disabled", (Config.new 0).withPassingEnabled false),
   ("first_right", (Config.new 0).withFirstPassDirection .right),
   ("first_hold", (Config.new 0).withFirstPassDirection .hold),
   ("max5", (Config.new 0).withMaxHands 5),
   ("moon_shooter", (Config.new 0).withMoonRule .addToShooter)]

def goldenDealLines : List String :=
  [0, 9, 42].flatMap fun seed =>
    let p := (shuffledPermutation seed).map Fin.val
    let g := Game.new (Config.new seed)
    [s!"deal seed={seed}|len={p.length}|first={natListStr (p.take 8)}|last={natListStr (p.drop 44)}",
     s!"initial seed={seed}|config={configStr g.config}|{gameKey g}"]

def passingLines : List String :=
  let baseCfg := Config.new 0
  -- initial state of each rotation direction
  let dirInit := PassDirection.all.flatMap fun d =>
    let g := gameWithHands (baseCfg.withFirstPassDirection d) suitHands
    let legal := g.legalMoves
    [s!"pass_init dir={d.asString}|{gameKey g}|legalCount={legal.length}|legalHead={(match legal with | [] => "-" | a :: _ => actionStr a)}|legalTail={(match legal.getLast? with | none => "-" | some a => actionStr a)}"]
  -- full 286 pass legal move list for Left initial state
  let left0 := gameWithHands (baseCfg.withFirstPassDirection .left) suitHands
  let leftLegal := left0.legalMoves
  let passLegalLine := s!"pass_legal_list dir=left|count={leftLegal.length}|moves={legalStr leftLegal}"
  -- transfer for each non-Hold direction; report intermediate and final
  let transferLines := [PassDirection.left, PassDirection.right, PassDirection.across].flatMap fun d =>
    let g0 := gameWithHands (baseCfg.withFirstPassDirection d) suitHands
    let (g1, _) := passFirstThree g0
    let mid := s!"pass_step dir={d.asString}|step=1|{gameKey g1}|pending1={optCardListStr (g1.pendingPass .one)}"
    let (g2, _) := passFirstThree g1
    let (g3, _) := passFirstThree g2
    let (g4, _) := passFirstThree g3
    [mid,
     s!"pass_step dir={d.asString}|step=2|submitted={seatBoolsStr g2.passSubmitted}|passed={passedStr g2}|pending2={optCardListStr (g2.pendingPass .two)}",
     s!"pass_step dir={d.asString}|step=3|submitted={seatBoolsStr g3.passSubmitted}|passed={passedStr g3}|pending3={optCardListStr (g3.pendingPass .three)}",
     s!"pass_final dir={d.asString}|{gameKey g4}|passedsrc={passedStr g4}"]
  -- Hold / disabled
  let holdGame := gameWithHands (baseCfg.withFirstPassDirection .hold) suitHands
  let disabledGame := gameWithHands ((Config.new 0).withPassingEnabled false) suitHands
  let holdLines := [
    s!"hold_direct|{gameKey holdGame}|legalCount={holdGame.legalMoves.length}",
    s!"passing_disabled|{gameKey disabledGame}|legalCount={disabledGame.legalMoves.length}"]
  -- atomic transfer privacy/rejection
  let afterOne := (passFirstThree left0).1
  let beforeHash := afterOne.stateHash
  let badPass := applyError afterOne (.pass (mkCard 13) (mkCard 26) (mkCard 27))
  let cardNotHeld := s!"atomic_privacy|cur={optSeatStr afterOne.currentPlayer}|pending1={optCardListStr (afterOne.pendingPass .one)}|pending2={optCardListStr (afterOne.pendingPass .two)}|passed={passedStr afterOne}|hand1Has2D={boolStr ((afterOne.hand .one).contains (mkCard 13))}|hand2Len={(afterOne.hand .two).len}|rejectCardFromOther={badPass.1}|unchanged={boolStr badPass.2}"
  dirInit ++ [passLegalLine] ++ transferLines ++ holdLines ++ [cardNotHeld]

def restrictionLines : List String :=
  let noPass := (Config.new 0).withPassingEnabled false
  -- fixture 1: first trick points and follow suit
  let h1 := swapHands (swapHands suitHands 1 13 2 38) 1 14 3 49
  let g0 := gameWithHands noPass h1
  let legal0 := g0.legalMoves
  let ahReject := applyError g0 (.playCard (mkCard 38))
  let qsReject := applyError g0 (.playCard (mkCard 49))
  let (g1, e1) := playCard g0 .one (mkCard 15)
  let legal1 := g1.legalMoves
  let heartReject := applyError g1 (.playCard (mkCard 26))
  let (g2, e2) := playCard g1 .two (mkCard 13)
  let legal2 := g2.legalMoves
  let (g3, e3) := playCard g2 .three (mkCard 14)
  let legal3 := g3.legalMoves
  let (g4, e4) := playCard g3 .zero (mkCard 0)
  let f1 := [
    s!"first_trick_points_init|{gameKey g0}|legal={legalStr legal0}|legalCount={legal0.length}",
    s!"first_trick_points_reject_heart|err={ahReject.1}|unchanged={boolStr ahReject.2}",
    s!"first_trick_points_reject_qs|err={qsReject.1}|unchanged={boolStr qsReject.2}",
    s!"first_trick_points_play4d|{eventStrOf e1}",
    s!"first_trick_points_follow2|legal={legalStr legal1}|rejectHeart={heartReject.1}|unchanged={boolStr heartReject.2}",
    s!"first_trick_points_play2d|{eventStrOf e2}",
    s!"first_trick_points_follow3|legal={legalStr legal2}",
    s!"first_trick_points_play3d|{eventStrOf e3}",
    s!"first_trick_points_seat0|legalCount={legal3.length}",
    s!"first_trick_points_trick1|{eventStrOf e4}|{gameKey g4}"]
  -- fixture 2: follow suit + QS scoring second trick
  let h2 := swapHands suitHands 1 13 0 0
  let ga := gameWithHands noPass h2
  let (gb, ea1) := playCard ga .one (mkCard 0)
  let (gc, ea2) := playCard gb .two (mkCard 26)
  let legalB := gb.legalMoves
  let legalC := gc.legalMoves
  let (gd, ea3) := playCard gc .three (mkCard 51)
  let legalD := gd.legalMoves
  let followReject := applyError gd (.playCard (mkCard 13))
  let (ge, ea4) := playCard gd .zero (mkCard 12)
  let f2 := [
    s!"follow_suit_lead2c|{eventStrOf ea1}",
    s!"follow_suit_hearts_only|legalCount={legalB.length}|play2h={eventStrOf ea2}",
    s!"follow_suit_qs_legal|legalCount={legalC.length}|hasQS={boolStr (legalC.contains (.playCard (mkCard 49)))}|playAS={eventStrOf ea3}",
    s!"follow_suit_seat0|legal={legalStr legalD}|reject2D={followReject.1}|unchanged={boolStr followReject.2}",
    s!"follow_suit_trick|{eventStrOf ea4}|{gameKey ge}"]
  -- fixture 3: hearts-only lead and broken flag
  let h3 := [suitHands.getD 0 [], suitHands.getD 2 [], suitHands.getD 3 [], suitHands.getD 1 []]
  let gh := gameWithHands noPass h3
  let gh1 := gh
  let (gh2, eh1) := playCard gh1 .one (mkCard 26)
  let legalh2 := gh2.legalMoves
  let f3 := [
    s!"hearts_only_init|{gameKey gh1}|legalCount={gh1.legalMoves.length}",
    s!"hearts_only_lead2h|{eventStrOf eh1}|{gameKey gh2}|nextLegalCount={legalh2.length}|qsLegal={boolStr (legalh2.contains (.playCard (mkCard 49)))}"]
  -- fixture 4: two tricks heart + QS points
  let gt0 := gameWithHands noPass suitHands
  let (gt1, et1) := playCard gt0 .one (mkCard 25)
  let (gt2, et2) := playCard gt1 .two (mkCard 38)
  let (gt3, et3) := playCard gt2 .three (mkCard 39)
  let (gt4, et4) := playCard gt3 .zero (mkCard 0)
  let (gt5, et5) := playCard gt4 .one (mkCard 24)
  let (gt6, et6) := playCard gt5 .two (mkCard 26)
  let (gt7, et7) := playCard gt6 .three (mkCard 49)
  let (gt8, et8) := playCard gt7 .zero (mkCard 1)
  let f4 := [
    s!"trick_points_trick1|{eventStrOf et4}|{gameKey gt4}",
    s!"trick_points_trick2|{eventStrOf et8}|{gameKey gt8}"]
  f1 ++ f2 ++ f3 ++ f4

def scoringLines : List String :=
  let noPass := (Config.new 0).withPassingEnabled false
  let suitMoon := gameWithHands noPass suitHands
  let (suitDone, steps) := autoPlay suitMoon
  let moonLine := s!"moon_default|steps={steps}|result={resultOptStr suitDone.handResult}|{gameKey suitDone}|historyPoints={(suitDone.trickHistory.foldl (fun acc r => acc + r.points) 0)}|legalCount={suitDone.legalMoves.length}"
  let shooterCfg := noPass.withWinningScore 26 |>.withMoonRule .addToShooter
  let shooterStart := gameWithHands shooterCfg suitHands
  let (shooterDone, steps2) := autoPlay shooterStart
  let shooterLine := s!"moon_shooter|steps={steps2}|result={resultOptStr shooterDone.handResult}|{gameKey shooterDone}"
  -- normal non-moon seed scan
  let rec findNormal (seed : Nat) : Nat :=
    if seed ≥ 32 then 0
    else
      let g := Game.new ((Config.new seed).withPassingEnabled false)
      let (gd, _) := autoPlay g
      match gd.handResult with
      | some r => if r.shooter.isNone then seed else findNormal (seed + 1)
      | none => findNormal (seed + 1)
  let normalSeed := findNormal 0
  let normalCfg := (Config.new normalSeed).withPassingEnabled false
  let normalStart := Game.new normalCfg
  let (normalDone, normalSteps) := autoPlay normalStart
  let normalLine := s!"normal_seed={normalSeed}|steps={normalSteps}|result={resultOptStr normalDone.handResult}|{gameKey normalDone}"
  -- replay determinism from checkpoint
  let (ck, _) := autoPlayLoop 10 normalStart 0
  let (ckA, _) := autoPlayLoop 10 ck 0
  let (ckB, _) := autoPlayLoop 10 ck 0
  let replayLine := s!"replay|checkpoint={hexU64 ck.stateHash}|a={hexU64 ckA.stateHash}|b={hexU64 ckB.stateHash}|equal={boolStr (ckA.stateHash == ckB.stateHash)}"
  -- multi-hand with AddToOpponents and match end
  let multiCfg := noPass.withWinningScore 30
  let mh0 := gameWithHands multiCfg suitHands
  let (mh1, _) := autoPlay mh0
  let mh1Line := s!"multi_hand1|result={resultOptStr mh1.handResult}|{gameKey mh1}"
  let afterPass1 := match Game.startNextHandWithPermutation mh1 suitBlockPerm with
    | .ok g => g
    | .error _ => mh1
  let (mh2, _) := autoPlay afterPass1
  let mh2Line := s!"multi_hand2|result={resultOptStr mh2.handResult}|{gameKey mh2}"
  let overRejects := [
    s!"match_over_reject_apply={ (applyError mh2 (.playCard (mkCard 13))).1 }|unchanged={boolStr (applyError mh2 (.playCard (mkCard 13))).2}",
    s!"match_over_reject_apply_as={ (applyAsError mh2 .zero (.playCard (mkCard 0))).1 }|unchanged={boolStr (applyAsError mh2 .zero (.playCard (mkCard 0))).2}",
    s!"match_over_reject_start_next={rejectStr (Game.startNextHand mh2 99)}",
    s!"match_over_reject_start_next_perm={dealRejectStr (Game.startNextHandWithPermutation mh2 suitBlockPerm)}",
    s!"match_over_reject_deal_perm={dealRejectStr (Game.dealWithPermutation mh2 suitBlockPerm)}",
    s!"match_over_legal_count={mh2.legalMoves.length}"]
  -- max hands limit
  let limCfg := noPass.withWinningScore 100 |>.withMaxHands 1
  let limStart := gameWithHands limCfg suitHands
  let (limDone, _) := autoPlay limStart
  let limLine := s!"max_hands_1|result={resultOptStr limDone.handResult}|{gameKey limDone}"
  [moonLine, shooterLine, normalLine, replayLine, mh1Line, mh2Line, limLine] ++ overRejects

def rejectLines : List String :=
  let base := gameWithHands (Config.new 0) suitHands
  let h0 := base.stateHash
  let r1 := applyError base (.playCard (mkCard 13))
  let r2 := applyAsError base .zero (.pass (mkCard 0) (mkCard 1) (mkCard 2))
  let r3 := applyError base (.pass (mkCard 13) (mkCard 13) (mkCard 14))
  let r4 := applyError base (.pass (mkCard 13) (mkCard 14) (mkCard 0))
  let r5 := rejectStr (Game.startNextHand base 1)
  let r6 := dealRejectStr (Game.startNextHandWithPermutation base suitBlockPerm)
  let rr := [
    s!"reject_initial|{gameKey base}",
    s!"reject_passing_playCard={r1.1}|unchanged={boolStr r1.2}",
    s!"reject_passing_not_your_turn={r2.1}|unchanged={boolStr r2.2}",
    s!"reject_passing_duplicate={r3.1}|unchanged={boolStr r3.2}",
    s!"reject_passing_card_not_in_hand={r4.1}|unchanged={boolStr r4.2}",
    s!"reject_start_next_in_progress={r5}",
    s!"reject_start_next_perm_in_progress={r6}",
    s!"reject_initial_hash_unchanged={boolStr (base.stateHash == h0)}|hash={hexU64 h0}"]
  let afterPass := passAllFirstThree 4 base
  let p0 := afterPass.stateHash
  let p1 := applyError afterPass (.pass (mkCard 39) (mkCard 40) (mkCard 41))
  let p2 := applyAsError afterPass .two (.playCard (mkCard 13))
  let p3 := applyError afterPass (.playCard (mkCard 38))
  let rp := [
    s!"reject_playing_after_pass|{gameKey afterPass}",
    s!"reject_playing_pass_action={p1.1}|unchanged={boolStr p1.2}",
    s!"reject_playing_not_your_turn={p2.1}|unchanged={boolStr p2.2}",
    s!"reject_playing_card_not_in_hand={p3.1}|unchanged={boolStr p3.2}",
    s!"reject_playing_hash_unchanged={boolStr (afterPass.stateHash == p0)}"]
  let (handDone, _) := autoPlay (gameWithHands ((Config.new 0).withPassingEnabled false) suitHands)
  let hd0 := handDone.stateHash
  let hr1 := applyError handDone (.playCard (mkCard 13))
  let hr2 := applyAsError handDone .zero (.pass (mkCard 0) (mkCard 1) (mkCard 2))
  let next := match Game.startNextHand handDone 7 with | .ok g => g | .error _ => handDone
  let dupPerm := suitBlockPerm.set 0 (mkCard 1)
  let rd := Game.dealWithPermutation next dupPerm
  let rdBefore := next.stateHash
  let rdAfter := match rd with | .ok g => g.stateHash | .error _ => next.stateHash
  let rh := [
    s!"reject_hand_complete|{gameKey handDone}",
    s!"reject_hand_complete_apply={hr1.1}|unchanged={boolStr hr1.2}",
    s!"reject_hand_complete_apply_as={hr2.1}|unchanged={boolStr hr2.2}",
    s!"after_start_next_hand|{gameKey next}|seed={next.seed}",
    s!"reject_redeal_duplicate={dealRejectStr rd}|unchanged={boolStr (rdAfter == rdBefore)}"]
  rr ++ rp ++ rh

def scriptedLines : List String :=
  let base := Game.new (Config.new 42)
  let (done, steps) := autoPlay base
  let checkpoints : List Nat := [0, 1, 2, 3, 4, 5, 10, 20, 30, 40, 50, 56]
  let rec hashesAt (fuel : Nat) (g : Game) (step : Nat) (cps : List Nat) : List String :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
        let here := if cps.contains step then [s!"script_seed42|step={step}|{gameKey g}"] else []
        if g.phase == .handComplete || g.isMatchOver then here
        else
          match g.legalMoves with
          | [] => here
          | a :: _ =>
              let res := finishTransition g a
              match res.2 with
              | .ok _ => here ++ hashesAt fuel res.1 (step + 1) cps
              | .error _ => here
  let lines := hashesAt steps base 0 checkpoints
  let finalLine := s!"script_seed42_final|steps={steps}|result={resultOptStr done.handResult}|{gameKey done}"
  let base11 := Game.new (Config.new 11)
  let (g1, _) := passCards base11 .one (mkCard 8) (mkCard 21) (mkCard 34)
  let pendingLine := s!"privacy_seed11_after_one_pass|{gameKey g1}"
  let viewsPassing := printAllViews "views_seed7_passing_init" (Game.new (Config.new 7))
  let vAfterOne := printAllViews "views_seed11_after_one_pass" g1
  let gMid := passAllFirstThree 4 (Game.new (Config.new 7))
  let (gMidPlay, _) := autoPlayLoop 6 gMid 0
  let viewsPlaying := printAllViews "views_seed7_playing_step6" gMidPlay
  let gNoPass := gameWithHands ((Config.new 0).withPassingEnabled false) suitHands
  let (gComplete, _) := autoPlay gNoPass
  let viewsComplete := printAllViews "views_suit_no_pass_complete" gComplete
  let overCfg := (((Config.new 0).withPassingEnabled false).withWinningScore 26).withMoonRule .addToShooter
  let (gOver, _) := autoPlay (gameWithHands overCfg suitHands)
  let viewsOver := printAllViews "views_match_over" gOver
  lines ++ [finalLine, pendingLine] ++ viewsPassing ++ vAfterOne ++ viewsPlaying ++ viewsComplete ++ viewsOver

def reportLines : List String :=
  ["ldlt-hearts conformance report v1",
   s!"constants|deck=52|hand=13|maxLegal=286|totalPoints=26|qs={cardName QUEEN_OF_SPADES}",
   s!"helpers|seatNext={seatStr Seat.zero.next}|seatPrev={seatStr Seat.zero.previous}|seatAcross={seatStr Seat.zero.across}|dirNext={PassDirection.left.next.asString}|heart2H={boolStr (isHeart (mkCard 26))}|pointQS={boolStr (isPointCard (mkCard 49))}|points2H={pointsForCard (mkCard 26)}|pointsQS={pointsForCard (mkCard 49)}"]
  ++ goldenDealLines
  ++ configVariantLines.map (fun (name, cfg) => s!"config_variant name={name}|{gameKey (Game.new cfg)}")
  ++ passingLines
  ++ restrictionLines
  ++ scoringLines
  ++ rejectLines
  ++ scriptedLines

end HeartsConformance

def main : IO Unit := do
  for line in HeartsConformance.reportLines do
    IO.println line
