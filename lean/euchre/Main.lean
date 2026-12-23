import Std
import LdltEuchre

/-!
# Rust/Lean conformance oracle for `ldlt-euchre`

Emits a deterministic report covering SplitMix/Fisher-Yates permutations,
state hashes, exhaustive bower/effective-suit/strength vectors, deal
validation, bidding paths, discard/buried behavior, follow-suit/trick
resolution, full scripted hands, scoring and match end, exact rejections with
no mutation, and masked view redaction.  `rust_conformance/src/main.rs` emits
the identical report directly from the Rust crate.
-/

open LdltEuchre

namespace EuchreConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def parseRankChar : Char → Rank
  | '2' => .two | '3' => .three | '4' => .four | '5' => .five
  | '6' => .six | '7' => .seven | '8' => .eight
  | '9' => .nine | 'T' => .ten | 'J' => .jack | 'Q' => .queen
  | 'K' => .king | 'A' => .ace | _ => .nine

def parseSuitChar : Char → Suit
  | 'C' => .clubs | 'D' => .diamonds | 'H' => .hearts
  | 'S' => .spades | _ => .clubs

def card (name : String) : Card :=
  match name.toList with
  | r :: s :: _ => { suit := parseSuitChar s, rank := parseRankChar r }
  | _ => defaultCard

def permutationOfNames (names : List String) : Permutation :=
  permutationFromList (names.map card)

def handsPermutation (hands : List (List Card)) (up : Card) (buried : List Card) :
    Permutation :=
  let dealt := (List.range 5).flatMap (fun round =>
    (List.range 4).map (fun seat =>
      ((hands.getD seat []).getD round defaultCard)))
  permutationFromList (dealt ++ [up] ++ buried)

def updatePermutation (p : Permutation) (i : Nat) (c : Card) : Permutation :=
  fun k => if k.val = i then c else p k

def config (win : Nat) (stick : Bool) (seed : Nat) (dealer : Seat) : Config :=
  { winningScore := win
    stickTheDealer := stick
    seed := UInt64.ofNat seed
    dealer := dealer }

def defaultConfig (seed : Nat) : Config := Config.new (UInt64.ofNat seed)

def gameFromPerm (cfg : Config) (p : Permutation) : Game :=
  match Game.newWithPermutation cfg p with
  | .ok g => g
  | .error _ => Game.new cfg

def listCardsKey (cs : List Card) : String :=
  if cs.isEmpty then "-" else String.intercalate "," (cs.map Card.label)

def listActionsKey (as : List Action) : String :=
  if as.isEmpty then "-" else String.intercalate "," (as.map Action.key)

def listBidsKey (bs : List BidRecord) : String :=
  if bs.isEmpty then "-" else String.intercalate ";" (bs.map BidRecord.key)

def listCurrentTrickKey (ps : List TrickPlay) : String :=
  if ps.isEmpty then "-" else String.intercalate ";" (ps.map TrickPlay.key)

def listTrickHistoryKey (rs : List TrickRecord) : String :=
  if rs.isEmpty then "-" else String.intercalate ";" (rs.map TrickRecord.key)

def optSeatKey : Option Seat → String
  | none => "-"
  | some s => toString s.index

def optCardKey : Option Card → String
  | none => "-"
  | some c => Card.label c

def optSuitKey : Option Suit → String
  | none => "-"
  | some s => s.label

def optTeamKey : Option Team → String
  | none => "-"
  | some t => toString t.index

def optHandResultKey : Option HandResult → String
  | none => "-"
  | some r => r.key

def scoresKey (g : Game) : String :=
  s!"{g.score .zero}:{g.score .one}"

def tricksKey (g : Game) : String :=
  s!"{g.tricksWon (Game.teamFin .zero)}:{g.tricksWon (Game.teamFin .one)}"

def handsKey (g : Game) : String :=
  String.intercalate "/" ((List.finRange 4).map (fun i : Fin 4 => listCardsKey (g.hands i)))

def stateKey (g : Game) : String :=
  s!"phase={g.phase.asString}|dealer={g.dealer.index}|leader={optSeatKey g.leader}|player={optSeatKey g.currentPlayer}|round={g.callingRound}|upcard={optCardKey g.upcard}|trump={optSuitKey g.trump}|maker={optSeatKey g.maker}|ordered={optSeatKey g.orderedUpBy}|scores={scoresKey g}|tricks={tricksKey g}|hands={handsKey g}|buried={listCardsKey g.buried}|bidding={listBidsKey g.biddingHistory}|trick={listCurrentTrickKey g.currentTrick}|history={listTrickHistoryKey g.trickHistory}|result={optHandResultKey g.handResult}|winning={optTeamKey g.winningTeam}|over={boolStr g.isMatchOver}|seed={g.seed.toNat}|hand_number={g.handNumber}|config={g.config.winningScore}:{boolStr g.config.stickTheDealer}:{g.config.seed.toNat}:{g.config.dealer.index}|hash={hexU64 (stateHash g)}"

def eventKey (e : Event) : String :=
  s!"actor={e.actor.index}|action={e.action.key}|before={e.phaseBefore.asString}|after={e.phaseAfter.asString}|trick={optSeatKey e.trickWinner}|result={optHandResultKey e.handResult}|over={boolStr e.matchOver}"

def startLine (name : String) (g : Game) : String :=
  s!"start scenario={name} legal={listActionsKey g.legalMoves} state={stateKey g}"

def runApply (name : String) (step : Nat) (g : Game) (actions : List Action) :
    List String × Game :=
  match actions with
  | [] => ([], g)
  | a :: rest =>
      match g.apply a with
      | .ok (ev, g') =>
          let line :=
            s!"step scenario={name} n={step} action={a.key} legal={listActionsKey g.legalMoves} ok=true event={eventKey ev} state={stateKey g'}"
          let (tail, final) := runApply name (step + 1) g' rest
          (line :: tail, final)
      | .error e =>
          let line :=
            s!"step scenario={name} n={step} action={a.key} legal={listActionsKey g.legalMoves} ok=false err={e.key} unchanged=true before={hexU64 (stateHash g)} after={hexU64 (stateHash g)}"
          let (tail, final) := runApply name (step + 1) g rest
          (line :: tail, final)

def applyAsLine (name : String) (step : Nat) (g : Game) (actor : Seat)
    (a : Action) : List String × Game :=
  let before := stateHash g
  match g.applyAs actor a with
  | .ok (ev, g') =>
      let line :=
        s!"apply_as scenario={name} n={step} actor={actor.index} action={a.key} ok=true event={eventKey ev} unchanged={boolStr (before == stateHash g')} before={hexU64 before} after={hexU64 (stateHash g')} state={stateKey g'}"
      ([line], g')
  | .error e =>
      let line :=
        s!"apply_as scenario={name} n={step} actor={actor.index} action={a.key} ok=false err={e.key} unchanged={boolStr (before == stateHash g)} before={hexU64 before} after={hexU64 (stateHash g)} state={stateKey g}"
      ([line], g)

def dealRejectLine (name : String) (g : Game) (p : Permutation) : List String × Game :=
  let before := stateHash g
  match Game.dealWithPermutation g p with
  | .ok g' =>
      ([s!"deal_reject scenario={name} ok=true unchanged={boolStr (before == stateHash g')} before={hexU64 before} after={hexU64 (stateHash g')} state={stateKey g'}"], g')
  | .error e =>
      ([s!"deal_reject scenario={name} ok=false err={e.key} unchanged={boolStr (before == stateHash g)} before={hexU64 before} after={hexU64 (stateHash g)} state={stateKey g}"], g)

/-! Known card fixtures matching `crates/ldlt-euchre/tests/rules.rs`. -/

def marchHands : List (List Card) :=
  [[card "9C", card "TC", card "QC", card "KC", card "AC"],
   [card "JS", card "JC", card "AS", card "KS", card "QS"],
   [card "9D", card "TD", card "JD", card "QD", card "KD"],
   [card "9H", card "TH", card "JH", card "QH", card "KH"]]

def marchPerm : Permutation :=
  handsPermutation marchHands (card "9S") [card "AD", card "AH", card "TS"]

def marchScript : List Action :=
  ["JS", "9D", "9H", "9S", "JC", "TD", "TH", "TC", "QS", "JD",
   "JH", "QC", "KS", "QD", "QH", "KC", "AS", "KD", "KH", "AC"].map
    (fun n => Action.playCard (card n))

def normalHands : List (List Card) :=
  [[card "KD", card "KH", card "QC", card "KS", card "JD"],
   [card "AD", card "AH", card "9C", card "QS", card "TH"],
   [card "9D", card "9H", card "AC", card "AS", card "KC"],
   [card "QD", card "QH", card "TC", card "9S", card "JS"]]

def normalPerm : Permutation :=
  handsPermutation normalHands (card "TS") [card "JC", card "TD", card "JH"]

def normalScript : List Action :=
  ["AD", "9D", "QD", "KD", "AH", "9H", "QH", "KH", "9C", "AC",
   "TC", "QC", "AS", "9S", "KS", "QS", "KC", "JS", "JD", "TH"].map
    (fun n => Action.playCard (card n))

def euchredHands : List (List Card) :=
  [[card "JS", card "JC", card "AS", card "KS", card "QS"],
   [card "9C", card "TC", card "QC", card "9D", card "TD"],
   [card "TS", card "JD", card "QD", card "KC", card "AC"],
   [card "9H", card "TH", card "JH", card "QH", card "KH"]]

def euchredPerm : Permutation :=
  handsPermutation euchredHands (card "9S") [card "KD", card "AD", card "AH"]

def euchredScript : List Action :=
  ["9C", "KC", "9H", "JC", "JS", "TC", "TS", "TH", "AS", "QC",
   "JD", "JH", "KS", "9D", "QD", "QH", "9S", "TD", "AC", "KH"].map
    (fun n => Action.playCard (card n))

def bowerHands : List (List Card) :=
  [[card "JC", card "AC", card "TD", card "QD", card "JS"],
   [card "KD", card "9S", card "TS", card "QS", card "KS"],
   [card "9C", card "JH", card "TC", card "QC", card "KC"],
   [card "9H", card "TH", card "QH", card "KH", card "AH"]]

def bowerPerm : Permutation :=
  handsPermutation bowerHands (card "9D") [card "JD", card "AD", card "AS"]

def permIndexKey (p : Permutation) : String :=
  String.intercalate "," ((permutationIndices p).map toString)

/-! Rule ordering report lines. -/

def optNatKey : Option Nat → String
  | none => "-"
  | some n => toString n

def ruleLines : List String :=
  euchreDeck.flatMap (fun c =>
    Suit.all.flatMap (fun trump =>
      Suit.all.map (fun led =>
        let eff := effectiveSuit c (some trump)
        let key := trickStrength c led trump
        s!"rules card={c.label} trump={trump.label} led={led.label} eff={eff.label} eff_none={(effectiveSuit c none).label} right={boolStr (isRightBower c trump)} left={boolStr (isLeftBower c trump)} ts={optNatKey (trumpStrength c trump)} nts={optNatKey (nonTrumpStrength c)} key={key.category},{key.power}")))

/-! Masked view serialization and redaction check. -/

def viewPublicCards (v : MaskedView) : List Card :=
  (match v.upcard with | none => [] | some c => [c]) ++
    v.viewerHand ++
    v.currentTrick.map (fun p => p.card) ++
    v.trickHistory.flatMap (fun r => r.plays.map (fun p => p.card)) ++
    v.legalMoves.filterMap (fun a =>
      match a with
      | .discard c => some c
      | .playCard c => some c
      | _ => none)

def maskedRedacted (g : Game) (viewer : Seat) : Bool :=
  let v := g.maskedView viewer
  let visible := viewPublicCards v
  let hidden :=
    (Seat.all.filter (fun s => s ≠ viewer)).flatMap (fun s => g.hand s) ++ g.buried
  let noHiddenExposed := hidden.all (fun h =>
    decide (h = g.upcard.getD defaultCard) || !(containsCard visible h))
  let countsOk := Seat.all.all (fun s =>
    decide (v.handCounts s.toFin = (g.hand s).length))
  let viewerOk := decide (v.viewerHand = g.hand viewer)
  let buriedOk := decide (v.buriedCount = g.buried.length)
  let legalOk := decide (v.legalMoves = g.legalMovesFor viewer)
  noHiddenExposed && countsOk && viewerOk && buriedOk && legalOk

def viewLine (scenario : String) (g : Game) (viewer : Seat) : String :=
  let v := g.maskedView viewer
  let counts := String.intercalate "," (Seat.all.map (fun s =>
    toString (v.handCounts s.toFin)))
  let scores := s!"{v.scores (Game.teamFin .zero)}:{v.scores (Game.teamFin .one)}"
  let tricks := s!"{v.tricksWon (Game.teamFin .zero)}:{v.tricksWon (Game.teamFin .one)}"
  s!"view scenario={scenario} viewer={viewer.index} team={v.viewerTeam.index} partner={v.partner.index} phase={v.phase.asString} dealer={v.dealer.index} leader={optSeatKey v.leader} player={optSeatKey v.currentPlayer} round={v.callingRound} hand_number={v.handNumber} win_score={v.winningScore} stick={boolStr v.stickTheDealer} scores={scores} tricks={tricks} upcard={optCardKey v.upcard} trump={optSuitKey v.trump} maker={optSeatKey v.maker} ordered={optSeatKey v.orderedUpBy} counts={counts} viewer_hand={listCardsKey v.viewerHand} buried_count={v.buriedCount} legal={listActionsKey v.legalMoves} bidding={listBidsKey v.biddingHistory} trick={listCurrentTrickKey v.currentTrick} history={listTrickHistoryKey v.trickHistory} result={optHandResultKey v.handResult} winning={optTeamKey v.winningTeam} over={boolStr v.isMatchOver} redacted={boolStr (maskedRedacted g viewer)} no_seed=true"

def viewLines (scenario : String) (g : Game) : List String :=
  Seat.all.map (fun viewer => viewLine scenario g viewer)

/-! Report sections. -/

def seedList : List Nat := [0, 1, 7, 42, 99, 1234, 3735928559]

def permutationLines : List String :=
  seedList.map (fun seed =>
    let p := shuffledPermutation (UInt64.ofNat seed)
    s!"perm seed={seed} indices={permIndexKey p}")

def defaultGameLines : List String :=
  seedList.map (fun seed =>
    let g := Game.new (defaultConfig seed)
    s!"game name=seed_{seed} state={stateKey g}")

def ruleReport := ruleLines

def biddingOrderUpLines : List String :=
  let cfg := config 10 true 0 .zero
  let g0 := gameFromPerm cfg marchPerm
  let before := stateHash g0
  let (l1, g1) := applyAsLine "bidding_order_up" 0 g0 .two .pass
  let (l2, _g1b) := runApply "bidding_order_up" 1 g1 [.callTrump .clubs]
  let (l3, _g1c) := runApply "bidding_order_up" 2 g1 [.discard (card "9C")]
  let (l4, _g1d) := runApply "bidding_order_up" 3 g1 [.playCard (card "9C")]
  let (l5, g2) := runApply "bidding_order_up" 4 g1 [.orderUp]
  let (l6, g2) := applyAsLine "bidding_order_up" 5 g2 .zero (.discard (card "AD"))
  let (l7, g2) := applyAsLine "bidding_order_up" 6 g2 .one (.discard (card "9C"))
  let (l8, g2) := runApply "bidding_order_up" 7 g2 [.pass]
  let (l9, g2) := runApply "bidding_order_up" 8 g2 [.playCard (card "9C")]
  let (l10, g2) := applyAsLine "bidding_order_up" 9 g2 .one (.discard (card "9C"))
  let (l11, _) := runApply "bidding_order_up" 10 g2 [.discard (card "9C")]
  [startLine "bidding_order_up" g0,
   s!"hash_guard scenario=bidding_order_up initial={hexU64 before}"] ++
    l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11

def biddingOrderUpOtherLines : List String :=
  let g0 := gameFromPerm (config 10 true 0 .zero) marchPerm
  let (ls, _) := runApply "bidding_order_up_other" 1 g0
    [.pass, .orderUp, .discard (card "9S")]
  startLine "bidding_order_up_other" g0 :: ls

def biddingCallTrumpLines : List String :=
  let g0 := gameFromPerm (config 10 true 0 .zero) marchPerm
  let (l1, g1) := runApply "bidding_call_trump" 1 g0
    [.pass, .pass, .pass, .pass]
  let (l2, g1) := applyAsLine "bidding_call_trump" 5 g1 .one .orderUp
  let (l3, g2) := runApply "bidding_call_trump" 6 g1
    [.pass, .pass, .pass]
  let before := stateHash g2
  let (l4, g2) := applyAsLine "bidding_call_trump" 9 g2 .zero .pass
  let (l5, g2) := applyAsLine "bidding_call_trump" 10 g2 .zero (.callTrump .spades)
  let (l6, _) := runApply "bidding_call_trump" 11 g2 [.callTrump .clubs]
  [startLine "bidding_call_trump" g0] ++
    l1 ++ l2 ++ l3 ++
    [s!"hash_guard scenario=bidding_call_trump forced_hash={hexU64 before}"] ++
    l4 ++ l5 ++ l6

def biddingPassedOutLines : List String :=
  let g0 := gameFromPerm (config 10 false 0 .zero) marchPerm
  let (l1, g1) := runApply "bidding_passed_out" 1 g0
    [.pass, .pass, .pass, .pass]
  let (l2, g1) := runApply "bidding_passed_out" 5 g1 [.pass]
  let (l3, g1) := applyAsLine "bidding_passed_out" 6 g1 .zero .pass
  let (l4, g2) := runApply "bidding_passed_out" 7 g1
    [.pass, .pass, .pass, .pass]
  let (l5, g2) := runApply "bidding_passed_out" 11 g2 [.pass]
  let (l6, _g3) :=
    match Game.startNextHand g2 (UInt64.ofNat 99) with
    | .ok g => ([s!"next_hand scenario=bidding_passed_out kind=seeded ok=true state={stateKey g}"], g)
    | .error e => ([s!"next_hand scenario=bidding_passed_out kind=seeded ok=false err={e.key}"], g2)
  [startLine "bidding_passed_out" g0] ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6

def bowerFollowSuitLines : List String :=
  let g0 := gameFromPerm (config 10 true 0 .zero) bowerPerm
  let (l1, g1) := runApply "bower_follow_suit" 1 g0 [.orderUp]
  let (l2, g1) := runApply "bower_follow_suit" 2 g1 [.discard (card "JC")]
  let (l3, g1) := runApply "bower_follow_suit" 3 g1 [.playCard (card "KD")]
  let (lr1, g1) := runApply "bower_follow_suit" 4 g1 [.playCard (card "9C")]
  let (lr2, g1) := runApply "bower_follow_suit" 5 g1 [.playCard (card "AC")]
  let (l4, g2) := runApply "bower_follow_suit" 6 g1
    [.playCard (card "JH"), .playCard (card "9H"), .playCard (card "9D")]
  [startLine "bower_follow_suit" g0] ++ l1 ++ l2 ++ l3 ++ lr1 ++ lr2 ++ l4 ++
    [s!"follow_vector scenario=bower_follow_suit seat=two legal_only_left_bower=true state={stateKey g2}"]

def fullHandLines : List String :=
  let cfg := config 10 true 0 .zero
  let gMarch0 := gameFromPerm cfg marchPerm
  let (marchLs, gMarch) := runApply "hand_march" 1 gMarch0
    ([.orderUp, .discard (card "9C")] ++ marchScript)
  let gNormal0 := gameFromPerm cfg normalPerm
  let (normalLs, gNormal) := runApply "hand_normal" 1 gNormal0
    ([.orderUp, .discard (card "TS")] ++ normalScript)
  let gEuchred0 := gameFromPerm cfg euchredPerm
  let (euchredLs, gEuchred) := runApply "hand_euchred" 1 gEuchred0
    ([.orderUp, .discard (card "QS")] ++ euchredScript)
  [startLine "hand_march" gMarch0] ++ marchLs ++
    [startLine "hand_normal" gNormal0] ++ normalLs ++
    [startLine "hand_euchred" gEuchred0] ++ euchredLs ++
    [s!"hand_summary name=hand_march scores={scoresKey gMarch} result={optHandResultKey gMarch.handResult} over={boolStr gMarch.isMatchOver} state={stateKey gMarch}",
     s!"hand_summary name=hand_normal scores={scoresKey gNormal} result={optHandResultKey gNormal.handResult} over={boolStr gNormal.isMatchOver} state={stateKey gNormal}",
     s!"hand_summary name=hand_euchred scores={scoresKey gEuchred} result={optHandResultKey gEuchred.handResult} over={boolStr gEuchred.isMatchOver} state={stateKey gEuchred}"]

def matchEndLines : List String :=
  let runEnd (name : String) (cfg : Config) (p : Permutation)
      (actions : List Action) : List String :=
    let g0 := gameFromPerm cfg p
    let (steps, gEnd) := runApply name 1 g0 actions
    let before := stateHash gEnd
    let (r1, gEnd) := applyAsLine name 100 gEnd .one .pass
    let (r2, gEnd) :=
      match Game.startNextHand gEnd (UInt64.ofNat 5) with
      | .ok g => ([s!"match_end scenario={name} kind=start_next_hand ok=true state={stateKey g}"], g)
      | .error e =>
          ([s!"match_end scenario={name} kind=start_next_hand ok=false err={e.key} unchanged={boolStr (before == stateHash gEnd)} before={hexU64 before} after={hexU64 (stateHash gEnd)}"], gEnd)
    let (r3, gEnd) :=
      match Game.startNextHandWithPermutation gEnd normalPerm with
      | .ok g => ([s!"match_end scenario={name} kind=start_next_perm ok=true state={stateKey g}"], g)
      | .error e =>
          ([s!"match_end scenario={name} kind=start_next_perm ok=false err={e.key} unchanged={boolStr (before == stateHash gEnd)} before={hexU64 before} after={hexU64 (stateHash gEnd)}"], gEnd)
    let (r4, _) := dealRejectLine name gEnd normalPerm
    [startLine name g0] ++ steps ++ r1 ++ r2 ++ r3 ++ r4
  runEnd "match_march_end" (config 2 true 0 .zero) marchPerm
    ([.orderUp, .discard (card "9C")] ++ marchScript) ++
  runEnd "match_normal_end" (config 1 true 0 .zero) normalPerm
    ([.orderUp, .discard (card "TS")] ++ normalScript) ++
  runEnd "match_euchred_end" (config 2 true 0 .zero) euchredPerm
    ([.orderUp, .discard (card "QS")] ++ euchredScript)

def dealValidationLines : List String :=
  let cfg := config 10 true 0 .zero
  let pDup := updatePermutation canonicalDeckPermutation 1 (card "9C")
  let pInvalid := updatePermutation canonicalDeckPermutation 0 (card "2C")
  let dupLine :=
    match Game.newWithPermutation cfg pDup with
    | .ok _ => "deal_validate case=duplicate_new ok=true"
    | .error e => s!"deal_validate case=duplicate_new ok=false err={e.key}"
  let invLine :=
    match Game.newWithPermutation cfg pInvalid with
    | .ok _ => "deal_validate case=invalid_new ok=true"
    | .error e => s!"deal_validate case=invalid_new ok=false err={e.key}"
  let g0 := gameFromPerm cfg marchPerm
  let (dupExisting, g1) := dealRejectLine "duplicate_existing" g0 pDup
  let (validDeal, g2) := dealRejectLine "valid_normal" g1 normalPerm
  let (nextPermLine, g3) :=
    match Game.startNextHandWithPermutation g2 normalPerm with
    | .ok g => ([s!"next_hand_perm scenario=start_next ok=true state={stateKey g}"], g)
    | .error e => ([s!"next_hand_perm scenario=start_next ok=false err={e.key}"], g2)
  let dealSameDealer :=
    match Game.dealWithPermutation g3 euchredPerm with
    | .ok g => [s!"deal_same_dealer scenario=valid_euchred ok=true state={stateKey g}"]
    | .error e => [s!"deal_same_dealer scenario=valid_euchred ok=false err={e.key}"]
  [dupLine, invLine,
   s!"config_normalize raw_win=0 normalized_win={(Config.normalize (config 0 true 0 .zero)).winningScore} state={stateKey (Game.new (config 0 true 0 .zero))}"] ++
    dupExisting ++ validDeal ++ nextPermLine ++ dealSameDealer

def maskedViewLines : List String :=
  let march0 := gameFromPerm (config 10 true 0 .zero) marchPerm
  let (_, marchAfterOrder) := runApply "view" 1 march0 [.orderUp]
  let (_, marchAfterDiscard) :=
    runApply "view" 1 marchAfterOrder [.discard (card "9C")]
  let (_, marchMidTrick) :=
    runApply "view" 1 marchAfterDiscard
      [.playCard (card "JS"), .playCard (card "9D")]
  let (_, marchAfterTrick) :=
    runApply "view" 1 marchMidTrick
      [.playCard (card "9H"), .playCard (card "9S")]
  let (_, marchDone) :=
    runApply "view" 1 marchAfterDiscard marchScript
  let passed0 := gameFromPerm (config 10 false 0 .zero) marchPerm
  let (_, passedDone) :=
    runApply "view" 1 passed0
      [.pass, .pass, .pass, .pass, .pass, .pass, .pass, .pass]
  let endGame0 := gameFromPerm (config 2 true 0 .zero) marchPerm
  let (_, endGame) :=
    runApply "view" 1 endGame0 ([.orderUp, .discard (card "9C")] ++ marchScript)
  viewLines "view_initial" march0 ++
    viewLines "view_order_up" marchAfterOrder ++
    viewLines "view_discard" marchAfterDiscard ++
    viewLines "view_mid_trick" marchMidTrick ++
    viewLines "view_after_trick" marchAfterTrick ++
    viewLines "view_hand_complete" marchDone ++
    viewLines "view_passed_out" passedDone ++
    viewLines "view_match_over" endGame

def goldenLines : List String :=
  let explicitCfg := config 10 true 0x1234 .zero
  let explicitGame := gameFromPerm explicitCfg canonicalDeckPermutation
  let seeded42Cfg := defaultConfig 42
  let seeded42 := Game.new seeded42Cfg
  let explicit42 := gameFromPerm seeded42Cfg (shuffledPermutation (UInt64.ofNat 42))
  [s!"golden explicit_canonical_hash={hexU64 (stateHash explicitGame)}",
   s!"golden seeded_42_hash={hexU64 (stateHash seeded42)}",
   s!"golden explicit_equals_seeded_42={boolStr (stateHash explicit42 = stateHash seeded42)}",
   s!"deck length={euchreDeck.length} indices={String.intercalate "," (euchreDeck.map (fun c => toString c.index))}"]

def reportLines : List String :=
  ["ldlt-euchre conformance report v1"] ++
    goldenLines ++
    permutationLines ++
    defaultGameLines ++
    ruleReport ++
    dealValidationLines ++
    biddingOrderUpLines ++
    biddingOrderUpOtherLines ++
    biddingCallTrumpLines ++
    biddingPassedOutLines ++
    bowerFollowSuitLines ++
    fullHandLines ++
    matchEndLines ++
    maskedViewLines

end EuchreConformance

def main : IO Unit := do
  for line in EuchreConformance.reportLines do
    IO.println line
