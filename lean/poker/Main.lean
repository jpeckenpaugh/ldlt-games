import Std
import LdltPoker

/-!
# Rust/Lean differential conformance report for `ldlt-poker`

Emits a deterministic line-oriented report covering evaluator vectors,
configuration validation, golden deals and state hashes, betting rules and
cap/order transitions, showdowns/splits/all-in refunds, rejection
immutability, masked views, and a scripted multi-hand session.
-/

open LdltPoker

namespace PokerConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def optSeatStr : Option Seat → String
  | none => "-"
  | some s => toString s.index

def actionsStr (as_ : List Action) : String :=
  if as_.isEmpty then "-"
  else String.intercalate "," (as_.map Action.name)

def phaseStr : Phase → String
  | .betting s => "betting:" ++ s.name
  | .handComplete => "hand_complete"

def valueStr (v : HandValue) : String :=
  s!"{v.category.name}({String.intercalate "," (v.kickers.map toString)})"

def configErrorStr : ConfigError → String
  | .smallBlindZero => "small_blind_zero"
  | .bigBlindZero => "big_blind_zero"
  | .smallBlindExceedsBigBlind a b => s!"small_blind_exceeds_big_blind:{a}>{b}"
  | .smallBetZero => "small_bet_zero"
  | .bigBetZero => "big_bet_zero"
  | .smallBetExceedsBigBet a b => s!"small_bet_exceeds_big_bet:{a}>{b}"
  | .startingStackBelowBigBlind s b => s!"starting_stack_below_big_blind:{s}<{b}"
  | .maxRaisesZero => "max_raises_zero"

def setupErrorStr : SetupError → String
  | .config e => "config:" ++ configErrorStr e
  | .deckLength len => s!"deck_length:{len}"
  | .duplicateCard c => "duplicate_card:" ++ cardString c

def rejectStr : Reject → String
  | .wrongPlayer expected actual => s!"wrong_player:{expected.index}:{actual.index}"
  | .illegalAction action => "illegal_action:" ++ action.name
  | .handInProgress => "hand_in_progress"
  | .handComplete => "hand_complete"
  | .matchOver => "match_over"

def resultString (r : HandResult) : String :=
  s!"hand={r.handNumber},pot={r.pot},awards={r.awards0}:{r.awards1},folded={optSeatStr r.folded},showdown={boolStr r.isShowdown},odd={optSeatStr r.oddChip},winner={optSeatStr r.winner?},split={boolStr r.isSplit}"

def eventString : Event → String
  | .fold seat street r =>
      s!"fold|seat={seat.index}|street={street.name}|result={resultString r}"
  | .check seat street complete =>
      s!"check|seat={seat.index}|street={street.name}|complete={boolStr complete}"
  | .call seat street amount allIn complete =>
      s!"call|seat={seat.index}|street={street.name}|amount={amount}|all_in={boolStr allIn}|complete={boolStr complete}"
  | .bet seat street amount to allIn =>
      s!"bet|seat={seat.index}|street={street.name}|amount={amount}|to={to}|all_in={boolStr allIn}"
  | .raise seat street amount to allIn =>
      s!"raise|seat={seat.index}|street={street.name}|amount={amount}|to={to}|all_in={boolStr allIn}"
  | .nextHand hand button seed =>
      s!"next_hand|hand={hand}|button={button.index}|seed={seed}"

def stateLine (label : String) (g : Game) : String :=
  let player := match g.currentPlayer with | some s => toString s.index | none => "-"
  let holes : String := cardsString [g.p0.hole0, g.p0.hole1] ++ "/" ++
    cardsString [g.p1.hole0, g.p1.hole1]
  s!"state|{label}|hand={g.handNumber}|seed={g.handSeed}|rng={hexU64 g.rngState}|button={g.button.index}|street={g.street.name}|phase={phaseStr g.phase}|player={player}|stacks={g.p0.stack},{g.p1.stack}|committed={g.p0.committed},{g.p1.committed}|street_committed={g.p0.streetCommitted},{g.p1.streetCommitted}|pot={g.pot}|current_bet={g.currentBet}|bet_size={g.betSize}|bet_units={g.betUnits}|needs={boolStr g.needsToAct.1},{boolStr g.needsToAct.2}|to_call={g.toCall}|legal={actionsStr g.legalActions}|board={cardsString g.board}|holes={holes}|deck={g.deck.length}|complete={boolStr g.isHandComplete}|match_over={boolStr g.isMatchOver}|match_winner={optSeatStr g.matchWinner?}|hash={hexU64 g.stateHash}"

def showdownLines (label : String) (r : HandResult) : List String :=
  match r.showdown with
  | none => []
  | some sd =>
      let h0 := sd.hand0
      let h1 := sd.hand1
      [s!"showdown|{label}|board={cardsString sd.board}|seat0_hole={cardsString [h0.hole0, h0.hole1]}|seat0_value={valueStr h0.value}|seat0_best={cardsString h0.bestFive}|seat1_hole={cardsString [h1.hole0, h1.hole1]}|seat1_value={valueStr h1.value}|seat1_best={cardsString h1.bestFive}"]

def outcomeLines (label : String) (g : Game) : List String :=
  match g.handResult with
  | none => []
  | some r => [s!"result|{label}|{resultString r}"] ++ showdownLines label r

def applyStep (label : String) (lines : List String) (g : Game) (a : Action) :
    List String × Game :=
  let stepLine :=
    match (apply g a).2 with
    | .ok e => s!"step|{label}|action={a.name}|event={eventString e}"
    | .error r => s!"step|{label}|action={a.name}|error={rejectStr r}"
  let g1 := (apply g a).1
  (lines ++ [stepLine, stateLine label g1] ++ outcomeLines label g1, g1)

def runActions (labelPrefix : String) (lines : List String) (g : Game)
    (actions : List Action) : List String × Game :=
  let rec go (i : Nat) (ls : List String) (g1 : Game) : List Action → List String × Game
    | [] => (ls, g1)
    | a :: rest =>
        let label := s!"{labelPrefix}-{i}"
        let (ls1, g2) := applyStep label ls g1 a
        go (i + 1) ls1 g2 rest
  go 0 lines g actions

def rejectCheck (label : String) (g : Game)
    (res : Game × Except Reject Event) : List String :=
  let g1 := res.1
  match res.2 with
  | .error r =>
      let unchanged := decide (g1 = g) && decide (g1.stateHash = g.stateHash)
      [s!"reject|{label}|error={rejectStr r}|unchanged={boolStr unchanged}|hash={hexU64 g1.stateHash}"]
  | .ok e => [s!"reject|{label}|unexpected_ok={eventString e}"]

def configErrorCheck (label : String) (res : Except ConfigError Game) : List String :=
  match res with
  | .error e => [s!"setup|{label}|error={configErrorStr e}"]
  | .ok g => [s!"setup|{label}|ok|hash={hexU64 g.stateHash}"]

def setupErrorCheck (label : String) (res : Except SetupError Game) : List String :=
  match res with
  | .error e => [s!"setup|{label}|error={setupErrorStr e}"]
  | .ok g => [s!"setup|{label}|ok|hash={hexU64 g.stateHash}"]

def holeViewStr : List HoleCardView → String
  | [.visible c0, .visible c1] => s!"visible:{cardString c0},{cardString c1}"
  | _ => "hidden,hidden"

def optCardStr : Option Card → String
  | none => "-"
  | some c => cardString c

def maskedResultStr : Option MaskedResult → String
  | none => "-"
  | some r =>
      let vv := match r.viewerHandValue with
        | none => "-"
        | some v => valueStr v
      let winner :=
        if r.awards0 > 0 && r.awards1 == 0 then "0"
        else if r.awards1 > 0 && r.awards0 == 0 then "1"
        else "-"
      let split := boolStr (r.awards0 > 0 && r.awards1 > 0)
      s!"hand={r.handNumber},pot={r.pot},awards={r.awards0}:{r.awards1},folded={optSeatStr r.folded},showdown={boolStr r.isShowdown},winners={boolStr r.winners.1}:{boolStr r.winners.2},odd={optSeatStr r.oddChip},winner={winner},split={split},viewer_value={vv}"

def viewLine (label : String) (v : MaskedView) : String :=
  let slots := String.intercalate "," (v.board.map optCardStr)
  s!"view|{label}|viewer={v.viewer.index}|hand={v.handNumber}|street={v.street.name}|phase={phaseStr v.phase}|button={v.button.index}|blinds={v.smallBlind}/{v.bigBlind}|bets={v.smallBet}/{v.bigBet}|cap={v.maxRaises}|board_len={v.boardLen}|slots={slots}|viewer_hole={cardString v.viewerHoleCards.1},{cardString v.viewerHoleCards.2}|opp_count={v.opponentHoleCount}|opp_cards={holeViewStr v.opponentHoleCards}|seat0_cards={holeViewStr (v.seatHoleCards .zero)}|seat1_cards={holeViewStr (v.seatHoleCards .one)}|stacks={v.stacks.1},{v.stacks.2}|committed={v.committed.1},{v.committed.2}|street_committed={v.streetCommitted.1},{v.streetCommitted.2}|pot={v.pot}|current_bet={v.currentBet}|to_call={v.toCall}|bet_units={v.betUnits}|player={optSeatStr v.currentPlayer}|legal={actionsStr v.legalActions}|viewer_legal={actionsStr v.viewerLegalActions}|complete={boolStr v.isHandComplete}|match_over={boolStr v.isMatchOver}|match_winner={optSeatStr v.matchWinner}|result={maskedResultStr v.handResult}"

def Config.setStack (c : Config) (n : Nat) : Config :=
  { c with startingStack := n }

def Config.setBlinds (c : Config) (sb bb : Nat) : Config :=
  { c with
    smallBlind := sb
    bigBlind := bb }

def Config.setBets (c : Config) (sb bb : Nat) : Config :=
  { c with
    smallBet := sb
    bigBet := bb }

def Config.setCap (c : Config) (n : Nat) : Config :=
  { c with maxRaises := n }

def cardOf (code : String) : Card := (cardFromCode? code).getD defaultCard

def cardListOf (codes : List String) : List Card := codes.map cardOf

def cardListString (codes : List String) : String := String.intercalate "," codes

def deckWithTop (top : List Card) : List Card :=
  let all := List.finRange 52
  let bottom := all.filter (fun c => !top.contains c)
  bottom ++ top.reverse

def gameWithTop (config : Config) (topCodes : List String) : Game :=
  let top := cardListOf topCodes
  match fromPermutation config (deckWithTop top) with
  | .ok g => g
  | .error _ => initialGame config

def evalLine (codes : List String) : String :=
  let v := evaluateFive (cardListOf codes)
  s!"eval|five|cards={cardListString codes}|value={valueStr v}"

def evalCmpLine (a b : List String) : String :=
  let va := evaluateFive (cardListOf a)
  let vb := evaluateFive (cardListOf b)
  let c := if va.code < vb.code then "-1" else if vb.code < va.code then "1" else "0"
  s!"eval|compare|a={cardListString a}|b={cardListString b}|cmp={c}"

def bestLine (codes : List String) : String :=
  let cards := cardListOf codes
  match bestFive cards with
  | none => s!"eval|best|cards={cardListString codes}|value=-|best=-"
  | some b =>
      s!"eval|best|cards={cardListString codes}|value={valueStr b.value}|best={cardsString b.cards}"

def configLines : List String :=
  let d := Config.new 7
  let custom := Config.setCap (Config.setBets (Config.setBlinds (Config.setStack (Config.new 99) 300) 2 4) 4 8) 3
  [s!"config|default|seed={d.seed}|stack={d.startingStack}|sb={d.smallBlind}|bb={d.bigBlind}|sbet={d.smallBet}|bbet={d.bigBet}|cap={d.maxRaises}",
   s!"config|custom|seed={custom.seed}|stack={custom.startingStack}|sb={custom.smallBlind}|bb={custom.bigBlind}|sbet={custom.smallBet}|bbet={custom.bigBet}|cap={custom.maxRaises}|valid={boolStr (custom.validate.isNone)}"] ++
  (([("sb0", Config.setBlinds (Config.new 0) 0 2),
      ("bb0", Config.setBlinds (Config.new 0) 1 0),
      ("sb_gt_bb", Config.setBlinds (Config.new 0) 3 2),
      ("sbet0", Config.setBets (Config.new 0) 0 2),
      ("bbet0", Config.setBets (Config.new 0) 1 0),
      ("sbet_gt_bbet", Config.setBets (Config.new 0) 3 2),
      ("stack_lt_bb", Config.setStack (Config.new 0) 1),
      ("cap0", Config.setCap (Config.new 0) 0),
      ("ok", Config.new 0)] : List (String × Config)).map
    (fun p => match p.2.validate with
      | none => s!"config|validate|case={p.1}|result=ok"
      | some e => s!"config|validate|case={p.1}|result={configErrorStr e}"))

def evalLines : List String :=
  [ "eval|category_order|high_card=0,one_pair=1,two_pair=2,three_of_a_kind=3,straight=4,flush=5,full_house=6,four_of_a_kind=7,straight_flush=8"
  , evalLine ["AS","KD","9H","6S","3C"]
  , evalLine ["QS","QD","AH","9S","4C"]
  , evalLine ["6S","6D","3H","3S","KC"]
  , evalLine ["KS","KD","KH","AS","QS"]
  , evalLine ["6S","7D","8H","9S","TC"]
  , evalLine ["AS","JS","9S","6S","4S"]
  , evalLine ["5S","5D","5H","2S","2D"]
  , evalLine ["7S","7D","7H","7C","AS"]
  , evalLine ["AS","KS","QS","JS","TS"]
  , evalLine ["AS","2D","3H","4S","5C"]
  , evalLine ["AS","2S","3S","4S","5S"]
  , evalLine ["QS","KD","AH","2S","3C"]
  , evalCmpLine ["AS","KD","9H","6S","3C"] ["QS","QD","AH","9S","4C"]
  , evalCmpLine ["AS","KD","9H","6S","3C"] ["AC","KH","9S","6D","3H"]
  , evalCmpLine ["QS","QD","AH","9S","4C"] ["QH","QC","AH","9D","3S"]
  , evalCmpLine ["AS","2D","3H","4S","5C"] ["2S","3D","4H","5S","6C"]
  , evalCmpLine ["AS","2D","3H","4S","5C"] ["2S","3S","4S","5S","6S"]
  , evalCmpLine ["7S","7D","7H","7C","AS"] ["AS","KS","QS","JS","TS"]
  , bestLine ["AS","KS","QS","JS","9S","3S","2D"]
  , bestLine ["KS","KD","KH","7S","7D","7H","2C"]
  , bestLine ["4S","4D","4H","4C","AS","KD","2C"]
  , bestLine ["AS","2D","3H","4S","5C","KS","QH"]
  , bestLine ["AS","KS","QS","JS","TS","9S","AC"]
  , bestLine ["AS","KS","QS","JS","TS","2C"]
  , bestLine ["AS","2D","3H","4S","5C"]
  , bestLine ["AS","KS","QS","JS"]
  , bestLine ["AS","KS","QS","JS","TS","9S","8S","7S"]
  ]

def hashDealLines : List String :=
  let shuffleLine (seed : Nat) : String :=
    let deck := shuffledDeck seed
    let top := deck.reverse.take 12
    s!"shuffle|seed={seed}|top12={cardsString top}|rng={hexU64 (shuffledRngState seed)}"
  let handSeedLines : List String :=
    (List.range 4).map (fun i => s!"handseed|base=0|hand={i+1}|seed={handSeedFor 0 (i+1)}") ++
    (List.range 3).map (fun i => s!"handseed|base=42|hand={i+1}|seed={handSeedFor 42 (i+1)}")
  let g0 := match newGame (Config.new 0) with | .ok g => g | .error _ => initialGame (Config.new 0)
  let g42 := match newGame (Config.new 42) with | .ok g => g | .error _ => initialGame (Config.new 42)
  let (ls1, _) := runActions "deal0" [] g0 [.call, .check, .check, .check, .check, .check, .check, .check]
  let gPerm := match fromPermutation (Config.new 42) (shuffledDeck 42) with
    | .ok g => g | .error _ => initialGame (Config.new 42)
  let replayLine := s!"replay|seed=42|from_permutation_equal={boolStr (decide (gPerm = g42))}|hash={hexU64 gPerm.stateHash}"
  [shuffleLine 0, shuffleLine 42,
   s!"deal|seed=0|hole0={cardsString [g0.p0.hole0, g0.p0.hole1]}|hole1={cardsString [g0.p1.hole0, g0.p1.hole1]}|board={cardsString g0.board}|deck={g0.deck.length}|rng={hexU64 g0.rngState}|hash={hexU64 g0.stateHash}",
   s!"deal|seed=42|hole0={cardsString [g42.p0.hole0, g42.p0.hole1]}|hole1={cardsString [g42.p1.hole0, g42.p1.hole1]}|board={cardsString g42.board}|deck={g42.deck.length}|rng={hexU64 g42.rngState}|hash={hexU64 g42.stateHash}"] ++
  handSeedLines ++ ls1 ++ [replayLine]

def sampleTop : List String :=
  ["2C","3D","4H","5S","6C","7D","8H","9S","TC","JD","QH","KS"]

def royalTop : List String :=
  ["AS","2C","KS","3D","4H","QS","JS","TS","5H","7H","6H","8D"]

def allInTop : List String :=
  ["AS","KD","AC","KC","2C","2H","3D","4S","5C","7C","6C","9H"]

def splitTop : List String :=
  ["2C","4C","3D","5D","6H","TC","JD","QH","7S","KS","8C","AC"]

def scenarioBettingLines : List String :=
  -- Pure checking and betting to a split pot (sample deck).
  let gA := gameWithTop (Config.new 5) sampleTop
  let (lsA, gAf) := runActions "bet-sample" [] gA
    [.call, .check, .check, .check, .bet, .call, .bet, .call]
  let lsA := lsA ++ [stateLine "bet-sample-final" gAf]
  -- Raise cap preflop and flop with capped rejects.
  let gB := gameWithTop (Config.new 3) sampleTop
  let (lsB, gB1) := runActions "cap" [] gB [.raise, .raise, .raise]
  let lsB := lsB ++ rejectCheck "cap-reject-raise" gB1 (apply gB1 .raise)
  let (lsB, gB2) := runActions "cap" lsB gB1 [.call, .bet, .raise, .raise, .raise]
  let lsB := lsB ++ rejectCheck "cap-reject-raise2" gB2 (apply gB2 .raise)
  let (lsB, _) := runActions "cap" lsB gB2 [.call]
  -- Preflop fold and rotation with explicit and derived seeds.
  let gC := match newGame (Config.new 0) with | .ok g => g | .error _ => initialGame (Config.new 0)
  let (lsC, gC1) := runActions "fold-pre" [] gC [.fold]
  let (lsC, gC2) := runActions "fold-pre" lsC gC1 [.nextHand, .fold]
  let (lsC, _) := runActions "fold-pre" lsC gC2 [.nextHand]
  -- Postflop bet-fold refund.
  let gD := gameWithTop (Config.new 5) sampleTop
  let (lsD, _) := runActions "fold-flop" [] gD [.call, .check, .bet, .fold]
  -- Equal blinds preflop option.
  let gE := gameWithTop (Config.setStack (Config.setBlinds (Config.new 4) 1 1) 20) sampleTop
  let (lsE, _) := runActions "equal-blinds" [] gE [.check, .raise, .call]
  -- Cap = 1 scenario.
  let gF := gameWithTop (Config.setCap (Config.new 2) 1) sampleTop
  let lsF := [stateLine "cap1-0" gF]
  let lsF := lsF ++ rejectCheck "cap1-reject-open-raise" gF (apply gF .raise)
  let (lsF, gF1) := runActions "cap1" lsF gF [.call, .check, .bet]
  let lsF := lsF ++ rejectCheck "cap1-reject-raise" gF1 (apply gF1 .raise)
  let (lsF, _) := runActions "cap1" lsF gF1 [.call, .check, .check, .bet, .call]
  -- All-in full raises, runout, showdown, and match-over rejects.
  let configAllIn := Config.setBets (Config.setBlinds (Config.setStack (Config.new 1) 6) 1 2) 2 4
  let gG := gameWithTop configAllIn allInTop
  let (lsG, gG1) := runActions "allin" [] gG [.raise, .raise, .call]
  let lsG := lsG ++ rejectCheck "allin-reject-next" gG1 (apply gG1 .nextHand)
  let lsG := lsG ++ rejectCheck "allin-reject-fold" gG1 (apply gG1 .fold)
  let lsG := lsG ++ rejectCheck "allin-reject-start" gG1 (startNextHand gG1 99)
  let lsG := lsG ++ rejectCheck "allin-reject-next-as" gG1 (applyAs gG1 .one .nextHand)
  -- Short all-in call refund across two hands.
  let configShort := Config.setBets (Config.setBlinds (Config.setStack (Config.new 8) 5) 1 2) 2 4
  let gH := gameWithTop configShort sampleTop
  let (lsH, gH1) := runActions "short" [] gH [.fold]
  let gH3 := (startNextHand gH1 9).1
  let lsH := lsH ++ [s!"step|short-start2|action=start_next_hand|event=start_next_hand", stateLine "short-2" gH3]
  let (lsH, gH4) := runActions "short2" lsH gH3 [.call, .check, .check, .check, .check, .bet, .call]
  let lsH := lsH ++ [stateLine "short-final" gH4]
  -- Tie split pot.
  let gI := gameWithTop (Config.new 13) splitTop
  let (lsI, gIf) := runActions "split" [] gI
    [.call, .check, .check, .check, .check, .check, .check]
  let lsI := lsI ++ [stateLine "split-final" gIf]
  lsA ++ lsB ++ lsC ++ lsD ++ lsE ++ lsF ++ lsG ++ lsH ++ lsI

def rejectScenarioLines : List String :=
  let config := Config.new 17
  let g0 := match newGame config with | .ok g => g | .error _ => initialGame config
  let ls0 := [stateLine "reject-initial" g0]
  let ls1 := ls0 ++ rejectCheck "wrong-player-call" g0 (applyAs g0 .one .call)
  let ls1 := ls1 ++ rejectCheck "illegal-bet" g0 (apply g0 .bet)
  let ls1 := ls1 ++ rejectCheck "illegal-check" g0 (apply g0 .check)
  let ls1 := ls1 ++ rejectCheck "next-in-progress" g0 (apply g0 .nextHand)
  let ls1 := ls1 ++ rejectCheck "start-in-progress" g0 (startNextHand g0 55)
  let ls1 := ls1 ++ rejectCheck "as-next-in-progress" g0 (applyAs g0 .one .nextHand)
  let g1 := (apply g0 .call).1
  let ls1 := ls1 ++ [stateLine "reject-after-call" g1]
  let ls2 := ls1 ++ rejectCheck "wrong-player-check" g1 (applyAs g1 .zero .check)
  let ls2 := ls2 ++ rejectCheck "illegal-bet-preflop" g1 (apply g1 .bet)
  let g2 := (apply g1 .check).1
  let ls2 := ls2 ++ [stateLine "reject-flop" g2]
  let ls2 := ls2 ++ rejectCheck "illegal-call-postflop" g2 (apply g2 .call)
  let ls2 := ls2 ++ rejectCheck "illegal-raise-postflop" g2 (apply g2 .raise)
  let g3 := (apply g2 .bet).1
  let ls3 := ls2 ++ rejectCheck "illegal-check-facing-bet" g3 (apply g3 .check)
  let ls3 := ls3 ++ rejectCheck "illegal-bet-facing-bet" g3 (apply g3 .bet)
  let g4 := (apply g3 .fold).1
  let ls3 := ls3 ++ [stateLine "reject-complete" g4]
  let ls3 := ls3 ++ rejectCheck "complete-check" g4 (apply g4 .check)
  let ls3 := ls3 ++ rejectCheck "complete-as-fold" g4 (applyAs g4 .one .fold)
  -- Setup errors.
  let ls3 := ls3 ++ configErrorCheck "new-cap0" (newGame (Config.setCap (Config.new 0) 0))
  let ls3 := ls3 ++ setupErrorCheck "short-deck" (fromPermutation (Config.new 0) ((List.finRange 52).take 24))
  let ls3 := ls3 ++ setupErrorCheck "duplicate-deck" (fromPermutation (Config.new 0) (List.replicate 52 (cardOf "AS")))
  let ls3 := ls3 ++ setupErrorCheck "length-two" (fromPermutation (Config.new 0) (cardListOf ["AS","KS"]))
  let ls3 := ls3 ++ setupErrorCheck "invalid-config-deck" (fromPermutation (Config.setBlinds (Config.new 0) 3 2) (List.finRange 52))
  ls3

def maskedLines : List String :=
  let config := Config.new 0xDEADBEEFCAFEBABE
  let g0 := gameWithTop config royalTop
  let v0 := g0.maskedView .zero
  let v1 := g0.maskedView .one
  let ls := [viewLine "preflop-view0" v0, viewLine "preflop-view1" v1]
  let g1 := (apply g0 .call).1
  let g2 := (apply g1 .check).1
  let vf0 := g2.maskedView .zero
  let vf1 := g2.maskedView .one
  let ls := ls ++ [viewLine "flop-view0" vf0, viewLine "flop-view1" vf1]
  let (_, gDone) := runActions "masked" [] g2
    [.check, .check, .check, .check, .check, .check]
  let vd0 := gDone.maskedView .zero
  let vd1 := gDone.maskedView .one
  ls ++ [viewLine "done-view0" vd0, viewLine "done-view1" vd1] ++
    outcomeLines "masked-done" gDone

def priorityActions : List Action := [.raise, .bet, .call, .check, .fold]

def pickPolicy (g : Game) : Option Action :=
  if g.isHandComplete then
    if g.isMatchOver then none else some .nextHand
  else priorityActions.find? (fun a => g.legalActions.contains a)

def runSession (fuel : Nat) (g : Game) (i : Nat) (lines : List String) :
    List String × Game :=
  match fuel with
  | 0 => (lines ++ [stateLine s!"session-cap-{i}" g], g)
  | fuel + 1 =>
      match pickPolicy g with
      | none => (lines ++ [s!"session|end|step={i}|hand={g.handNumber}|match_over={boolStr g.isMatchOver}|winner={optSeatStr g.matchWinner?}|stacks={g.p0.stack},{g.p1.stack}|hash={hexU64 g.stateHash}"], g)
      | some action =>
          let res := apply g action
          match res.2 with
          | .error r =>
              (lines ++ [s!"session|step={i}|hand={g.handNumber}|action={action.name}|error={rejectStr r}|hash={hexU64 res.1.stateHash}"], res.1)
          | .ok e =>
              let g1 := res.1
              let line := s!"session|step={i}|hand={g.handNumber}|action={action.name}|event={eventString e}|stacks={g1.p0.stack},{g1.p1.stack}|pot={g1.pot}|complete={boolStr g1.isHandComplete}|match_over={boolStr g1.isMatchOver}|hash={hexU64 g1.stateHash}"
              let lines1 := lines ++ [line]
              if g1.isHandComplete then
                let lines2 := lines1 ++ outcomeLines s!"session-hand-{g1.handNumber}" g1
                runSession fuel g1 (i + 1) lines2
              else
                runSession fuel g1 (i + 1) lines1

def sessionLines : List String :=
  let config := Config.setBets (Config.setBlinds (Config.setStack (Config.new 123) 20) 1 2) 2 4
  let g0 := match newGame config with | .ok g => g | .error _ => initialGame config
  let (ls, gf) := runSession 120 g0 0 [stateLine "session-start" g0]
  ls ++ [stateLine "session-final" gf]

def report : String :=
  let header := ["# ldlt-poker conformance report",
    s!"meta|state_hash_version=1",
    s!"meta|defaults|stack={DEFAULT_STARTING_STACK}|sb={DEFAULT_SMALL_BLIND}|bb={DEFAULT_BIG_BLIND}|sbet={DEFAULT_SMALL_BET}|bbet={DEFAULT_BIG_BET}|cap={DEFAULT_MAX_RAISES}"]
  let all := header ++ ["# config"] ++ configLines ++
    ["# evaluator"] ++ evalLines ++
    ["# shuffle and hash"] ++ hashDealLines ++
    ["# betting"] ++ scenarioBettingLines ++
    ["# rejects"] ++ rejectScenarioLines ++
    ["# masked views"] ++ maskedLines ++
    ["# session"] ++ sessionLines
  String.intercalate "\n" all ++ "\n"

end PokerConformance

def main : IO Unit :=
  IO.print PokerConformance.report
