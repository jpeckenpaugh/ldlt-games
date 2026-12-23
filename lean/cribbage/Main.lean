import Std
import LdltCribbage

/-!
# Rust/Lean conformance oracle for `ldlt-cribbage`

Emits a deterministic report covering golden deals/hashes, scoring vectors,
pegging scenarios (fifteens, pairs/runs, go/reset), show ordering, match-end
rules, rejects/no-mutation, scripted first-legal hands, and phased masked-view
redaction. `rust_conformance` produces the identical report directly from the
Rust crate; `check_conformance.sh` compares them byte-for-byte.
-/

open LdltCribbage

namespace CribbageConformance

def boolStr (b : Bool) : String := if b then "true" else "false"
def boolBit (b : Bool) : String := if b then "1" else "0"

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexU64 (x : UInt64) : String :=
  let rec go (k n : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k + 1 => go k (n / 16) (hexDigit (n % 16) :: acc)
  "0x" ++ String.ofList (go 16 x.toNat [])

def fmtNatList (xs : List Nat) : String :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.map toString)

def fmtCardList (xs : List Card) : String :=
  fmtNatList (xs.map (fun c => c.val))

def fmtActionList (xs : List Action) : String :=
  if xs.isEmpty then "-" else String.intercalate ";" (xs.map Action.asString)

def fmtPair (p : Nat × Nat) : String := s!"{p.1}:{p.2}"

def fmtOptSeat : Option Seat → String
  | none => "-"
  | some s => toString s.index

def fmtOptCard : Option Card → String
  | none => "-"
  | some c => toString c.val

def fmtOptStage : Option ShowStage → String
  | none => "-"
  | some s => s.asString

def fmtHandScore (s : HandScore) : String :=
  s!"{s.fifteens},{s.pairs},{s.runs},{s.flush},{s.nobs},{s.total}"

def fmtPegPlay (p : PegPlay) : String :=
  s!"({p.player.index},{p.card.val},{p.count},{boolBit p.fifteen},{boolBit p.thirtyOne},{p.pairs},{p.runs},{p.lastCard},{p.points})"

def fmtPegging (plays : List PegPlay) : String :=
  if plays.isEmpty then "-"
  else String.intercalate ";" (plays.map fmtPegPlay)

def fmtResult (r : HandResult) : String :=
  s!"R(dealer={r.dealer.index},starter={r.starter.val},heels={r.heels},peg={fmtPair r.peggingPoints},peg15={fmtPair r.peggingFifteens},peg31={fmtPair r.peggingThirtyOnes},pegPairs={fmtPair r.peggingPairs},pegRuns={fmtPair r.peggingRuns},pegLast={fmtPair r.peggingLastCard},hand0={fmtHandScore r.handScores.1},hand1={fmtHandScore r.handScores.2},crib={fmtHandScore r.cribScore},crib_owner={r.cribOwner.index},this={fmtPair r.pointsThisHand},final={fmtPair r.finalScores},winner={fmtOptSeat r.winner},over={boolStr r.gameOver},stages={r.stagesCounted})"

def fmtOptResult : Option HandResult → String
  | none => "-"
  | some r => fmtResult r

def gameKey (g : Game) : String :=
  s!"phase={g.phase.asString} stage={fmtOptStage g.showStage} dealer={g.dealer.index} current={fmtOptSeat g.currentPlayer} hand_number={g.handNumber} scores={fmtPair g.scores} count={g.runningCount} round_last={fmtOptSeat g.roundLastPlayer} go={boolStr (g.hasSaidGo .zero)},{boolStr (g.hasSaidGo .one)} hands=[{fmtCardList (g.hand .zero)};{fmtCardList (g.hand .one)}] kept=[{fmtCardList (g.keptHand .zero)};{fmtCardList (g.keptHand .one)}] crib=[{fmtCardList g.crib}] starter={fmtOptCard g.starter?} result={fmtOptResult g.handResult} winner={fmtOptSeat g.winner} over={boolStr g.winner.isSome} pegging={fmtPegging g.pegging} hash={hexU64 (stateHash g)}"

def maskedKey (v : MaskedView) : String :=
  let oppHand :=
    match v.opponentHand with
    | none => "hidden"
    | some h => s!"visible[{fmtCardList h}]"
  let crib :=
    match v.crib with
    | none => "hidden"
    | some h => s!"visible[{fmtCardList h}]"
  s!"viewer={v.viewer.index} phase={v.phase.asString} stage={fmtOptStage v.showStage} dealer={v.dealer.index} current={fmtOptSeat v.currentPlayer} hand_number={v.handNumber} winning_score={v.winningScore} scores={fmtPair v.scores} count={v.runningCount} starter={fmtOptCard v.starter} viewer_hand=[{fmtCardList v.viewerHand}] viewer_kept=[{fmtCardList v.viewerKeptHand}] opp_count={v.opponentHandCount} opp_hand={oppHand} crib_count={v.cribCount} crib={crib} pegging={fmtPegging v.pegging} result={boolStr v.handResult.isSome} winner={fmtOptSeat v.winner} over={boolStr v.isMatchOver} legal=[{fmtActionList v.legalMoves}]"

def cardOfIndex (n : Nat) : Card := cardOf (n / 13) (n % 13)

def allCards : List Card := (List.range 52).map cardOfIndex

def remainingCards (used : List Card) : List Card :=
  allCards.filter (fun c => !decide (c ∈ used))

def permutation (nonDealer dealer : List Card) (starter : Card) : List Card :=
  let base :=
    (List.range 6).foldl
      (fun p i =>
        let a := listGetD nonDealer i defaultCard
        let b := listGetD dealer i defaultCard
        listSet (listSet p (2 * i) a) (2 * i + 1) b)
      (List.replicate 52 defaultCard)
  let base := listSet base 12 starter
  let used := nonDealer ++ dealer ++ [starter]
  let unused := allCards.filter (fun c => !decide (c ∈ used))
  let (perm, _) :=
    unused.foldl (fun (p, slot) c => (listSet p slot c, slot + 1)) (base, 13)
  perm

def rigGame (nonDealer dealer : List Card) (starter : Card) (config : Config) : Game :=
  match Game.fromPermutation config (permutation nonDealer dealer starter) with
  | .ok g => g
  | .error _ => Game.new config

def mustApplyAs (g : Game) (seat : Seat) (a : Action) : Game :=
  match g.applyAs seat a with
  | .ok (g', _) => g'
  | .error _ => g

def rigPegging (dealer nonDealer : List Card) (starter : Card) (config : Config) : Game :=
  let used := dealer ++ nonDealer ++ [starter]
  let rem := remainingCards used
  let r0 := listGetD rem 0 defaultCard
  let r1 := listGetD rem 1 defaultCard
  let r2 := listGetD rem 2 defaultCard
  let r3 := listGetD rem 3 defaultCard
  let ndPerm := nonDealer.take 4 ++ [r0, r1]
  let dPerm := dealer.take 4 ++ [r2, r3]
  let g0 := rigGame ndPerm dPerm starter config
  let g1 := mustApplyAs g0 .one (.discard r0 r1)
  mustApplyAs g1 .zero (.discard r2 r3)

def applySeq (g : Game) (actions : List (Option Seat × Action)) : Game :=
  actions.foldl
    (fun g (seatOpt, a) =>
      match seatOpt with
      | none =>
          match g.apply a with
          | .ok (g', _) => g'
          | .error _ => g
      | some s =>
          match g.applyAs s a with
          | .ok (g', _) => g'
          | .error _ => g)
    g

def runActions (label : String) (g : Game) (actions : List (Option Seat × Action)) :
    Game × List String :=
  let rec go (g : Game) (idx : Nat) (acc : List String) :
      List (Option Seat × Action) → Game × List String
    | [] => (g, acc.reverse)
    | (seatOpt, a) :: rest =>
        let before := g
        let res :=
          match seatOpt with
          | none => g.apply a
          | some s => g.applyAs s a
        match res with
        | .ok (g', e) =>
            let line :=
              s!"{label} step={idx} seat={fmtOptSeat seatOpt} action={a.asString} -> ok actor={e.actor.index} points={fmtPair e.points} phase={e.phaseBefore.asString}->{e.phaseAfter.asString} revealed={fmtOptCard e.revealedStarter} stage={fmtOptStage e.countedStage} match_over={boolStr e.matchOver} {gameKey g'}"
            go g' (idx + 1) (line :: acc) rest
        | .error er =>
            let unchanged :=
              decide (g = before) && (stateHash g == stateHash before)
            let line :=
              s!"{label} step={idx} seat={fmtOptSeat seatOpt} action={a.asString} -> err {er.asString} unchanged={boolStr unchanged} hash={hexU64 (stateHash g)}"
            go g (idx + 1) (line :: acc) rest
  go g 0 [] actions

def playFirstLegalLoop (g : Game) : Nat → Game × Nat
  | 0 => (g, 0)
  | fuel + 1 =>
      if g.phase = .handComplete then (g, 0)
      else
        match g.legalMoves with
        | a :: _ =>
            match g.apply a with
            | .ok (g', _) =>
                let (g'', n) := playFirstLegalLoop g' fuel
                (g'', n + 1)
            | .error _ => (g, 0)
        | [] => (g, 0)

def playWhilePegging (g : Game) : Nat → Game × Nat
  | 0 => (g, 0)
  | fuel + 1 =>
      if g.phase = .pegging then
        match g.legalMoves with
        | a :: _ =>
            match g.apply a with
            | .ok (g', _) =>
                let (g'', n) := playWhilePegging g' fuel
                (g'', n + 1)
            | .error _ => (g, 0)
        | [] => (g, 0)
      else (g, 0)

def defaultMatchLoop (configSeed : UInt64) (g : Game) (handsCount : Nat) :
    Nat → Game × Nat
  | 0 => (g, handsCount)
  | fuel + 1 =>
      if g.winner.isSome then (g, handsCount)
      else if g.phase = .handComplete then
        let nextSeed := configSeed + UInt64.ofNat handsCount
        match g.startNextHand nextSeed with
        | .ok g' => defaultMatchLoop configSeed g' (handsCount + 1) fuel
        | .error _ => (g, handsCount)
      else
        match g.legalMoves with
        | a :: _ =>
            match g.apply a with
            | .ok (g', _) => defaultMatchLoop configSeed g' handsCount fuel
            | .error _ => (g, handsCount)
        | [] => (g, handsCount)

def findMissingCard (g : Game) : Card :=
  let rec go : List Card → Card
    | [] => defaultCard
    | c :: cs =>
        if c ∈ g.hand .zero ∨ c ∈ g.hand .one then go cs else c
  go allCards

def card (i : Nat) : Card := cardOfIndex i

def scoringVectors : List (String × List Card) :=
  [ ("hand29", [card 3, card 16, card 29, card 48, card 42])
  , ("hand28_jack_starter", [card 3, card 16, card 29, card 42, card 35])
  , ("hand28_ten_starter", [card 3, card 16, card 29, card 42, card 21])
  , ("hand24", [card 2, card 15, card 29, card 42, card 4])
  , ("hand20_double_double", [card 1, card 14, card 28, card 41, card 3])
  , ("double_run14", [card 2, card 16, card 29, card 43, card 5])
  , ("run_five7", [card 12, card 13, card 27, card 41, card 3])
  , ("no_wrap7", [card 10, card 24, card 38, card 39, card 1])
  , ("run_three5", [card 1, card 15, card 29, card 46, card 11])
  , ("pair_royal6", [card 5, card 18, card 31, card 0, card 50])
  , ("four_kind12", [card 5, card 18, card 31, card 44, card 0])
  , ("flush_five10", [card 0, card 2, card 5, card 7, card 1])
  , ("flush_four_hand6", [card 0, card 2, card 5, card 7, card 21])
  , ("flush_five_k", [card 0, card 2, card 5, card 7, card 11])
  , ("nobs3", [card 9, card 16, card 31, card 46, card 0])
  , ("no_nobs", [card 22, card 16, card 31, card 46, card 0])
  , ("zero", [card 0, card 15, card 30, card 45, card 50])
  , ("go_dealer_hand8", [card 6, card 20, card 33, card 47, card 0])
  , ("go_non_dealer_hand7", [card 8, card 17, card 31, card 45, card 0])
  , ("go_crib14", [card 0, card 1, card 2, card 3, card 4]) ]

def goActions : List (Option Seat × Action) :=
  [ (some .one, .playCard (card 8))
  , (some .zero, .playCard (card 47))
  , (some .one, .playCard (card 17))
  , (some .zero, .go)
  , (some .one, .go)
  , (some .one, .playCard (card 45))
  , (some .zero, .playCard (card 6))
  , (some .one, .playCard (card 31))
  , (some .zero, .go)
  , (some .zero, .playCard (card 20))
  , (some .zero, .playCard (card 33)) ]

def goRig (config : Config) : Game :=
  rigPegging [card 47, card 20, card 33, card 6]
    [card 8, card 17, card 31, card 45] (card 0) config

def goShowActions : List (Option Seat × Action) :=
  [ (some .one, .countNext)
  , (some .zero, .countNext)
  , (some .zero, .countNext) ]

def mainReport : List String :=
  let header :=
    [ "ldlt-cribbage conformance report v1"
    , s!"constants hand_size={handSize} kept={keptHandSize} crib={cribSize} max_legal={maxLegalMoves} default_win={defaultWinningScore} deck={deckLen} starter_index={starterIndex}"
    ]

  -- Golden deals and hashes.
  let seeds : List UInt64 := [0, 1, 2, 7, 42, 99]
  let dealLines :=
    seeds.map (fun seed =>
      let perm := shuffledPermutation seed
      let g := Game.new (Config.new seed)
      s!"deal seed={seed.toNat} perm13={fmtCardList (perm.take 13)} hand0={fmtCardList (g.hand .zero)} hand1={fmtCardList (g.hand .one)} starter_perm={(listGetD perm 12 defaultCard).val} dealer={g.dealer.index} current={fmtOptSeat g.currentPlayer} hand_number={g.handNumber} hash={hexU64 (stateHash g)}")
  let perm0 := shuffledPermutation 0
  let gSwap := Game.new ((Config.new 0).withFirstDealer .one)
  let swapLine :=
    s!"deal_first_dealer seed=0 first_dealer=1 perm13={fmtCardList (perm0.take 13)} hand0={fmtCardList (gSwap.hand .zero)} hand1={fmtCardList (gSwap.hand .one)} starter_perm={(listGetD perm0 12 defaultCard).val} dealer={gSwap.dealer.index} current={fmtOptSeat gSwap.currentPlayer} hand_number={gSwap.handNumber} hash={hexU64 (stateHash gSwap)}"
  let gZeroScore := Game.new ((Config.new 1).withWinningScore 0)
  let configLine :=
    s!"config_normalize zero_score_to={gZeroScore.config.winningScore} default_seed={Config.new 0 |>.seed.toNat}"

  -- Scoring vectors.
  let scoreLines :=
    scoringVectors.map (fun (name, cards) =>
      let h := scoreHand cards
      let c := scoreCrib cards
      s!"score name={name} cards={fmtCardList cards} hand={fmtHandScore h} crib={fmtHandScore c}")

  -- Pegging scenarios.
  let pegFifteenG :=
    rigPegging [card 8, card 17, card 28, card 16]
      [card 3, card 30, card 21, card 42] (card 7) (Config.new 0)
  let pegFifteenActions : List (Option Seat × Action) :=
    [ (some .one, .playCard (card 3))
    , (some .zero, .playCard (card 8))
    , (some .one, .playCard (card 21))
    , (some .zero, .playCard (card 17))
    , (some .zero, .playCard (card 16))
    , (some .one, .playCard (card 42))
    , (some .zero, .playCard (card 28))
    , (some .one, .playCard (card 30)) ]
  let (_, pegFifteenLines) := runActions "pegging_fifteens_reset" pegFifteenG pegFifteenActions

  let pairRoyalG :=
    rigPegging [card 29, card 42, card 26, card 39]
      [card 3, card 16, card 0, card 13] (card 33) (Config.new 0)
  let pairRoyalActions : List (Option Seat × Action) :=
    [ (some .one, .playCard (card 3))
    , (some .zero, .playCard (card 29))
    , (some .one, .playCard (card 16))
    , (some .zero, .playCard (card 42))
    , (some .one, .playCard (card 0))
    , (some .zero, .playCard (card 26))
    , (some .one, .playCard (card 13))
    , (some .zero, .playCard (card 39)) ]
  let (_, pairRoyalLines) := runActions "pegging_pair_royal_runs" pairRoyalG pairRoyalActions

  let runsG :=
    rigPegging [card 15, card 43, card 32, card 8]
      [card 1, card 29, card 18, card 46] (card 39) (Config.new 0)
  let runsActions : List (Option Seat × Action) :=
    [ (some .one, .playCard (card 1))
    , (some .zero, .playCard (card 15))
    , (some .one, .playCard (card 29))
    , (some .zero, .playCard (card 43))
    , (some .one, .playCard (card 18))
    , (some .zero, .go)
    , (some .one, .go) ]
  let (_, runsLines) := runActions "pegging_consecutive_runs" runsG runsActions

  -- Go scenario with rejections inserted, full show, and hand-complete reject.
  let goG := goRig (Config.new 0)
  let goRejectActions : List (Option Seat × Action) :=
    [ (some .zero, .playCard (card 8))
    , (none, .playCard (card 47))
    , (none, .discard (card 8) (card 17))
    , (none, .go)
    , (some .one, .playCard (card 8))
    , (some .zero, .playCard (card 47))
    , (some .one, .playCard (card 17))
    , (some .zero, .playCard (card 6))
    , (some .zero, .go)
    , (some .one, .go)
    , (some .one, .playCard (card 45))
    , (some .zero, .playCard (card 6))
    , (some .one, .playCard (card 31))
    , (some .zero, .go)
    , (some .zero, .playCard (card 20))
    , (some .zero, .playCard (card 33))
    , (some .zero, .countNext)
    , (none, .playCard (card 20))
    , (some .one, .countNext)
    , (some .zero, .countNext)
    , (some .zero, .countNext)
    , (none, .countNext)
    , (none, .go) ]
  let goSetupLine := s!"setup name=go_scenario {gameKey goG}"
  let (_, goLines) := runActions "go_scenario" goG goRejectActions

  -- 29 hand show via first-legal pegging.
  let show29Start :=
    rigPegging [card 12, card 14, card 31, card 46]
      [card 3, card 16, card 29, card 48] (card 42) (Config.new 0)
  let (show29AtShow, show29Steps) := playWhilePegging show29Start 200
  let show29Setup :=
    s!"show29 setup steps={show29Steps} {gameKey show29AtShow}"
  let (_, show29Lines) := runActions "show29" show29AtShow
    [ (some .one, .countNext)
    , (some .zero, .countNext)
    , (some .zero, .countNext) ]

  -- Match-end scenarios.
  let heelsND := [card 0, card 14, card 28, card 42, card 4, card 18]
  let heelsD := [card 32, card 46, card 8, card 22, card 36, card 50]
  let heelsNormal := rigGame heelsND heelsD (card 9) (Config.new 0)
  let (_, heelsNormalLines) := runActions "heels_normal" heelsNormal
    [ (some .one, .discard (card 0) (card 14))
    , (some .zero, .discard (card 32) (card 46)) ]
  let heelsEndG := rigGame heelsND heelsD (card 9)
    ((Config.new 0).withWinningScore 2)
  let (heelsEndAfter, heelsEndLines) := runActions "match_end_heels" heelsEndG
    [ (some .one, .discard (card 0) (card 14))
    , (some .zero, .discard (card 32) (card 46))
    , (some .zero, .go) ]
  let heelsApiLines :=
    [ (match heelsEndAfter.startNextHand 1 with
       | .ok _ => "api start_next_hand_match_over result=ok"
       | .error e => s!"api start_next_hand_match_over result=err:{e.asString} unchanged={boolStr (stateHash heelsEndAfter == stateHash heelsEndAfter)} hash={hexU64 (stateHash heelsEndAfter)}")
    , (match heelsEndAfter.dealWithPermutation (shuffledPermutation 1) with
       | .ok _ => "api deal_with_permutation_match_over result=ok"
       | .error e => s!"api deal_with_permutation_match_over result=err:{e.asString} unchanged=true hash={hexU64 (stateHash heelsEndAfter)}")
    , (match heelsEndAfter.startNextHandWithPermutation (shuffledPermutation 1) with
       | .ok _ => "api start_next_hand_with_permutation_match_over result=ok"
       | .error e => s!"api start_next_hand_with_permutation_match_over result=err:{e.asString} unchanged=true hash={hexU64 (stateHash heelsEndAfter)}")
    ]

  let pegEndG :=
    rigPegging [card 28, card 0, card 44, card 19]
      [card 3, card 17, card 33, card 50] (card 1)
      ((Config.new 0).withWinningScore 2)
  let (_, pegEndLines) := runActions "match_end_pegging" pegEndG
    [ (some .one, .playCard (card 3))
    , (some .zero, .playCard (card 28))
    , (some .one, .playCard (card 17))
    , (some .zero, .go) ]

  let showEndG := goRig ((Config.new 0).withWinningScore 9)
  let showEndSetup := s!"setup name=match_end_show {gameKey showEndG}"
  let showEndActions := goActions ++ [(some .one, .countNext), (none, .countNext)]
  let (_, showEndLines) := runActions "match_end_show" showEndG showEndActions

  let defaultStart := Game.new (Config.new 7)
  let (defaultFinal, defaultHands) := defaultMatchLoop 7 defaultStart 1 10000
  let defaultLine :=
    s!"match_default hands={defaultHands} hand_number={defaultFinal.handNumber} scores={fmtPair defaultFinal.scores} winner={fmtOptSeat defaultFinal.winner} phase={defaultFinal.phase.asString} hash={hexU64 (stateHash defaultFinal)}"

  -- Scripted first-legal hands.
  let scriptedLines :=
    [0, 11, 123, 1234].map (fun seed =>
      let start := Game.new (Config.new (UInt64.ofNat seed))
      let (done, steps) := playFirstLegalLoop start 200
      s!"scripted_hand seed={seed} steps={steps} {gameKey done}")

  -- Discard-phase rejects and API probes.
  let discardG := Game.new (Config.new 11)
  let dh := discardG.hand .one
  let d0 := listGetD dh 0 defaultCard
  let d1 := listGetD dh 1 defaultCard
  let missing := findMissingCard discardG
  let discardRejectActions : List (Option Seat × Action) :=
    [ (some .zero, .discard d0 d1)
    , (none, .go)
    , (none, .playCard d0)
    , (none, .countNext)
    , (none, .discard d0 d0)
    , (none, .discard d0 missing)
    , (some .zero, .countNext) ]
  let (discardAfterRejects, discardRejectLines) :=
    runActions "discard_phase_reject" discardG discardRejectActions
  let discardApiLines :=
    [ (match discardAfterRejects.startNextHand 12 with
       | .ok _ => "api start_next_hand_in_progress result=ok"
       | .error e => s!"api start_next_hand_in_progress result=err:{e.asString} unchanged=true hash={hexU64 (stateHash discardAfterRejects)}")
    , (match discardAfterRejects.startNextHandWithPermutation (shuffledPermutation 12) with
       | .ok _ => "api start_next_hand_with_permutation_in_progress result=ok"
       | .error e => s!"api start_next_hand_with_permutation_in_progress result=err:{e.asString} unchanged=true hash={hexU64 (stateHash discardAfterRejects)}")
    ]

  -- Invalid permutation probes.
  let p5 := shuffledPermutation 5
  let dupPerm := listSet p5 51 (listGetD p5 0 defaultCard)
  let dupCard := listGetD p5 0 defaultCard
  let dupResult :=
    match Game.fromPermutation (Config.new 5) dupPerm with
    | .ok _ => "ok"
    | .error e => s!"err:{e.asString}"
  let shortResult :=
    match Game.fromDeck (Config.new 5) (p5.take 51) with
    | .ok _ => "ok"
    | .error e => s!"err:{e.asString}"
  let dealErrorLines :=
    [ s!"deal_error duplicate card={dupCard.val} result={dupResult}"
    , s!"deal_error short count=51 result={shortResult}" ]

  -- Masked view phase coverage.
  let maskedInit := Game.new (Config.new 0)
  let maskLinesInit :=
    [ s!"masked label=initial seat=0 {maskedKey (MaskedView.build maskedInit .zero)}"
    , s!"masked label=initial seat=1 {maskedKey (MaskedView.build maskedInit .one)}" ]
  let discardOneAction :=
    match maskedInit.legalMoves with
    | a :: _ => a
    | [] => .go
  let maskedAfterOne :=
    match maskedInit.apply discardOneAction with
    | .ok (g', _) => g'
    | .error _ => maskedInit
  let maskLinesAfterOne :=
    [ s!"masked label=after_one_discard seat=0 {maskedKey (MaskedView.build maskedAfterOne .zero)}"
    , s!"masked label=after_one_discard seat=1 {maskedKey (MaskedView.build maskedAfterOne .one)}" ]
  let discardTwoAction :=
    match maskedAfterOne.legalMoves with
    | a :: _ => a
    | [] => .go
  let maskedAfterTwo :=
    match maskedAfterOne.apply discardTwoAction with
    | .ok (g', _) => g'
    | .error _ => maskedAfterOne
  let maskLinesAfterTwo :=
    [ s!"masked label=after_two_discards seat=0 {maskedKey (MaskedView.build maskedAfterTwo .zero)}"
    , s!"masked label=after_two_discards seat=1 {maskedKey (MaskedView.build maskedAfterTwo .one)}" ]

  let goMaskStart := goRig (Config.new 0)
  let goPrefix1 := applySeq goMaskStart (goActions.take 1)
  let goPrefix3 := applySeq goMaskStart (goActions.take 3)
  let goAtShow := applySeq goMaskStart goActions
  let goAtDealerShow :=
    match goAtShow.applyAs .one .countNext with
    | .ok (g', _) => g'
    | .error _ => goAtShow
  let goAtCrib :=
    match goAtDealerShow.applyAs .zero .countNext with
    | .ok (g', _) => g'
    | .error _ => goAtDealerShow
  let goComplete :=
    match goAtCrib.applyAs .zero .countNext with
    | .ok (g', _) => g'
    | .error _ => goAtCrib
  let bothSeats (label : String) (g : Game) : List String :=
    [ s!"masked label={label} seat=0 {maskedKey (MaskedView.build g .zero)}"
    , s!"masked label={label} seat=1 {maskedKey (MaskedView.build g .one)}" ]
  let maskLinesGo :=
    bothSeats "pegging_after_1_play" goPrefix1 ++
    bothSeats "pegging_count_26" goPrefix3 ++
    bothSeats "show_non_dealer_hand" goAtShow ++
    bothSeats "show_dealer_hand" goAtDealerShow ++
    bothSeats "show_crib" goAtCrib ++
    bothSeats "hand_complete" goComplete

  header ++
  dealLines ++
  [swapLine, configLine] ++
  scoreLines ++
  [s!"setup name=pegging_fifteens_reset {gameKey pegFifteenG}"] ++ pegFifteenLines ++
  [s!"setup name=pegging_pair_royal_runs {gameKey pairRoyalG}"] ++ pairRoyalLines ++
  [s!"setup name=pegging_consecutive_runs {gameKey runsG}"] ++ runsLines ++
  [goSetupLine] ++ goLines ++
  [show29Setup] ++ show29Lines ++
  [s!"setup name=heels_normal {gameKey heelsNormal}"] ++ heelsNormalLines ++
  [s!"setup name=match_end_heels {gameKey heelsEndG}"] ++ heelsEndLines ++ heelsApiLines ++
  [s!"setup name=match_end_pegging {gameKey pegEndG}"] ++ pegEndLines ++
  [showEndSetup] ++ showEndLines ++
  [defaultLine] ++
  scriptedLines ++
  [s!"setup name=discard_phase_reject {gameKey discardG}"] ++ discardRejectLines ++ discardApiLines ++
  dealErrorLines ++
  maskLinesInit ++ maskLinesAfterOne ++ maskLinesAfterTwo ++ maskLinesGo

end CribbageConformance

def main : IO Unit := do
  IO.println (String.intercalate "\n" CribbageConformance.mainReport)
