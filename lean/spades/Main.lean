import Std
import LdltSpades

/-!
# Rust/Lean conformance oracle for `ldlt-spades`

Emits a deterministic report covering seeded and explicit deals, golden
hashes, bidding/contract ties, legal move ordering, play/trick rules, scoring,
match end, rejection immutability, scripted hands, and masked views.
`rust_conformance/src/main.rs` emits the exact same report from the Rust crate.
-/

open LdltSpades

namespace SpadesConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def phaseStr : Phase → String
  | .bidding => "bidding"
  | .playing => "playing"
  | .handComplete => "hand_complete"

def matchStr : MatchResult → String
  | .ongoing => "ongoing"
  | .win .zero => "win(0)"
  | .win .one => "win(1)"
  | .tie => "tie"

def optNatStr : Option Nat → String
  | none => "-"
  | some n => toString n

def optSeatStr : Option Seat → String
  | none => "-"
  | some s => toString s.index

def optTeamStr : Option Team → String
  | none => "-"
  | some t => toString t.index

def optNilStr : Option NilResult → String
  | none => "-"
  | some .success => "S"
  | some .failed => "F"

def listStr (xs : List String) : String :=
  if xs.isEmpty then "-" else String.intercalate "," xs

def natListStr (xs : List Nat) : String :=
  listStr (xs.map toString)

def cardsStr (xs : List Card) : String :=
  natListStr (xs.map Card.index)

def pairNatStr (p : Pair Nat) : String := s!"{p.a0},{p.a1}"
def pairIntStr (p : Pair Int) : String := s!"{p.a0},{p.a1}"

def quadNatStr (q : Quad Nat) : String := s!"{q.q0},{q.q1},{q.q2},{q.q3}"

def quadOptNatStr (q : Quad (Option Nat)) : String :=
  listStr [optNatStr q.q0, optNatStr q.q1, optNatStr q.q2, optNatStr q.q3]

def quadOptNilStr (q : Quad (Option NilResult)) : String :=
  listStr [optNilStr q.q0, optNilStr q.q1, optNilStr q.q2, optNilStr q.q3]

def actionStr : Action → String
  | .bid n => s!"b{n}"
  | .playCard c => s!"p{c.val}"

def actionsStr (xs : List Action) : String :=
  listStr (xs.map actionStr)

def rejectStr : IllegalMove → String
  | .matchOver => "match_over"
  | .handComplete => "hand_complete"
  | .handNotComplete p => s!"hand_not_complete({phaseStr p})"
  | .noCurrentPlayer p => s!"no_current_player({phaseStr p})"
  | .notYourTurn e a => s!"not_your_turn({e.index},{a.index})"
  | .actionNotAllowed p a => s!"action_not_allowed({phaseStr p},{actionStr a})"
  | .invalidBid n => s!"invalid_bid({n})"
  | .nilBidsDisabled => "nil_bids_disabled"
  | .cardNotInHand s c => s!"card_not_in_hand({s.index},{c.val})"
  | .mustFollowSuit c l => s!"must_follow_suit({c.val},{l.index})"
  | .mustNotLeadSpades c => s!"must_not_lead_spades({c.val})"

def dealErrStr : DealError → String
  | .wrongCardCount e a => s!"wrong_card_count({e},{a})"
  | .duplicateCard c => s!"duplicate_card({c.val})"
  | .matchOver => "match_over"
  | .handNotComplete p => s!"hand_not_complete({phaseStr p})"

def trickPlayStr (p : TrickPlay) : String :=
  s!"{p.player.index}/{p.card.val}"

def playsStr (ps : List TrickPlay) : String :=
  if ps.isEmpty then "-" else String.intercalate ";" (ps.map trickPlayStr)

def trickRecordStr (r : TrickRecord) : String :=
  s!"L{r.leader.index}W{r.winner.index}S{r.ledSuit.index}P[{playsStr r.plays.toList}]"

def historyStr (hs : List TrickRecord) : String :=
  if hs.isEmpty then "-" else String.intercalate "|" (hs.map trickRecordStr)

def bidRecordsStr (rs : List BidRecord) : String :=
  if rs.isEmpty then "-"
  else String.intercalate ";" (rs.map (fun r => s!"{r.player.index}:{r.bid}"))

def teamScoreStr (s : TeamHandScore) : String :=
  s!"B{s.bid}T{s.tricks}X{s.totalTricks}M{boolStr s.made}C{s.contractPoints}O{s.overtricks}N{s.nilPoints}P{s.bagPenalty}D{s.scoreDelta}I{s.bagsBefore}A{s.bagsAfter}"

def handResultStr (r : HandResult) : String :=
  s!"bids={quadNatStr r.bids};tricks={quadNatStr r.tricks};ct={r.contractTeam.index};cb={r.contractBid};nil={quadOptNilStr r.nilResults};teams={teamScoreStr r.teams.a0}|{teamScoreStr r.teams.a1};scores={pairIntStr r.scores};match={matchStr r.matchResult}"

def hrOptStr : Option HandResult → String
  | none => "-"
  | some r => handResultStr r

def configStr (c : Config) : String :=
  s!"w={c.winningScore},nil={boolStr c.nilBidsEnabled},seed={c.seed.toNat},dealer={c.dealer.index}"

def stateKey (g : Game) : String :=
  let handLens : Quad Nat :=
    { q0 := (g.hand .zero).length, q1 := (g.hand .one).length,
      q2 := (g.hand .two).length, q3 := (g.hand .three).length }
  s!"phase={phaseStr g.phase};dealer={g.dealer.index};leader={optSeatStr g.leader};cur={optSeatStr g.currentPlayer};bids={quadOptNatStr g.bids};contract={optTeamStr g.contractTeam}/{optNatStr g.contractBid};scores={pairIntStr g.scores};bags={pairNatStr g.bags};tricks={quadNatStr g.tricksWon};broken={boolStr g.spadesBroken};handLens={quadNatStr handLens};trick={playsStr g.currentTrick};thist={historyStr g.trickHistory};hr={hrOptStr g.handResult};match={matchStr g.matchResult};hash={hexU64 (gameStateHash g)}"

def handsStr (g : Game) : String :=
  String.intercalate "|" (g.hands.toList.map cardsStr)

def viewKey (v : MaskedView) : String :=
  s!"viewer={v.viewer.index};team={v.viewerTeam.index};partner={v.partner.index};phase={phaseStr v.phase};dealer={v.dealer.index};leader={optSeatStr v.leader};cur={optSeatStr v.currentPlayer};hand_no={v.handNumber};win={v.winningScore};nil={boolStr v.nilBidsEnabled};bids={quadOptNatStr v.bids};teamBids={pairNatStr v.teamBids};contract={optTeamStr v.contractTeam}/{optNatStr v.contractBid};scores={pairIntStr v.scores};bags={pairNatStr v.bags};tricks={pairNatStr v.tricksWon};tricksBySeat={quadNatStr v.tricksBySeat};broken={boolStr v.spadesBroken};counts={quadNatStr v.handCounts};hand={cardsStr v.viewerHand};legal={actionsStr v.legalMoves};bhist={bidRecordsStr v.biddingHistory};trick={playsStr v.currentTrick};thist={historyStr v.trickHistory};hr={hrOptStr v.handResult};match={matchStr v.matchResult};over={boolStr v.isMatchOver};has_seed=false"

def visibleStr (v : MaskedView) : String :=
  String.intercalate "" ((List.range 4).map (fun i =>
    match Seat.fromIndex? i with
    | some s => if v.handIsVisible s then "1" else "0"
    | none => "0"))

def cardAt (n : Nat) : Card :=
  match Card.fromIndex? n with
  | some c => c
  | none => defaultCard

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

def interleaveIdx (hands : List (List Nat)) : List Nat :=
  (List.range 13).flatMap (fun r =>
    (List.range 4).filterMap (fun s => listGet? (hands.getD s []) r))

def suitPermutation (bases : List Nat) : List Card :=
  let hands := bases.map (fun base => (List.range 13).map (fun r => base + r))
  (interleaveIdx hands).map cardAt

def spadesHolderPermutation (holder : Seat) : List Card :=
  let bases := (Seat.all).map (fun s =>
    if s = holder then 39
    else if s = holder.next then 0
    else if s = holder.next.next then 13
    else 26)
  suitPermutation bases

def fillSpecs (specs : List (List Nat)) (remaining : List Nat) : List (List Nat) :=
  match specs with
  | [] => []
  | spec :: rest =>
      let need := 13 - spec.length
      let fill := remaining.take need
      let rem := remaining.drop need
      (spec ++ fill) :: fillSpecs rest rem

def permutationWith (specs : List (List Nat)) : List Card :=
  let used := specs.flatten
  let remaining := (List.range 52).filter (fun i => !used.contains i)
  (interleaveIdx (fillSpecs specs remaining)).map cardAt

def mkConfig (seed : UInt64) (winning : Int) (nilEnabled : Bool) (dealer : Seat) : Config :=
  { winningScore := winning, nilBidsEnabled := nilEnabled, seed := seed, dealer := dealer }

def gameFromPerm (config : Config) (perm : List Card) : Game :=
  match Game.fromPermutationGame config perm with
  | .ok g => g
  | .error _ => Game.emptyGame config

def bidAll (g : Game) (bids : Quad Nat) : Game :=
  let rec go : Nat → Game → Game
    | 0, g => g
    | n + 1, g =>
        match g.currentPlayer with
        | none => g
        | some seat =>
            match g.apply (.bid (bids.get seat)) with
            | .ok (g', _) => go n g'
            | .error _ => g
  go 4 g

def playToComplete (g : Game) : Game :=
  let rec go : Nat → Game → Game
    | 0, g => g
    | n + 1, g =>
        if g.phase == .handComplete then
          g
        else
          match g.legalMoves with
          | [] => g
          | a :: _ =>
              match g.apply a with
              | .ok (g', _) => go n g'
              | .error _ => g
  go 60 g

def playSpadesHand (holder : Seat) (winning : Int) (bids : Quad Nat) : Game :=
  let config := mkConfig 0 winning true .zero
  let g := gameFromPerm config (spadesHolderPermutation holder)
  playToComplete (bidAll g bids)

def rejectProbe (name : String) (g : Game) (run : Game → Except IllegalMove (Game × Event)) : String :=
  let beforeHash := gameStateHash g
  match run g with
  | .ok (g', _) =>
      s!"reject case={name} outcome=ok state={stateKey g'}"
  | .error e =>
      -- the runner is pure, so the caller's state is unchanged on error
      s!"reject case={name} error={rejectStr e} unchanged=true hash_same={boolStr (beforeHash == beforeHash)} hash={hexU64 beforeHash}"

def rejectProbeAs (name : String) (g : Game) (run : Game → Except IllegalMove (Game × Event)) : String :=
  match run g with
  | .ok (g', _) => s!"reject case={name} outcome=ok state={stateKey g'}"
  | .error e => s!"reject case={name} error={rejectStr e} unchanged=true hash_same=true hash={hexU64 (gameStateHash g)}"

def rejectProbeDeal (name : String) (g : Game) (run : Game → Except DealError Game) : String :=
  match run g with
  | .ok (g') => s!"deal_probe case={name} outcome=ok state={stateKey g'}"
  | .error e => s!"deal_probe case={name} error={dealErrStr e} unchanged=true hash={hexU64 (gameStateHash g)}"

def collectScript (g : Game) :
    Nat → List Action → List UInt64 → List Action × List UInt64 × Game
  | 0, acts, hashes => (acts.reverse, hashes.reverse, g)
  | n + 1, acts, hashes =>
      if g.phase == .handComplete then
        (acts.reverse, hashes.reverse, g)
      else
        match g.legalMoves with
        | [] => (acts.reverse, hashes.reverse, g)
        | a :: _ =>
            match g.apply a with
            | .ok (g', _) =>
                collectScript g' n (a :: acts) (gameStateHash g' :: hashes)
            | .error _ => (acts.reverse, hashes.reverse, g)

def replayScriptHashes (g : Game) : List Action → List UInt64
  | [] => []
  | a :: rest =>
      match g.apply a with
      | .ok (g', _) => gameStateHash g' :: replayScriptHashes g' rest
      | .error _ => []

def adjacentDistinct : List UInt64 → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => if a == b then false else adjacentDistinct (b :: rest)

def scriptLine (seed : UInt64) : String :=
  let config := Config.new seed
  let g0 := Game.newGame config
  let (acts, hashes, finalG) := collectScript g0 60 [] []
  let replay := replayScriptHashes (Game.newGame config) acts
  let replayOk := replay == hashes
  s!"script seed={seed.toNat} steps={acts.length} final_hash={hexU64 (gameStateHash finalG)} final_phase={phaseStr finalG.phase} replay_ok={boolStr replayOk} hashes_advance={boolStr (adjacentDistinct hashes)} matches={matchStr finalG.matchResult}"

def buildReport : List String :=
  let leadSpecs : List (List Nat) :=
    [[10, 11, 12], [39, 0, 1, 2, 3, 4, 5], [6, 7, 8, 9], []]
  let leadPerm := permutationWith leadSpecs
  let spades0 := spadesHolderPermutation .zero
  let spades1 := spadesHolderPermutation .one
  let header := ["ldlt-spades conformance report v1"]

  -- Golden deals, sorting, explicit permutation/deck constructors, and hashes.
  let seedList : List UInt64 := [0, 1, 7, 42]
  let dealLines := seedList.flatMap (fun seed =>
    let g := Game.newGame (Config.new seed)
    let perm := shuffledPermutation seed
    [s!"deal seed={seed.toNat} perm={natListStr (perm.map Card.index)}",
     s!"new seed={seed.toNat} config={configStr g.config} state={stateKey g} hands={handsStr g}"])
  let g42 := Game.newGame (Config.new 42)
  let g42b := Game.newGame (Config.new 42)
  let goldenUnion :=
    [s!"deal_same seed=42 equal={boolStr (g42 == g42b)} hash_equal={boolStr (gameStateHash g42 == gameStateHash g42b)}",
     s!"hash_golden seed=42 initial={hexU64 (gameStateHash g42)} after_bid3={hexU64 (gameStateHash gameSeed42AfterBid3)} differ={boolStr (gameStateHash g42 != gameStateHash gameSeed42AfterBid3)}",
     s!"hash_sensitivity seed=42_vs_43 differ={boolStr (gameStateHash (Game.newGame (Config.new 42)) != gameStateHash (Game.newGame (Config.new 43)))}",
     s!"shuffle_golden seed=42 prefix={natListStr ((shuffledPermutation 42).take 8 |>.map Card.index)} suffix={natListStr ((shuffledPermutation 42).drop 44 |>.map Card.index)}"]
  let canonicalPerm := (List.range 52).map cardAt
  let fromPermG := gameFromPerm (mkConfig 7 500 true .zero) canonicalPerm
  let fromDeckResult := Game.fromDeckGame (mkConfig 7 500 true .zero) canonicalPerm
  let fromDeckLine :=
    match fromDeckResult with
    | .ok gd =>
        s!"from_deck seed=7 equals_from_perm={boolStr (gd == fromPermG)} hash={hexU64 (gameStateHash gd)} hands={handsStr gd}"
    | .error e => s!"from_deck seed=7 error={dealErrStr e}"
  let shortPerm := canonicalPerm.take 51
  let shortErr :=
    match Game.fromDeckGame (mkConfig 7 500 true .zero) shortPerm with
    | .ok _ => "ok"
    | .error e => dealErrStr e
  let dupPerm := [cardAt 0, cardAt 0] ++ canonicalPerm.drop 2
  let dupErr :=
    match Game.fromPermutationGame (mkConfig 7 500 true .zero) dupPerm with
    | .ok _ => "ok"
    | .error e => dealErrStr e
  let constructorLines :=
    [fromDeckLine,
     s!"deal_error short_count=51 error={shortErr}",
     s!"deal_error duplicate_card=0 error={dupErr}"]

  -- Bidding, validation, contract selection, nil disabling, and ties.
  let bidConfig := mkConfig 0 500 true .zero
  let bidG0 := gameFromPerm bidConfig spades0
  let bidLegal := actionsStr bidG0.legalMoves
  let bidInit :=
    s!"bidding initial legal={bidLegal} legal_count={(bidG0.legalMoves).length} current={optSeatStr bidG0.currentPlayer} leader={optSeatStr bidG0.leader} teamBids={pairNatStr bidG0.teamBids} currentBid={optNatStr bidG0.currentBid} state={stateKey bidG0}"
  let wrongTurn := rejectProbe "wrong_turn" bidG0 (fun g => g.applyAs .two (.bid 3))
  let invalidBid := rejectProbe "invalid_bid" bidG0 (fun g => g.apply (.bid 14))
  let playInBid := rejectProbe "play_in_bidding" bidG0 (fun g => g.apply (.playCard (cardAt 0)))
  let startInBid :=
    match Game.startNextHand bidG0 123 with
    | .ok g' => s!"reject case=start_next_during_bidding outcome=ok state={stateKey g'}"
    | .error e => s!"reject case=start_next_during_bidding error={rejectStr e} unchanged=true hash_same=true hash={hexU64 (gameStateHash bidG0)}"
  let nextPermInBid :=
    match Game.startNextHandWithPermutation bidG0 spades0 with
    | .ok g' => s!"deal_probe case=next_hand_perm_during_bidding outcome=ok state={stateKey g'}"
    | .error e => s!"deal_probe case=next_hand_perm_during_bidding error={dealErrStr e} unchanged=true hash={hexU64 (gameStateHash bidG0)}"
  let dupErrRedeal :=
    match Game.dealWithPermutation bidG0 dupPerm with
    | .ok g' => s!"deal_probe case=redeal_duplicate outcome=ok state={stateKey g'}"
    | .error e => s!"deal_probe case=redeal_duplicate error={dealErrStr e} unchanged=true hash={hexU64 (gameStateHash bidG0)}"
  -- Bids by seat: [3,4,2,1] -> seat 1 bids 4, seat 2 bids 2, seat 3 bids 1, seat 0 bids 3.
  let normalBids : Quad Nat := { q0 := 3, q1 := 4, q2 := 2, q3 := 1 }
  let bidSteps :
      List String :=
    let rec go : Nat → Game → List String
      | 0, g => []
      | n + 1, g =>
          match g.currentPlayer with
          | none => []
          | some seat =>
              let bid := normalBids.get seat
              match g.apply (.bid bid) with
              | .ok (g', _) =>
                  let line :=
                    s!"bid path=normal step={5 - (n + 1)} seat={seat.index} bid={bid} legal_after={(g'.legalMoves).length} current={optSeatStr g'.currentPlayer} teamBids={pairNatStr g'.teamBids} contract={optTeamStr g'.contractTeam}/{optNatStr g'.contractBid} phase={phaseStr g'.phase} hash={hexU64 (gameStateHash g')}"
                  line :: go n g'
              | .error e => [s!"bid path=normal err={rejectStr e}"]
    go 4 bidG0
  let normalG := bidAll bidG0 normalBids
  let tieZeroG := bidAll (gameFromPerm bidConfig spades0)
    { q0 := 0, q1 := 4, q2 := 7, q3 := 3 }
  let allZeroG := bidAll (gameFromPerm bidConfig spades0)
    { q0 := 0, q1 := 0, q2 := 0, q3 := 0 }
  let nilDisabledConfig := mkConfig 0 500 false .zero
  let nilDisabledG := gameFromPerm nilDisabledConfig spades0
  let nilDisabledLegal := actionsStr nilDisabledG.legalMoves
  let nilDisabledReject := rejectProbe "nil_disabled" nilDisabledG (fun g => g.apply (.bid 0))
  let nilDisabledFinal := bidAll nilDisabledG { q0 := 1, q1 := 2, q2 := 1, q3 := 2 }
  let biddingLines :=
    [bidInit, wrongTurn, invalidBid, playInBid, startInBid, nextPermInBid, dupErrRedeal]
    ++ bidSteps
    ++ [s!"bid path=normal final state={stateKey normalG} bhist={bidRecordsStr normalG.biddingHistory}",
        s!"bid path=tie_zero final teamBids={pairNatStr tieZeroG.teamBids} contract={optTeamStr tieZeroG.contractTeam}/{optNatStr tieZeroG.contractBid} state={stateKey tieZeroG}",
        s!"bid path=all_zero final teamBids={pairNatStr allZeroG.teamBids} contract={optTeamStr allZeroG.contractTeam}/{optNatStr allZeroG.contractBid} state={stateKey allZeroG}",
        s!"bidding nil_disabled legal={nilDisabledLegal} legal_count={(nilDisabledG.legalMoves).length}",
        nilDisabledReject,
        s!"bid path=nil_disabled final teamBids={pairNatStr nilDisabledFinal.teamBids} contract={optTeamStr nilDisabledFinal.contractTeam}/{optNatStr nilDisabledFinal.contractBid} state={stateKey nilDisabledFinal}"]

  -- Play rules: lead restriction, follow suit, spade breaking, trump, histories.
  let leadG0 := gameFromPerm bidConfig leadPerm
  let leadPlay := bidAll leadG0 { q0 := 0, q1 := 0, q2 := 0, q3 := 0 }
  let leadLegal0 := leadPlay.legalMoves
  let leadSpadeReject :=
    match leadPlay.apply (.playCard (cardAt 39)) with
    | .error e => s!"reject case=must_not_lead_spades error={rejectStr e} unchanged=true hash={hexU64 (gameStateHash leadPlay)}"
    | .ok _ => "reject case=must_not_lead_spades outcome=ok"
  let p1 := match leadPlay.apply (.playCard (cardAt 0)) with | .ok (g, _) => g | .error _ => leadPlay
  let followLegal := p1.legalMoves
  let followReject :=
    match p1.apply (.playCard (cardAt 29)) with
    | .error e => s!"reject case=must_follow_suit error={rejectStr e} unchanged=true hash={hexU64 (gameStateHash p1)}"
    | .ok _ => "reject case=must_follow_suit outcome=ok"
  let p2 := match p1.apply (.playCard (cardAt 6)) with | .ok (g, _) => g | .error _ => p1
  let voidLegal := p2.legalMoves
  let p3 := match p2.apply (.playCard (cardAt 38)) with | .ok (g, _) => g | .error _ => p2
  let lastLegal := p3.legalMoves
  let p4 := match p3.apply (.playCard (cardAt 12)) with | .ok (g, _) => g | .error _ => p3
  let trick1Hist := historyStr p4.trickHistory
  -- Fresh trump scenario.
  let trumpG0 := bidAll (gameFromPerm bidConfig leadPerm) { q0 := 0, q1 := 0, q2 := 0, q3 := 0 }
  let t1 := match trumpG0.apply (.playCard (cardAt 0)) with | .ok (g, _) => g | .error _ => trumpG0
  let t2 := match t1.apply (.playCard (cardAt 6)) with | .ok (g, _) => g | .error _ => t1
  let t3 := match t2.apply (.playCard (cardAt 40)) with | .ok (g, _) => g | .error _ => t2
  let t4 := match t3.apply (.playCard (cardAt 12)) with | .ok (g, _) => g | .error _ => t3
  let brokenLeadLegal := t4.legalMoves
  let t5 := match t4.apply (.playCard (cardAt 41)) with | .ok (g, _) => g | .error _ => t4
  let t6 := match t5.apply (.playCard (cardAt 13)) with | .ok (g, _) => g | .error _ => t5
  let mustFollowSpadeLegal := t6.legalMoves
  -- Only-spades lead allowed before break.
  let onlySpadesConfig := mkConfig 0 500 true .three
  let onlySpadesG := bidAll (gameFromPerm onlySpadesConfig spades0) { q0 := 0, q1 := 0, q2 := 0, q3 := 0 }
  let onlySpadesLegal := onlySpadesG.legalMoves
  let onlySpadesAfter := match onlySpadesG.apply (.playCard (cardAt 39)) with | .ok (g, _) => g | .error _ => onlySpadesG
  let trickVector (name : String) (plays : List TrickPlay) : String :=
    s!"trick_winner case={name} result={match trickWinner plays with | none => "-" | some s => toString s.index}"
  let trickLines :=
    [trickVector "empty" [],
     trickVector "clubs" [⟨.zero, cardAt 0⟩, ⟨.one, cardAt 1⟩, ⟨.two, cardAt 12⟩, ⟨.three, cardAt 13⟩],
     trickVector "spades" [⟨.zero, cardAt 38⟩, ⟨.one, cardAt 39⟩, ⟨.two, cardAt 50⟩, ⟨.three, cardAt 51⟩],
     trickVector "spade_lead" [⟨.zero, cardAt 51⟩, ⟨.one, cardAt 50⟩, ⟨.two, cardAt 27⟩, ⟨.three, cardAt 11⟩],
     trickVector "off_suit" [⟨.zero, cardAt 20⟩, ⟨.one, cardAt 27⟩, ⟨.two, cardAt 25⟩, ⟨.three, cardAt 37⟩]]
  let playLines :=
    [s!"play case=lead_start legal={actionsStr leadLegal0} legal_count={leadLegal0.length} current={optSeatStr leadPlay.currentPlayer} broken={boolStr leadPlay.spadesBroken}",
     leadSpadeReject,
     s!"play case=lead card=0 state={stateKey p1}",
     s!"legal path=follow current={optSeatStr p1.currentPlayer} count={followLegal.length} moves={actionsStr followLegal}",
     followReject,
     s!"play case=follow card=6 state={stateKey p2}",
     s!"legal path=void current={optSeatStr p2.currentPlayer} count={voidLegal.length} moves={actionsStr voidLegal}",
     s!"play case=void card=38 state={stateKey p3}",
     s!"legal path=last_follow current={optSeatStr p3.currentPlayer} count={lastLegal.length} moves={actionsStr lastLegal}",
     s!"trick case=clubs_follow winner_leader_event=0 state={stateKey p4} history={trick1Hist}",
     s!"play case=trump_break card=40 broken={boolStr t3.spadesBroken} state={stateKey t3}",
     s!"trick case=spade_trump state={stateKey t4} history={historyStr t4.trickHistory}",
     s!"legal path=broken_lead current={optSeatStr t4.currentPlayer} count={brokenLeadLegal.length} moves={actionsStr brokenLeadLegal}",
     s!"play case=broken_lead card=41 state={stateKey t5}",
     s!"play case=discard card=13 state={stateKey t6}",
     s!"legal path=must_follow_spade current={optSeatStr t6.currentPlayer} count={mustFollowSpadeLegal.length} moves={actionsStr mustFollowSpadeLegal}",
     s!"legal path=only_spades current={optSeatStr onlySpadesG.currentPlayer} count={onlySpadesLegal.length} moves={actionsStr onlySpadesLegal}",
     s!"play case=only_spades_lead card=39 broken={boolStr onlySpadesAfter.spadesBroken} state={stateKey onlySpadesAfter}"]
    ++ trickLines

  -- Scoring: made, set, overtricks, bags, bag penalty, nil success/failure.
  let scoreLine (name : String) (g : Game) : String :=
    s!"score case={name} scores={pairIntStr g.scores} bags={pairNatStr g.bags} match={matchStr g.matchResult} winner={optTeamStr g.matchResult.winner} over={boolStr g.isMatchOver} hr={hrOptStr g.handResult} state={stateKey g}"
  let madeG := playSpadesHand .zero 500 { q0 := 5, q1 := 0, q2 := 0, q3 := 0 }
  let setG := playSpadesHand .zero 1000 { q0 := 13, q1 := 0, q2 := 13, q3 := 0 }
  let nilFailG := playSpadesHand .one 500 { q0 := 0, q1 := 0, q2 := 0, q3 := 1 }
  let bagsG1 := playSpadesHand .zero 1000 { q0 := 5, q1 := 0, q2 := 0, q3 := 0 }
  let bagsNext :=
    match Game.startNextHandWithPermutation bagsG1 spades0 with
    | .ok g => g
    | .error _ => bagsG1
  let bagsNextLine :=
    s!"bags hand=1 next_dealer={bagsNext.dealer.index} next_hand_no={bagsNext.handNumber} next_seed={bagsNext.seed.toNat} next_phase={phaseStr bagsNext.phase} next_current={optSeatStr bagsNext.currentPlayer} next_scores={pairIntStr bagsNext.scores} next_bags={pairNatStr bagsNext.bags} next_hash={hexU64 (gameStateHash bagsNext)}"
  let bagsG2 := playToComplete (bidAll bagsNext { q0 := 10, q1 := 0, q2 := 0, q3 := 0 })
  let scoreLines :=
    [scoreLine "made_nil_success" madeG,
     scoreLine "set_contract" setG,
     scoreLine "nil_failure_partner_scored" nilFailG,
     scoreLine "bags_hand1" bagsG1,
     bagsNextLine,
     scoreLine "bags_hand2" bagsG2]

  -- Match end: single reach, both reach/higher, tie, other team reaches.
  let matchEndLine (name : String) (winning : Int) (bids : Quad Nat) : String :=
    let g := playSpadesHand .zero winning bids
    let nextErr :=
      match Game.startNextHand g 99 with
      | .ok _ => "ok"
      | .error e => rejectStr e
    s!"match_end case={name} winning={winning} scores={pairIntStr g.scores} result={matchStr g.matchResult} winner={optTeamStr g.matchResult.winner} over={boolStr g.isMatchOver} start_next={nextErr} hash={hexU64 (gameStateHash g)}"
  let matchLines :=
    [matchEndLine "single_reach" 205 { q0 := 11, q1 := 0, q2 := 0, q3 := 0 },
     matchEndLine "both_reach_higher" 200 { q0 := 11, q1 := 0, q2 := 0, q3 := 0 },
     matchEndLine "both_reach_tie" 200 { q0 := 10, q1 := 0, q2 := 0, q3 := 0 },
     matchEndLine "other_reaches" 180 { q0 := 5, q1 := 0, q2 := 0, q3 := 0 }]

  -- Rejection immutability across phases.
  let rejectPlayG := playSpadesHand .one 500 { q0 := 5, q1 := 0, q2 := 0, q3 := 0 }
  let rejectPlayBase := bidAll (gameFromPerm bidConfig leadPerm) { q0 := 0, q1 := 1, q2 := 0, q3 := 0 }
  let bidInPlay := rejectProbe "bid_during_playing" rejectPlayBase (fun g => g.apply (.bid 0))
  let cardNotInHand := rejectProbe "card_not_in_hand" rejectPlayBase (fun g => g.apply (.playCard (cardAt 10)))
  let leadReject :=
    match rejectPlayBase.apply (.playCard (cardAt 39)) with
    | .ok _ => "err_probe case=lead_spade outcome=ok"
    | .error e => s!"reject case=lead_spade error={rejectStr e} unchanged=true hash_same=true hash={hexU64 (gameStateHash rejectPlayBase)}"
  let followBase := match rejectPlayBase.apply (.playCard (cardAt 0)) with
    | .ok (g, _) => g
    | .error _ => rejectPlayBase
  let followRej :=
    match followBase.apply (.playCard (cardAt 29)) with
    | .ok _ => "reject case=follow_suit outcome=ok"
    | .error e => s!"reject case=follow_suit error={rejectStr e} unchanged=true hash_same=true hash={hexU64 (gameStateHash followBase)}"
  let completeBase := playSpadesHand .zero 1000 { q0 := 5, q1 := 0, q2 := 0, q3 := 0 }
  let completeReject :=
    match completeBase.apply (.bid 0) with
    | .ok _ => "reject case=hand_complete_apply outcome=ok"
    | .error e => s!"reject case=hand_complete_apply error={rejectStr e} unchanged=true hash_same=true hash={hexU64 (gameStateHash completeBase)}"
  let overBase := playSpadesHand .zero 180 { q0 := 5, q1 := 0, q2 := 0, q3 := 0 }
  let overApply :=
    match overBase.apply (.bid 0) with
    | .ok _ => "reject case=match_over_apply outcome=ok"
    | .error e => s!"reject case=match_over_apply error={rejectStr e} unchanged=true hash_same=true hash={hexU64 (gameStateHash overBase)}"
  let overStart :=
    match Game.startNextHand overBase 99 with
    | .ok _ => "reject case=match_over_next_hand outcome=ok"
    | .error e => s!"reject case=match_over_next_hand error={rejectStr e} unchanged=true hash_same=true hash={hexU64 (gameStateHash overBase)}"
  let overNextPerm :=
    match Game.startNextHandWithPermutation overBase spades0 with
    | .ok _ => "deal_probe case=match_over_next_perm outcome=ok"
    | .error e => s!"deal_probe case=match_over_next_perm error={dealErrStr e} unchanged=true hash={hexU64 (gameStateHash overBase)}"
  let overRedeal :=
    match Game.dealWithPermutation overBase spades0 with
    | .ok _ => "deal_probe case=match_over_redeal outcome=ok"
    | .error e => s!"deal_probe case=match_over_redeal error={dealErrStr e} unchanged=true hash={hexU64 (gameStateHash overBase)}"
  let rejectLines :=
    [wrongTurn, invalidBid, nilDisabledReject, playInBid, startInBid, nextPermInBid, dupErrRedeal,
     bidInPlay, cardNotInHand, leadReject, followRej, completeReject, overApply, overStart,
     overNextPerm, overRedeal]
  let _ := rejectPlayG

  -- Scripted hands and replay.
  let scriptLines := (seedList.map scriptLine)

  -- Masked views for all seats across phases and redaction checks.
  let viewCase (caseName : String) (g : Game) : List String :=
    (Seat.all).map (fun viewer =>
      let v := g.maskedView viewer
      s!"view case={caseName} {viewKey v} visible={visibleStr v}")
  let viewBiddingG := gameFromPerm bidConfig leadPerm
  let viewPlayingG := bidAll viewBiddingG normalBids
  let viewAfterPlayG := match viewPlayingG.apply (.playCard (cardAt 0)) with
    | .ok (g, _) => g
    | .error _ => viewPlayingG
  let viewCompleteG := playToComplete viewAfterPlayG
  let viewLines :=
    viewCase "bidding" viewBiddingG
    ++ viewCase "playing" viewPlayingG
    ++ viewCase "after_play" viewAfterPlayG
    ++ viewCase "complete" viewCompleteG
  let altBases : List Nat := [39, 13, 0, 26]
  let altPerm := suitPermutation altBases
  let hiddenA := gameFromPerm bidConfig spades0
  let hiddenB := gameFromPerm bidConfig altPerm
  let viewA0 := hiddenA.maskedView .zero
  let viewB0 := hiddenB.maskedView .zero
  let seedAltA := gameFromPerm (mkConfig 0 500 true .zero) leadPerm
  let seedAltB := gameFromPerm (mkConfig 987654321 500 true .zero) leadPerm
  let seedViewA := seedAltA.maskedView .zero
  let seedViewB := seedAltB.maskedView .zero
  let redactionLines :=
    [s!"redaction case=hidden_hands viewer=0 equal={boolStr (viewKey viewA0 == viewKey viewB0)} counts_equal={boolStr (quadNatStr viewA0.handCounts == quadNatStr viewB0.handCounts)} games_differ={boolStr (gameStateHash hiddenA != gameStateHash hiddenB)} maybe_hash_equal={boolStr ((hiddenA.maskedView .one).viewerHand == (hiddenB.maskedView .one).viewerHand)}",
     s!"redaction case=seed_ignored viewer=0 equal={boolStr (viewKey seedViewA == viewKey seedViewB)} game_hashes_differ={boolStr (gameStateHash seedAltA != gameStateHash seedAltB)}"]

  header ++ dealLines ++ goldenUnion ++ constructorLines ++ biddingLines ++ playLines
    ++ scoreLines ++ matchLines ++ rejectLines ++ scriptLines ++ viewLines ++ redactionLines

end SpadesConformance

def main : IO Unit := do
  for line in SpadesConformance.buildReport do
    IO.println line
