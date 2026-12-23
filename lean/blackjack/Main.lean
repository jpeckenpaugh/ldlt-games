import Std
import LdltBlackjack

/-!
# Rust/Lean conformance oracle for `ldlt-blackjack`

Emits the deterministic report compared byte-for-byte with
`rust_conformance/src/main.rs`.  Covers SplitMix64/shuffle golden vectors,
card and hand values, config validation, golden deals/hashes, scripted
hit/stand/double/next-hand sequences, naturals, busts, S17/H17, cut-card and
mid-hand reshuffles, rejects, masked views, determinism/sensitivity,
multi-deck fixtures, and bounded seeded sweeps.
-/

open LdltBlackjack

namespace BlackjackConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def statusStr : Status → String
  | .playerTurn => "player_turn"
  | .settled => "settled"

def outcomeStr : Outcome → String
  | .playerBlackjack => "player_blackjack"
  | .playerWin => "player_win"
  | .push => "push"
  | .dealerWin => "dealer_win"
  | .dealerBlackjack => "dealer_blackjack"

def outcomeOpt : Option Outcome → String
  | none => "none"
  | some o => outcomeStr o

def dealerRuleStr : DealerRule → String
  | .standsOnSoft17 => "S17"
  | .hitsSoft17 => "H17"

def configErrorStr : ConfigError → String
  | .decksOutOfRange d => s!"decks_out_of_range({d})"
  | .cutCardExceedsShoe c s => s!"cut_card_exceeds_shoe({c},{s})"

def cardsStr (cs : List Card) : String :=
  if cs.isEmpty then "-"
  else String.intercalate "," (cs.map (fun c => toString c.val))

def actionList (actions : List Action) : String :=
  if actions.isEmpty then "-"
  else String.intercalate "," (actions.map Action.toString)

def hvStr (v : HandValue) : String :=
  s!"{v.total}/{if v.soft then "soft" else "hard"}"

def eventStr : Event → String
  | .hit card hv outcome =>
      s!"hit card={card.val} value={hvStr hv} outcome={outcomeOpt outcome}"
  | .stand outcome =>
      s!"stand outcome={outcomeStr outcome}"
  | .double card hv outcome =>
      s!"double card={card.val} value={hvStr hv} outcome={outcomeStr outcome}"
  | .nextHand handNumber reshuffled remaining outcome =>
      s!"next_hand number={handNumber} reshuffled={boolStr reshuffled} remaining={remaining} outcome={outcomeOpt outcome}"

def stateKey (s : State) : String :=
  s!"hn={s.handNumber}|st={statusStr s.status}|oc={outcomeOpt s.outcome}|p={cardsStr s.player.cards}|pd={boolStr s.player.doubled}|d={cardsStr s.dealer.cards}|dd={boolStr s.dealer.doubled}|shoe={s.shoe.length}|rs={s.shoeReshuffles}|legal={actionList s.legalActions}|rng={hex16 s.rng.state.toNat}|hash={hex16 s.stateHash}"

def containsSubstr (s sub : String) : Bool :=
  if sub.isEmpty then true else (s.splitOn sub).length > 1

def cardsDebug (cs : List Card) : String :=
  "[" ++ String.intercalate ", " (cs.map (fun c => s!"Card({c.val})")) ++ "]"

def viewDebugVisible (v : PlayerView) : String :=
  s!"PlayerView status: {statusStr v.status} player_hand: Hand cards: {cardsDebug v.playerHand.cards} doubled: {boolStr v.playerHand.doubled} dealer_upcard: Card({v.dealerUpcard.val}) dealer_card_count: {v.dealerCardCount} shoe_remaining: {v.shoeRemaining} outcome: {outcomeOpt v.outcome} legal_actions: {actionList v.legalActions}"

def viewKey (v : PlayerView) : String :=
  s!"st={statusStr v.status}|p={cardsStr v.playerHand.cards}|pd={boolStr v.playerHand.doubled}|up={v.dealerUpcard.val}|dc={v.dealerCardCount}|hidden={v.dealerCardCount - 1}|shoe={v.shoeRemaining}|oc={outcomeOpt v.outcome}|legal={actionList v.legalActions}"

structure StepResult where
  state : State
  unchanged : Bool
  result : Except Reject Event

def perform (s : State) (a : Action) : StepResult :=
  let r := s.apply a
  { state := r.1, unchanged := decide (r.1 = s), result := r.2 }

def stepInfo (s : State) (a : Action) : State × String :=
  let r := perform s a
  let text :=
    match r.result with
    | .ok ev =>
        s!"action={Action.toString a} result=ok event={eventStr ev} unchanged={boolStr r.unchanged} state={stateKey r.state}"
    | .error rej =>
        s!"action={Action.toString a} result=err reject={Reject.toString rej} unchanged={boolStr r.unchanged} state={stateKey r.state}"
  (r.state, text)

def resultEventEqual (r1 r2 : Except Reject Event) : Bool :=
  match r1, r2 with
  | .ok e1, .ok e2 => decide (e1 = e2)
  | .error x, .error y => decide (x = y)
  | _, _ => false

def fnvLine (h : Nat) (line : String) : Nat :=
  fnvBytes h (stringBytes (line ++ "\n"))

-- ---------------------------------------------------------------------------
-- RNG section
-- ---------------------------------------------------------------------------

def collectU64 (r : SplitMix64) : Nat → List String × SplitMix64
  | 0 => ([], r)
  | n + 1 =>
      let (v, r1) := r.nextU64
      let (vs, r2) := collectU64 r1 n
      (hex16 v.toNat :: vs, r2)

def collectBounded (bound : Nat) (r : SplitMix64) : Nat → List String × SplitMix64
  | 0 => ([], r)
  | n + 1 =>
      let (v, r1) := r.nextBounded bound
      let (vs, r2) := collectBounded bound r1 n
      (toString v :: vs, r2)

def rngLines : List String :=
  let u64Seeds : List UInt64 := [0, 42]
  let u64Lines := u64Seeds.map (fun seed =>
    let (vals, rng) := collectU64 (SplitMix64.new seed) 5
    s!"rng next_u64 seed={seed} values={String.intercalate "," vals} state={hex16 rng.state.toNat}")
  let boundedCases : List (UInt64 × Nat) := [(0, 6), (42, 52), (7, 2)]
  let boundedLines := boundedCases.map (fun p =>
    let seed := p.1
    let bound := p.2
    let (vals, rng) := collectBounded bound (SplitMix64.new seed) 10
    s!"rng next_bounded seed={seed} bound={bound} values={String.intercalate "," vals} state={hex16 rng.state.toNat}")
  let r0 := SplitMix64.new 1
  let (v, r1) := r0.nextBounded 1
  let (u, r2) := r1.nextU64
  let oneLine := s!"rng bound_one seed=1 value={v} next={hex16 u.toNat} state={hex16 r2.state.toNat}"
  ["section rng"] ++ u64Lines ++ boundedLines ++ [oneLine]

-- ---------------------------------------------------------------------------
-- Shoe section
-- ---------------------------------------------------------------------------

def drawFirst (xs : List Card) : Nat → List Card × List Card
  | 0 => ([], xs)
  | n + 1 =>
      match drawTop xs with
      | some (c, rest) =>
          let (ds, remaining) := drawFirst rest n
          (c :: ds, remaining)
      | none => ([], xs)

def countsOk (cs : List Card) (decks : Nat) : Bool :=
  (List.range 52).foldl
    (fun acc i => acc && ((cs.countP (fun c => c.val == i)) == decks)) true

def shoeLines : List String :=
  let decksList := (List.range 8).map (fun i => i + 1)
  let seeds : List UInt64 := [0, 42]
  let lines := decksList.flatMap (fun decks =>
    seeds.map (fun seed =>
      let res := shuffle (freshShoe decks) (SplitMix64.new seed)
      let cards := res.1
      let rng := res.2
      let len := cards.length
      let head := cardsStr (cards.take 8)
      let tail := cardsStr (cards.drop (len - 8))
      let (drawn, remaining) := drawFirst cards 5
      let ok := countsOk cards decks
      s!"shoe decks={decks} seed={seed} len={len} rng={hex16 rng.state.toNat} head={head} tail={tail} drawn={cardsStr drawn} remaining={remaining.length} counts_ok={boolStr ok}"))
  "section shoe" :: lines

-- ---------------------------------------------------------------------------
-- Hands section
-- ---------------------------------------------------------------------------

def handExamples : List (String × List Nat) :=
  [("empty", []),
   ("ten_seven", [8, 5]),
   ("ace_six", [12, 4]),
   ("ace_six_ten", [12, 4, 8]),
   ("ace_king", [12, 11]),
   ("ace_ace", [12, 25]),
   ("ace_ace_nine", [12, 25, 7]),
   ("ace_ace_nine_five", [12, 25, 7, 3]),
   ("ace_ace_ace_eight", [12, 25, 38, 6]),
   ("ace_ace_ace_ace_ten", [12, 25, 38, 51, 8]),
   ("ace_ace_ace_ace_seven", [12, 25, 38, 51, 5]),
   ("ace_ace_ace_ace_eight", [12, 25, 38, 51, 6]),
   ("ten_ten_two", [8, 21, 0]),
   ("three_card_21", [8, 4, 3])]

def handLines : List String :=
  let cardValues := (List.range 52).map (fun i => toString (cardValue (cardOfIndex i)))
  let cardLine := s!"card_values values={String.intercalate "," cardValues}"
  let exampleLines := handExamples.map (fun entry =>
    let name := entry.1
    let idxs := entry.2
    let cs := idxs.map cardOfIndex
    let hand := (Hand.fromCards cs).getD Hand.empty
    let v := hand.value
    let direct := handValue cs
    s!"hand name={name} cards={cardsStr cs} total={v.total} soft={boolStr v.soft} direct_total={direct.total} direct_soft={boolStr direct.soft} is21={boolStr v.is21} bust={boolStr hand.isBust} blackjack={boolStr hand.isBlackjack}")
  "section hands" :: cardLine :: exampleLines

-- ---------------------------------------------------------------------------
-- Config section
-- ---------------------------------------------------------------------------

def configCases : List (String × Nat × Nat) :=
  [("decks0", 0, 26),
   ("decks1", 1, 26),
   ("decks2", 2, 26),
   ("decks8", 8, 416),
   ("decks9", 9, 26),
   ("cut_1_53", 1, 53),
   ("cut_8_417", 8, 417),
   ("cut_8_416", 8, 416)]

def configLines : List String :=
  let caseLines := configCases.flatMap (fun c =>
    let name := c.1
    let decks := c.2.1
    let cut := c.2.2
    let cfg := ((Config.new 0).withDecks decks).withCutCard cut
    let valRes :=
      match cfg.validate with
      | .ok () => "ok"
      | .error e => "err:" ++ configErrorStr e
    let newRes :=
      match State.new cfg with
      | .ok s => s!"ok hash={hex16 s.stateHash}"
      | .error e => "err:" ++ configErrorStr e
    [s!"config validate name={name} decks={decks} cut={cut} result={valRes}",
     s!"config new name={name} decks={decks} cut={cut} result={newRes}"])
  let defCfg := Config.new 0
  let h17Cfg := (Config.new 0).withDealerRule .hitsSoft17
  let metaLine := s!"config meta default_rule={dealerRuleStr defCfg.dealerRule} h17_rule={dealerRuleStr h17Cfg.dealerRule} default_double={boolStr defCfg.allowDoubleDown} default_cut={defCfg.cutCard}"
  "section config" :: caseLines ++ [metaLine]

-- ---------------------------------------------------------------------------
-- Goldens section
-- ---------------------------------------------------------------------------

def goldenLines : List String :=
  let g0 := State.newState (Config.new 0)
  let (g1, info) := stepInfo g0 .hit
  let g42 := State.newState (((Config.new 42).withDecks 2).withCutCard 26)
  let multi := (List.range 8).map (fun i =>
    let decks := i + 1
    let g := State.newState (((Config.new 42).withDecks decks).withCutCard 26)
    s!"game label=multi_decks_{decks} decks={decks} seed=42 cut=26 {stateKey g}")
  ["section goldens",
   s!"game label=seed0_default {stateKey g0}",
   s!"step label=seed0_hit {info}",
   s!"game label=seed0_after_hit {stateKey g1}",
   s!"game label=seed42_decks2_cut26 {stateKey g42}"] ++ multi

-- ---------------------------------------------------------------------------
-- Fixtures section
-- ---------------------------------------------------------------------------

partial def hitBustGo (g : State) (step : Nat) (acc : List String) :
    List String × State × Nat :=
  if g.status = .playerTurn then
    let (ng, info) := stepInfo g .hit
    let acc1 := s!"fixture name=hit_bust seed=2 step={step} {info}" :: acc
    if step + 1 > 16 then (acc1, ng, step + 1)
    else hitBustGo ng (step + 1) acc1
  else (acc, g, step)

def fixtureLines : List String :=
  let g20 := State.newState (Config.new 20)
  let g30 := State.newState (Config.new 30)
  let g235 := State.newState (Config.new 235)
  let stands := [("stand_win", 1), ("stand_loss", 0), ("stand_push", 25)].flatMap (fun p =>
    let name := p.1
    let seed := p.2
    let g := State.newState (Config.new (UInt64.ofNat seed))
    let (_ng, info) := stepInfo g .stand
    [s!"fixture name={name} seed={seed} {info}"])
  let g9 := State.newState (Config.new 9)
  let softLine := s!"fixture name=player_soft seed=9 value={hvStr g9.player.value} {stateKey g9}"
  let gd := State.newState (Config.new 0)
  let (_gda, doubleWinInfo) := stepInfo gd .doubleDown
  let doubleWin := s!"fixture name=double_win seed=0 {doubleWinInfo}"
  let gb := State.newState (Config.new 3)
  let (_gba, doubleBustInfo) := stepInfo gb .doubleDown
  let doubleBust := s!"fixture name=double_bust seed=3 {doubleBustInfo}"
  let hitBustLines :=
    let (rev, finalState, steps) := hitBustGo (State.newState (Config.new 2)) 0 []
    rev.reverse ++
      [s!"fixture name=hit_bust_final seed=2 steps={steps} dealer_len={finalState.dealer.cards.length} {stateKey finalState}"]
  let s17Lines := [("s17_soft17", DealerRule.standsOnSoft17), ("h17_soft17", DealerRule.hitsSoft17)].map (fun p =>
    let name := p.1
    let rule := p.2
    let g := State.newState ((Config.new 239).withDealerRule rule)
    let (ng, info) := stepInfo g .stand
    s!"fixture name={name} seed=239 rule={dealerRuleStr rule} {info} dealer_len={ng.dealer.cards.length} dealer_value={hvStr ng.dealer.value} final={stateKey ng}")
  let g13 := State.newState ((Config.new 13).withDealerRule .hitsSoft17)
  let (ng13, _info13) := stepInfo g13 .stand
  let h17Hard := s!"fixture name=h17_hard17 seed=13 rule=H17 dealer_len={ng13.dealer.cards.length} dealer_value={hvStr ng13.dealer.value} final={stateKey ng13}"
  ["section fixtures",
   s!"fixture name=player_natural seed=20 {stateKey g20}",
   s!"fixture name=dealer_natural seed=30 {stateKey g30}",
   s!"fixture name=both_natural_push seed=235 {stateKey g235}"] ++
    stands ++ [softLine, doubleWin, doubleBust] ++ hitBustLines ++ s17Lines ++ [h17Hard]

-- ---------------------------------------------------------------------------
-- Rejections section
-- ---------------------------------------------------------------------------

def rejectResultStr (r : Except Reject Event) : String :=
  match r with
  | .ok ev => s!"ok event={eventStr ev}"
  | .error rej => s!"err reject={Reject.toString rej}"

def rejectionLines : List String :=
  let g0 := State.newState (Config.new 0)
  let earlyApply := perform g0 .nextHand
  let earlyStart :=
    let r := g0.startNextHand
    { state := r.1, unchanged := decide (r.1 = g0), result := r.2 : StepResult }
  let earlyNew :=
    let r := g0.newHand
    { state := r.1, unchanged := decide (r.1 = g0), result := r.2 : StepResult }
  let earlyLines :=
    [s!"reject name=next_hand_early result={rejectResultStr earlyApply.result} unchanged={boolStr earlyApply.unchanged} {stateKey earlyApply.state}",
     s!"reject name=start_next_hand_early result={rejectResultStr earlyStart.result} unchanged={boolStr earlyStart.unchanged} {stateKey earlyStart.state}",
     s!"reject name=new_hand_early result={rejectResultStr earlyNew.result} unchanged={boolStr earlyNew.unchanged} {stateKey earlyNew.state}"]
  let seqLines :=
    let rec go (g : State) (actions : List Action) (acc : List String) : List String :=
      match actions with
      | [] => acc.reverse
      | a :: rest =>
          let (ng, info) := stepInfo g a
          go ng rest (s!"step label=seed0_settle {info}" :: acc)
    go g0 [.hit, .hit, .stand, .doubleDown, .nextHand] []
  let gdis := State.newState ((Config.new 0).withDoubleDown false)
  let disLegal := s!"reject name=double_disabled_legal seed=0 legal={actionList gdis.legalActions} {stateKey gdis}"
  let (gdis1, disInfo) := stepInfo gdis .doubleDown
  let disStep := s!"reject name=double_disabled {disInfo}"
  let (gdis2, disHitInfo) := stepInfo gdis1 .hit
  let disHit := s!"reject name=double_disabled_hit {disHitInfo}"
  let (_gdis3, disAfterInfo) := stepInfo gdis2 .doubleDown
  let disAfter := s!"reject name=double_disabled_after_settled {disAfterInfo}"
  let g2 := State.newState (Config.new 2)
  let (g2a, afterInfo) := stepInfo g2 .hit
  let afterSetup := s!"reject name=after_hit_setup {afterInfo}"
  let (_g2b, doubleAfterInfo) := stepInfo g2a .doubleDown
  let doubleAfter := s!"reject name=double_after_hit {doubleAfterInfo}"
  "section rejections" :: earlyLines ++ seqLines ++
    [disLegal, disStep, disHit, disAfter, afterSetup, doubleAfter]

-- ---------------------------------------------------------------------------
-- Cut-card traces
-- ---------------------------------------------------------------------------

partial def traceLoop (name : String) (emitFull : Bool) (maxHands : Nat)
    (g : State) (digest : Nat) (actions : Nat) (saw : Bool)
    (first : Option (Nat × Nat)) (acc : List String) :
    List String × Nat × Nat × Bool × Option (Nat × Nat) × State :=
  if g.handNumber > maxHands then
    (acc.reverse, digest, actions, saw, first, g)
  else if g.status == .playerTurn then
    let total := g.player.value.total
    let a := if total < 17 then Action.hit else Action.stand
    let (ng, info) := stepInfo g a
    let line := s!"trace {name} hand={g.handNumber} {info}"
    let acc1 := if emitFull then line :: acc else acc
    let digest1 := fnvLine digest line
    traceLoop name emitFull maxHands ng digest1 (actions + 1) saw first acc1
  else if g.handNumber >= maxHands then
    (acc.reverse, digest, actions, saw, first, g)
  else
    let handBefore := g.handNumber
    let r := perform g .nextHand
    let info :=
      match r.result with
      | .ok ev =>
          s!"action=next_hand result=ok event={eventStr ev} unchanged={boolStr r.unchanged} state={stateKey r.state}"
      | .error rej =>
          s!"action=next_hand result=err reject={Reject.toString rej} unchanged={boolStr r.unchanged} state={stateKey r.state}"
    let line := s!"trace {name} hand={handBefore} {info}"
    let acc1 := if emitFull then line :: acc else acc
    let digest1 := fnvLine digest line
    let saw1 :=
      saw ||
        match r.result with
        | .ok (.nextHand _ true _ _) => true
        | _ => false
    let first1 :=
      match first, r.result with
      | none, .ok (.nextHand hn true rem _) => some (hn, rem)
      | _, _ => first
    traceLoop name emitFull maxHands r.state digest1 (actions + 1) saw1 first1 acc1

def cutTrace (name : String) (seed : UInt64) (decks : Nat) (cut : Nat)
    (maxHands : Nat) (emitFull : Bool) : List String :=
  let cfg := ((Config.new seed).withDecks decks).withCutCard cut
  let g0 := State.newState cfg
  let (traceLines, digest, actions, saw, first, finalState) :=
    traceLoop name emitFull maxHands g0 fnvOffsetBasis 0 false none []
  let summary := s!"trace_summary name={name} seed={seed} decks={decks} cut={cut} max_hands={maxHands} actions={actions} reshuffles={finalState.shoeReshuffles} saw_reshuffle={boolStr saw} digest={hex16 digest} final={stateKey finalState}"
  let reshuffleLine :=
    match first with
    | some p => [s!"trace_reshuffle name={name} hand={p.1} remaining={p.2}"]
    | none => []
  traceLines ++ [summary] ++ reshuffleLine

def cutCardLines : List String :=
  ["section cut_card"] ++
    cutTrace "cut_full" 0 1 52 3 true ++
    cutTrace "cut_multi" 7 2 12 40 false ++
    cutTrace "cut_high" 7 2 40 40 false ++
    cutTrace "mid_hand" 3 1 0 60 false ++
    cutTrace "multi_deck_8" 11 8 26 20 false

-- ---------------------------------------------------------------------------
-- Masked views section
-- ---------------------------------------------------------------------------

def viewFieldsOk (g : State) (v : PlayerView) : Bool :=
  decide
    (v.status = g.status ∧
      v.playerHand = g.player ∧
      v.playerHand.value = g.player.value ∧
      v.dealerUpcard = g.dealerUpcard ∧
      handValue [v.dealerUpcard] = handValue [g.dealerUpcard] ∧
      v.dealerCardCount = g.dealer.cards.length ∧
      v.dealerCardCount - 1 = g.dealer.cards.length - 1 ∧
      v.shoeRemaining = g.shoe.length ∧
      v.outcome = g.outcome ∧
      v.legalActions = g.legalActions)

partial def viewLoop (seed : UInt64) (g : State) (step : Nat) (acc : List String) :
    List String :=
  let hole := g.dealer.cards.getD 1 (0 : Card)
  let view := g.maskedView
  let aliasView := g.maskedView
  let holeTok := s!"Card({hole.val})"
  let debugStr := viewDebugVisible view
  let leakFree :=
    !containsSubstr debugStr holeTok &&
      !containsSubstr debugStr "seed" &&
      !containsSubstr debugStr "rng" &&
      !containsSubstr debugStr "hole"
  let fieldsOk := viewFieldsOk g view
  let ok := decide (view = aliasView) && leakFree && fieldsOk
  let line := s!"view seed={seed} step={step} ok={boolStr ok} hidden={boolStr leakFree} hole_card={hole.val} {viewKey view} hash={hex16 g.stateHash}"
  let acc1 := line :: acc
  if g.status == .settled || step > 64 then acc1
  else
    let total := g.player.value.total
    let a := if total < 17 then Action.hit else Action.stand
    let (ng, _info) := stepInfo g a
    viewLoop seed ng (step + 1) acc1

def viewsLines : List String :=
  let seedLines := (List.range 128).flatMap (fun i =>
    let seed := UInt64.ofNat i
    let g := State.newState (Config.new seed)
    (viewLoop seed g 0 []).reverse)
  "section views" :: seedLines

-- ---------------------------------------------------------------------------
-- Determinism and sensitivity section
-- ---------------------------------------------------------------------------

def determinismLines : List String :=
  let s0 := State.newState (Config.new 1234)
  let b := s0
  let initialHash := s0.stateHash
  let cloneEqual := decide (s0 = b) && decide (s0.stateHash = b.stateHash)
  let ra := perform s0 .hit
  let rb := perform b .hit
  let replayEqual :=
    resultEventEqual ra.result rb.result &&
      decide (ra.state = rb.state) &&
      decide (ra.state.stateHash = rb.state.stateHash)
  let line1 := s!"determinism seed=1234 clone_equal={boolStr cloneEqual} replay_equal={boolStr replayEqual} hash_before={hex16 initialHash} hash_after={hex16 ra.state.stateHash} replay_hash={hex16 rb.state.stateHash}"
  let line2 := s!"determinism replay_view_equal={boolStr (decide (ra.state.maskedView = rb.state.maskedView))}"
  let base := (State.newState (Config.new 1234)).stateHash
  let cases : List (String × State) :=
    [("seed1235", State.newState (Config.new 1235)),
     ("rule_h17", State.newState ((Config.new 1234).withDealerRule .hitsSoft17)),
     ("double_off", State.newState ((Config.new 1234).withDoubleDown false)),
     ("cut20", State.newState ((Config.new 1234).withCutCard 20)),
     ("decks2", State.newState (((Config.new 1234).withDecks 2).withCutCard 26))]
  let sensLines := cases.map (fun p =>
    let name := p.1
    let st := p.2
    let h := st.stateHash
    s!"sensitivity field={name} different={boolStr (decide (h ≠ base))} hash={hex16 h} base={hex16 base}")
  ["section determinism", line1, line2] ++ sensLines

-- ---------------------------------------------------------------------------
-- Bounded sweeps section
-- ---------------------------------------------------------------------------

partial def sweepHands (policy : String) (seed step : Nat) (g : State)
    (digest busts : Nat) : State × Nat × Nat :=
  if g.status = .playerTurn && step ≤ 64 then
    let total := g.player.value.total
    let a := if policy == "always_hit" || total < 17 then Action.hit else Action.stand
    let (ng, info) := stepInfo g a
    let line := s!"sweep {policy} seed={seed} step={step} {info}"
    let digest1 := fnvLine digest line
    let busts1 := if ng.player.isBust then busts + 1 else busts
    sweepHands policy seed (step + 1) ng digest1 busts1
  else
    (g, digest, busts)

partial def sweepSeeds (policy : String) (seed to : Nat) (digest wins losses pushes
    playerBj dealerBj busts reshuffles games : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  if seed >= to then
    (digest, wins, losses, pushes, playerBj, dealerBj, busts, reshuffles, games)
  else
    let g0 := State.newState (Config.new (UInt64.ofNat seed))
    let (g1, digest1, busts1) := sweepHands policy seed 0 g0 digest busts
    let finalLine := s!"sweep_final {policy} seed={seed} {stateKey g1}"
    let digest2 := fnvLine digest1 finalLine
    let wins1 :=
      match g1.outcome with
      | some .playerWin => wins + 1
      | some .playerBlackjack => wins + 1
      | _ => wins
    let losses1 :=
      match g1.outcome with
      | some .dealerWin => losses + 1
      | some .dealerBlackjack => losses + 1
      | _ => losses
    let pushes1 :=
      match g1.outcome with
      | some .push => pushes + 1
      | _ => pushes
    let playerBj1 :=
      match g1.outcome with
      | some .playerBlackjack => playerBj + 1
      | _ => playerBj
    let dealerBj1 :=
      match g1.outcome with
      | some .dealerBlackjack => dealerBj + 1
      | _ => dealerBj
    sweepSeeds policy (seed + 1) to digest2 wins1 losses1 pushes1 playerBj1 dealerBj1
      busts1 (reshuffles + g1.shoeReshuffles) (games + 1)

def sweepLine (policy : String) (lo hi : Nat) : String :=
  let (digest, wins, losses, pushes, playerBj, dealerBj, busts, reshuffles, games) :=
    sweepSeeds policy lo hi fnvOffsetBasis 0 0 0 0 0 0 0 0
  s!"sweep policy={policy} from={lo} to={hi} games={games} wins={wins} losses={losses} pushes={pushes} player_bj={playerBj} dealer_bj={dealerBj} busts={busts} reshuffles={reshuffles} digest={hex16 digest}"

def sweepLines : List String :=
  ["section sweeps",
   sweepLine "stand_hit17" 0 1000,
   sweepLine "always_hit" 0 256]

def reportLines : List String :=
  ["ldlt-blackjack conformance report v1"] ++
    rngLines ++ shoeLines ++ handLines ++ configLines ++ goldenLines ++
    fixtureLines ++ rejectionLines ++ cutCardLines ++ viewsLines ++
    determinismLines ++ sweepLines

end BlackjackConformance

def main : IO Unit :=
  IO.print (String.intercalate "\n" BlackjackConformance.reportLines ++ "\n")
