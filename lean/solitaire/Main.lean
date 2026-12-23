import Std
import LdltSolitaire

/-!
# Rust/Lean conformance oracle for `ldlt-solitaire`

Emits a deterministic report covering seeded deals and hashes, legal action
lists, scripted action transcripts with structured rejects and no-mutation
checks, draw/recycle passes, a complete scripted win, explicit deck
validation, and replay determinism. `rust_conformance/src/main.rs` produces the
exact same report directly from the Rust crate; `check_conformance.sh` diffs
the two byte-for-byte.
-/

open LdltSolitaire

namespace SolitaireConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def pileStr : PileRef → String
  | .stock => "stock"
  | .waste => "waste"
  | .foundation suit => "foundation:" ++ suit.name
  | .tableau column => "tableau:" ++ toString column

def actionStr : Action → String
  | .draw => "draw"
  | .recycle => "recycle"
  | .move src dst count =>
      "move:" ++ pileStr src ++ ":" ++ pileStr dst ++ ":" ++ toString count

def cardStr (card : Card) : String := toString card.val

def rejectStr : Reject → String
  | .gameOver => "game_over"
  | .stockEmpty => "stock_empty"
  | .stockNotEmpty => "stock_not_empty"
  | .wasteEmpty => "waste_empty"
  | .invalidTableauColumn column => "invalid_tableau_column:" ++ toString column
  | .invalidSource src => "invalid_source:" ++ pileStr src
  | .invalidDestination dst => "invalid_destination:" ++ pileStr dst
  | .invalidCount count => "invalid_count:" ++ toString count
  | .sourceEmpty src => "source_empty:" ++ pileStr src
  | .notEnoughCards src count available =>
      "not_enough_cards:" ++ pileStr src ++ ":" ++ toString count ++ ":" ++ toString available
  | .faceDownCard column index =>
      "face_down_card:" ++ toString column ++ ":" ++ toString index
  | .runNotDescendingAlternating column =>
      "run_not_descending_alternating:" ++ toString column
  | .emptyTableauNeedsKing card => "empty_tableau_needs_king:" ++ cardStr card
  | .tableauBuildMismatch card onto =>
      "tableau_build_mismatch:" ++ cardStr card ++ ":" ++ cardStr onto
  | .foundationSuitMismatch card suit =>
      "foundation_suit_mismatch:" ++ cardStr card ++ ":" ++ suit.name
  | .foundationNotNext card top =>
      "foundation_not_next:" ++ cardStr card ++ ":" ++
        match top with
        | none => "none"
        | some c => "some:" ++ cardStr c

def eventStr : Event → String
  | .drew count => "drew:" ++ toString count
  | .recycled count => "recycled:" ++ toString count
  | .moved src dst count exposed =>
      "moved:" ++ pileStr src ++ ":" ++ pileStr dst ++ ":" ++ toString count ++ ":" ++
        match exposed with
        | none => "none"
        | some card => "some:" ++ cardStr card

def joinComma (items : List String) : String :=
  String.intercalate "," items

def cardListStr (cards : List Card) : String :=
  toString cards.length ++ ":" ++ joinComma (cards.map cardStr)

def columnStr (column : List TableauCard) : String :=
  toString column.length ++ ":" ++
    joinComma (column.map (fun slot =>
      cardStr slot.card ++ (if slot.faceUp then "u" else "d")))

def gameKey (g : Game) : String :=
  "seed=" ++ toString g.config.seed ++
  "|draw=" ++ toString g.config.drawMode.count ++
  "|status=" ++ g.statusString ++
  "|won=" ++ boolStr g.isWon ++
  "|remaining=" ++ toString g.remaining ++
  "|hash=" ++ hex16 (stateHash g) ++
  "|stock=" ++ cardListStr g.stock ++
  "|waste=" ++ cardListStr g.waste ++
  "|fC=" ++ cardListStr (g.foundationAt .clubs) ++
  "|fD=" ++ cardListStr (g.foundationAt .diamonds) ++
  "|fH=" ++ cardListStr (g.foundationAt .hearts) ++
  "|fS=" ++ cardListStr (g.foundationAt .spades) ++
  "|t0=" ++ columnStr (g.tableauAt 0) ++
  "|t1=" ++ columnStr (g.tableauAt 1) ++
  "|t2=" ++ columnStr (g.tableauAt 2) ++
  "|t3=" ++ columnStr (g.tableauAt 3) ++
  "|t4=" ++ columnStr (g.tableauAt 4) ++
  "|t5=" ++ columnStr (g.tableauAt 5) ++
  "|t6=" ++ columnStr (g.tableauAt 6)

def legalLine (label : String) (g : Game) : String :=
  let actions := legalActions g
  "legal " ++ label ++ " count=" ++ toString actions.length ++
    " actions=[" ++ joinComma (actions.map actionStr) ++ "]"

def stepLine (g : Game) (action : Action) : String × Game :=
  let result := applyWithState g action
  let beforeHash := hex16 (stateHash g)
  let next := result.1
  match result.2 with
  | .ok event =>
      ("step " ++ actionStr action ++ " -> ok " ++ eventStr event ++
        " hash=" ++ hex16 (stateHash next), next)
  | .error reject =>
      let unchanged := decide (next = g)
      ("step " ++ actionStr action ++ " -> err " ++ rejectStr reject ++
        " unchanged=" ++ boolStr unchanged ++ " hash=" ++ beforeHash, next)

def traceAux (g : Game) : List Action → List String → List String
  | [], acc => acc.reverse
  | action :: rest, acc =>
      let stepped := stepLine g action
      traceAux stepped.2 rest (stepped.1 :: acc)

def trace (name : String) (g : Game) (actions : List Action) : List String :=
  ("trace " ++ name ++ " start " ++ gameKey g) ::
    traceAux g actions []

def runPureAux : Game → List Action → Option Game
  | g, [] => some g
  | g, action :: rest =>
      match apply g action with
      | .ok (_, g') => runPureAux g' rest
      | .error _ => none

def runPure (g : Game) (actions : List Action) : Option Game :=
  runPureAux g actions

def foundationMoves (src : PileRef) (suit : Suit) (count : Nat) : List Action :=
  (List.range count).map (fun _ => Action.move src (.foundation suit) 1)

def stockFoundationRound (suit : Suit) (rounds : Nat) : List Action :=
  (List.range rounds).flatMap (fun _ =>
    [Action.draw, Action.move .waste (.foundation suit) 1])

/-- Bottom-to-top scripted winning deck from the Rust rule tests. -/
def scriptedWinDeck : List Card :=
  [50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 51, 37, 36, 35, 34,
   33, 32, 24, 23, 11, 10, 9, 38, 26, 27, 28, 29, 30, 31, 17, 18, 19, 20,
   21, 22, 25, 13, 14, 15, 16, 5, 6, 7, 8, 2, 3, 4, 0, 1, 12].map
    (fun index => (⟨index % 52, Nat.mod_lt index (by decide)⟩ : Card))

def scriptedWinActions : List Action :=
  (List.range 4).flatMap (fun k =>
    foundationMoves (.tableau k) .clubs (k + 1)) ++
  stockFoundationRound .clubs 3 ++
  foundationMoves (.tableau 4) .diamonds 5 ++
  foundationMoves (.tableau 5) .diamonds 6 ++
  stockFoundationRound .diamonds 2 ++
  foundationMoves (.tableau 6) .hearts 7 ++
  stockFoundationRound .hearts 6 ++
  stockFoundationRound .spades 13

/-- Bottom-to-top deck whose stock drains into clubs and spades foundations. -/
def drainDeck : List Card :=
  ([48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 51, 11, 10, 9, 8, 7, 6, 5,
    4, 3, 2, 1, 0, 12] ++
   (List.range 26).map (fun i => i + 13) ++ [49, 50]).map
    (fun index => (⟨index % 52, Nat.mod_lt index (by decide)⟩ : Card))

def drainActions : List Action :=
  let clubs := (List.range 13).map (fun _ => Suit.clubs)
  let spades := (List.range 11).map (fun _ => Suit.spades)
  (clubs ++ spades).flatMap (fun suit =>
    [Action.draw, Action.move .waste (.foundation suit) 1])

def deckFromPermutation? (config : Config) (cards : List Card) : Option Game :=
  match fromPermutation config cards with
  | .ok g => some g
  | .error _ => none

def deckFromList? (config : Config) (cards : List Card) : Option Game :=
  match fromDeck? config cards with
  | .ok g => some g
  | .error _ => none

def sealedConfig : Config := { seed := 0xDEADBEEF, drawMode := .three }

def specialConfigs : List Config :=
  [ { seed := 0, drawMode := .one },
    { seed := 0, drawMode := .three },
    { seed := 1, drawMode := .one },
    { seed := 42, drawMode := .three },
    { seed := 42, drawMode := .one },
    { seed := 123, drawMode := .one },
    { seed := 4294967295, drawMode := .three },
    sealedConfig,
    { seed := 18446744073709551615, drawMode := .one } ]

def configsCorpus : List Config :=
  (List.range 16).flatMap (fun seed =>
    [ { seed := seed, drawMode := .one },
      { seed := seed, drawMode := .three } ])

def dealLines : List String :=
  specialConfigs.map (fun config =>
    "deal seed=" ++ toString config.seed ++ " draw=" ++
      toString config.drawMode.count ++ " " ++ gameKey (newGame config))

def corpusLines : List String :=
  configsCorpus.map (fun config =>
    let g := newGame config
    "corpus seed=" ++ toString config.seed ++ " draw=" ++
      toString config.drawMode.count ++ " hash=" ++ hex16 (stateHash g) ++
      " stock_top=" ++
      (match g.stock.getLast? with
       | none => "none"
       | some card => cardStr card))

def shuffleLines : List String :=
  specialConfigs.map (fun config =>
    let manual := seededDeck config.seed
    let manualGame := deckFromList? config manual
    let okFlag := match manualGame with
      | some g => decide (g = newGame config)
      | none => false
    "shuffle seed=" ++ toString config.seed ++ " draw=" ++
      toString config.drawMode.count ++ " manual_matches_new=" ++ boolStr okFlag ++
      " hash=" ++ hex16 (stateHash (newGame config)))

def initialLegalLines : List String :=
  [ (0, DrawMode.one), (1, DrawMode.three), (42, DrawMode.three), (123, DrawMode.one) ].map
    (fun entry =>
      let config := { seed := entry.1, drawMode := entry.2 }
      legalLine ("initial seed=" ++ toString config.seed ++ " draw=" ++
        toString config.drawMode.count) (newGame config))

def seed0Sequence : List String :=
  let g := newGame { seed := 0, drawMode := .one }
  trace "seed0_draw_and_moves" g
    [ .draw,
      .recycle,
      .move (.tableau 0) (.tableau 3) 1,
      .move (.tableau 4) (.foundation .diamonds) 1,
      .move (.tableau 4) (.foundation .diamonds) 1,
      .move .waste (.foundation .hearts) 1,
      .move (.tableau 3) (.foundation .clubs) 1,
      .draw ]

def seed42Sequence : List String :=
  let g := newGame { seed := 42, drawMode := .three }
  trace "seed42_three_draw" g
    [ .draw,
      .move .waste (.foundation .clubs) 1,
      .move .waste (.foundation .diamonds) 1,
      .draw,
      .move .waste (.tableau 0) 1,
      .recycle ]

def fullPass42 : List String :=
  let g := newGame { seed := 42, drawMode := .three }
  let actions := (List.range 8).map (fun _ => Action.draw) ++
    [Action.recycle] ++
    (List.range 8).map (fun _ => Action.draw) ++
    [Action.recycle, Action.draw]
  trace "seed42_full_pass_recycle" g actions

def scriptedDeck :=
  match fromPermutation { seed := 77, drawMode := .one } scriptedWinDeck with
  | .ok g => g
  | .error _ => newGame { seed := 77, drawMode := .one }

def validationTrace : List String :=
  trace "scripted_validation" scriptedDeck
    [ .move (.tableau 1) (.foundation .hearts) 1,
      .move (.tableau 1) (.tableau 0) 1,
      .move (.tableau 0) (.foundation .clubs) 1,
      .move (.tableau 0) (.tableau 1) 1,
      .move (.foundation .diamonds) (.tableau 1) 1,
      .move (.tableau 1) (.tableau 0) 1,
      .move (.tableau 1) (.foundation .clubs) 1,
      .move (.tableau 6) (.foundation .clubs) 1,
      .move (.tableau 2) (.tableau 0) 2,
      .move (.tableau 2) (.foundation .clubs) 1,
      .move (.tableau 4) (.tableau 0) 6,
      .move (.tableau 4) (.foundation .diamonds) 2,
      .move (.tableau 4) (.tableau 0) 0,
      .move (.tableau 4) (.tableau 4) 1,
      .move (.tableau 4) (.tableau 7) 1,
      .move .stock .waste 1,
      .move (.tableau 6) (.tableau 0) 1 ]

def winGame : Game :=
  let initial :=
    match fromPermutation { seed := 123, drawMode := .one } scriptedWinDeck with
    | .ok g => g
    | .error _ => newGame { seed := 123, drawMode := .one }
  match runPure initial scriptedWinActions with
  | some g => g
  | none => initial

def winLines : List String :=
  let initial :=
    match fromPermutation { seed := 123, drawMode := .one } scriptedWinDeck with
    | .ok g => g
    | .error _ => newGame { seed := 123, drawMode := .one }
  trace "scripted_full_win" initial scriptedWinActions ++
    [ "win_final " ++ gameKey winGame,
      "win_legal_count=" ++ toString (legalActions winGame).length,
      "win_replay " ++
        (let replay :=
          match fromPermutation { seed := 123, drawMode := .one } scriptedWinDeck with
          | .ok g => g
          | .error _ => initial
         match runPure replay scriptedWinActions with
         | some g => "hash=" ++ hex16 (stateHash g) ++ " matches=" ++
             boolStr (decide (g = winGame) && decide (stateHash g = stateHash winGame))
         | none => "failed") ] ++
    trace "won_game_rejects" winGame
      [ .draw,
        .recycle,
        .move (.foundation .spades) (.tableau 0) 1 ]

def drainLines : List String :=
  let initial :=
    match fromPermutation { seed := 9, drawMode := .one } drainDeck with
    | .ok g => g
    | .error _ => newGame { seed := 9, drawMode := .one }
  match runPure initial drainActions with
  | none => [ "drain_failed" ]
  | some g =>
      [ "drain_ok=true",
        "drain_final " ++ gameKey g ] ++
        trace "drained_empty_stock_waste" g
          [ .draw,
            .recycle,
            .move .waste (.foundation .clubs) 1,
            .move (.tableau 0) (.tableau 1) 1 ]

def replayLines : List String :=
  let a := newGame { seed := 0, drawMode := .one }
  let b := newGame { seed := 0, drawMode := .one }
  let c := newGame { seed := 1, drawMode := .one }
  let d := newGame { seed := 0, drawMode := .three }
  let drawA := applyWithState a .draw
  let drawB := applyWithState b .draw
  let drawThree := applyWithState (newGame { seed := 42, drawMode := .three }) .draw
  let identity := (List.finRange 52)
  let swapped := identity.set 50 identity[48]! |>.set 48 identity[50]!
  let hiddenA := deckFromPermutation? { seed := 5, drawMode := .one } identity
  let hiddenB := deckFromPermutation? { seed := 5, drawMode := .one } swapped
  let hiddenDiff := match hiddenA, hiddenB with
    | some ga, some gb => decide (stateHash ga ≠ stateHash gb)
    | _, _ => false
  let fromDeckEq := match deckFromList? { seed := 5, drawMode := .one } identity with
    | some g =>
        match hiddenA with
        | some h => decide (g = h)
        | none => false
    | none => false
  let withDup := identity.set 51 identity[0]!
  let duplicateResult := match fromPermutation { seed := 5, drawMode := .one } withDup with
    | .ok _ => "ok"
    | .error (.duplicateCard card) => "duplicate_card:" ++ cardStr card
    | .error (.incompleteDeck len) => "incomplete_deck:" ++ toString len
  let emptyResult := match fromDeck? { seed := 5, drawMode := .one } [] with
    | .ok _ => "ok"
    | .error (.duplicateCard card) => "duplicate_card:" ++ cardStr card
    | .error (.incompleteDeck len) => "incomplete_deck:" ++ toString len
  let shortResult := match fromDeck? { seed := 5, drawMode := .one } (identity.dropLast) with
    | .ok _ => "ok"
    | .error (.duplicateCard card) => "duplicate_card:" ++ cardStr card
    | .error (.incompleteDeck len) => "incomplete_deck:" ++ toString len
  let fullPass1 :=
    let g := newGame { seed := 0, drawMode := .one }
    let initialHash := stateHash g
    match runPure g ((List.range 24).map (fun _ => Action.draw) ++ [Action.recycle]) with
    | some final => decide (stateHash final = initialHash)
    | none => false
  [ "replay same_seed_equal=" ++ boolStr (decide (a = b)),
    "replay same_seed_hash_equal=" ++ boolStr (decide (stateHash a = stateHash b)),
    "replay different_seed_hash_diff=" ++ boolStr (decide (stateHash a ≠ stateHash c)),
    "replay different_draw_mode_hash_diff=" ++ boolStr (decide (stateHash a ≠ stateHash d)),
    "replay draw_history_equal=" ++ boolStr (decide (drawA.1 = drawB.1)),
    "replay draw1_seed0_hash=" ++ hex16 (stateHash drawA.1),
    "replay draw3_seed42_hash=" ++ hex16 (stateHash drawThree.1),
    "replay hidden_card_hash_diff=" ++ boolStr hiddenDiff,
    "replay from_deck_equals_from_permutation=" ++ boolStr fromDeckEq,
    "replay draw1_full_pass_restores=" ++ boolStr fullPass1,
    "validation duplicate=" ++ duplicateResult ++ " empty=" ++ emptyResult ++
      " short=" ++ shortResult ]

def reportLines : List String :=
  [ "solitaire_conformance v1" ] ++
    dealLines ++
    corpusLines ++
    shuffleLines ++
    initialLegalLines ++
    seed0Sequence ++
    seed42Sequence ++
    fullPass42 ++
    validationTrace ++
    winLines ++
    drainLines ++
    replayLines

end SolitaireConformance

def main : IO Unit := do
  for line in SolitaireConformance.reportLines do
    IO.println line
