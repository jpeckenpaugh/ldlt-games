import Std
import Umpire.Contract
import Umpire.Parse
import Umpire.Proofs

/-!
# Lean conformance oracle for `ldlt-umpire`

Emits a deterministic report from the Lean model of the RPS-0 authority:

- the frozen contract documents and fingerprint,
- seeded AI vectors and canonical event/journal rendering,
- wire parser accept/reject behavior on canonical and malformed lines,
- scripted authority intent transcripts (including rejections, resets,
  configured round counts, terminal actions, and journal ring overflow),
- direct latched out-of-turn / snapshot-restore / journal-record checks, and
- an exhaustive bounded state walk from the fresh authority state.

`lean/umpire/rust_conformance` emits the same report directly from the Rust
crate. `check_conformance.sh` diffs the two byte for byte.
-/

open Umpire

namespace Conformance

def phaseStr : Phase → String
  | .idle => "idle"
  | .playing => "playing"
  | .matchOver => "match_over"

def stateKey (s : State) : String :=
  "phase=" ++ phaseStr s.phase ++
  "|round=" ++ toString s.round ++
  "|rounds=" ++ toString s.rounds ++
  "|seed=" ++ toString s.seed ++
  "|wins=" ++ toString s.wins ++
  "|losses=" ++ toString s.losses ++
  "|draws=" ++ toString s.draws ++
  "|commitment=" ++ hexU64 s.commitment ++
  "|moves=" ++ toString s.moves_this_round

def intentKey : Intent → String
  | .newMatch seed rounds =>
      "new_match(seed=" ++ toString seed ++ ",rounds=" ++ toString rounds ++ ")"
  | .playMove mv => "play_move(" ++ mv.asStr ++ ")"
  | .reset => "reset"

def eventsKey (log : EventLog) : String :=
  String.intercalate ";" (log.events.map renderEvent)

/-! ## Contract and wire reports -/

def contractLines : List String :=
  [ "contract abi=" ++ toString ABI_VERSION,
    "contract fingerprint=" ++ hexU64 contractFingerprint ]

def aiReport : List String :=
  let seeds : List UInt64 := [0, 1, 42, 0xDEADBEEFCAFEBABE, 0xFFFFFFFFFFFFFFFF]
  seeds.flatMap (fun seed =>
    (List.range 11).map (fun round =>
      "ai seed=" ++ toString seed ++ " round=" ++ toString round ++
        " move=" ++ (aiMove seed round).asStr))

def fnvReport : List String :=
  [ "fnv empty=" ++ hexU64 (fnv1a ""),
    "fnv a=" ++ hexU64 (fnv1a "a"),
    "fnv foobar=" ++ hexU64 (fnv1a "foobar"),
    "fnv line=" ++ hexU64 (fnv1a "{\"event\":\"rejected\",\"reason\":\"no_match\"}\n") ]

def sampleEvents : List Event :=
  [ .matchStarted 42 5,
    .moveAccepted 1 .rock,
    .aiMoved 1 .paper,
    .roundResolved 1 .loss 0 1 0,
    .matchOver 1 3 1 0x0123456789abcdef,
    .rejected .invalidMove,
    .matchOver 0 0 0 1,
    .matchStarted 0 9,
    .moveAccepted 9 .scissors,
    .roundResolved 9 .draw 9 9 9,
    .matchOver 0 0 0 0,
    .rejected .noMatch ]

def eventJsonReport : List String :=
  (sampleEvents.zipIdx.map (fun (ev, i) =>
    "event_json " ++ toString i ++ " " ++ renderEvent ev)) ++
  [ "event_json longest " ++ renderEvent (.roundResolved 255 .win 255 255 255),
    "event_json maxhash " ++ renderEvent (.matchOver 255 255 255 0xFFFFFFFFFFFFFFFF) ]

def journalLineReport : List String :=
  let entries : List JournalEntry :=
    [ { seq := 0, event := .matchStarted 42 5 },
      { seq := 5, event := .rejected .noMatch },
      { seq := 4294967295, event := .matchOver 1 3 1 0x0123456789abcdef } ]
  entries.zipIdx.map (fun (entry, i) =>
    "journal_line " ++ toString i ++ " " ++ renderJournalEntry entry)

def intentParseInputs : List String :=
  [ "{\"intent\":\"new_match\",\"seed\":42,\"rounds\":5}",
    "{\"intent\":\"play_move\",\"move\":\"R\"}",
    "{\"intent\":\"reset\"}",
    "{\"intent\":\"new_match\",\"seed\":7}",
    " \t{ \"rounds\" : 5 ,\n \"intent\" : \"new_match\" , \"seed\" : 42 }\r\n",
    "{\"move\":\"S\",\"intent\":\"play_move\"}\n",
    "{\"intent\":\"new_match\",\"seed\":18446744073709551615,\"rounds\":9}",
    "{\"intent\":\"new_match\",\"seed\":0,\"rounds\":1}",
    "{\"intent\":\"play_move\",\"move\":\"s\"}",
    "{\"intent\":\"reset\",\"intent\":\"reset\"}",
    "{\"intent\":\"reset\",\"seed\":1}",
    "{\"intent\":\"reset\",}",
    "{}",
    "",
    "  \n\t",
    "{\"intent\":\"bogus\"}",
    "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":5,\"extra\":0}",
    "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":5,\"rounds\":5}",
    "{\"intent\":\"play_move\"}",
    "{\"intent\":\"play_move\",\"move\":\"RR\"}",
    "{\"intent\":\"play_move\",\"move\":\"\"}",
    "{\"intent\":\"play_move\",\"move\":\"X\"}",
    "{\"intent\":\"play_move\",\"move\":\"R\",\"move\":\"P\"}",
    "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":0}",
    "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":10}",
    "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":256}",
    "{\"intent\":\"new_match\",\"seed\":18446744073709551616,\"rounds\":5}",
    "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":999999999999999999999999}",
    "{\"intent\":\"new_match\",\"seed\":-1}",
    "{\"intent\":\"new_match\",\"seed\":1.0}",
    "{\"intent\":\"new_match\",\"seed\":1",
    "{\"intent\":\"res\\et\"}",
    "not json",
    "{\"intent\":\"reset\"} trailing",
    "{\"intent\":\"new_match\",\"seed\":\"1\",\"rounds\":5}" ]

def eventParseInputs : List String :=
  let canonical := sampleEvents.map (fun ev => renderEvent ev ++ "\n")
  let extra :=
    [ " \t{ \"rounds\" : 5 ,\n \"event\" : \"match_started\" , \"seed\" : 42 }\r\n",
      "{\"move\":\"r\",\"round\":1,\"event\":\"move_accepted\"}",
      "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"WIN\",\"wins\":1,\"losses\":0,\"draws\":0,\"move\":\"R\"}",
      "{\"hash\":\"0x0000000000000001\",\"draws\":0,\"losses\":0,\"wins\":0,\"event\":\"match_over\"}",
      "{\"reason\":\"no_match\",\"event\":\"rejected\"}",
      "{\"event\":\"ai_moved\",\"round\":3,\"move\":\"S\"}" ]
  let bad :=
    [ "",
      "  \n",
      "{}",
      "{\"event\":\"bogus\"}",
      "{\"event\":\"match_started\",\"seed\":1,\"rounds\":5,\"extra\":1}",
      "{\"event\":\"match_started\",\"seed\":1,\"rounds\":5,\"rounds\":5}",
      "{\"event\":\"match_started\",\"seed\":1}",
      "{\"event\":\"match_started\",\"rounds\":5}",
      "{\"event\":\"match_started\",\"seed\":1,\"rounds\":256}",
      "{\"event\":\"match_started\",\"seed\":1,\"rounds\":5,\"round\":1}",
      "{\"event\":\"move_accepted\",\"round\":256,\"move\":\"R\"}",
      "{\"event\":\"move_accepted\",\"round\":1,\"move\":\"X\"}",
      "{\"event\":\"move_accepted\",\"round\":1,\"move\":\"RR\"}",
      "{\"event\":\"move_accepted\",\"round\":1,\"move\":\"R\",\"seed\":1}",
      "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"WIN\",\"wins\":1,\"losses\":0}",
      "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"win\",\"wins\":1,\"losses\":0,\"draws\":0}",
      "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"DRAW\",\"wins\":0,\"losses\":0,\"draws\":0,\"hash\":\"0x0000000000000001\"}",
      "{\"event\":\"match_over\",\"wins\":1,\"losses\":0,\"draws\":0,\"hash\":\"0x1\"}",
      "{\"event\":\"match_over\",\"wins\":1,\"losses\":0,\"draws\":0,\"hash\":\"0x0123456789ABCDEF\"}",
      "{\"event\":\"match_over\",\"wins\":1,\"losses\":0,\"draws\":0,\"hash\":\"0x0123456789abcde\"}",
      "{\"event\":\"rejected\",\"reason\":\"nope\"}",
      "{\"event\":\"rejected\"}",
      "{\"event\":\"rejected\",\"reason\":\"no_match\",\"seed\":1}",
      "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"WIN\",\"wins\":256,\"losses\":0,\"draws\":0}",
      "{\"event\":\"match_started\",\"seed\":18446744073709551616,\"rounds\":5}",
      "{\"event\":\"rejected\",\"reason\":\"no_match\"} trailing",
      "not json" ]
  canonical ++ extra ++ bad

def parseIntentReport : List String :=
  intentParseInputs.zipIdx.map (fun (line, i) =>
    match parseIntent line with
    | .ok intent => "parse_intent " ++ toString i ++ " ok " ++ intentKey intent
    | .error e => "parse_intent " ++ toString i ++ " err " ++ e.asStr)

def parseEventReport : List String :=
  eventParseInputs.zipIdx.map (fun (line, i) =>
    match parseEvent line with
    | .ok ev => "parse_event " ++ toString i ++ " ok " ++ renderEvent ev
    | .error e => "parse_event " ++ toString i ++ " err " ++ e.asStr)

/-! ## Scripted transcripts -/

def jNew (seed : UInt64) (rounds : Nat) : String :=
  "{\"intent\":\"new_match\",\"seed\":" ++ toString seed ++
    ",\"rounds\":" ++ toString rounds ++ "}"

def jNewDefault (seed : UInt64) : String :=
  "{\"intent\":\"new_match\",\"seed\":" ++ toString seed ++ "}"

def jMove (mv : String) : String :=
  "{\"intent\":\"play_move\",\"move\":\"" ++ mv ++ "\"}"

def jReset : String := "{\"intent\":\"reset\"}"

def moveSequence (moves : List String) : List String := moves.map jMove

def matchTranscript (seed : UInt64) (rounds : Nat) (moves : List String) : List String :=
  jNew seed rounds :: moveSequence moves

def transcriptForRounds : List String :=
  (List.range 9).flatMap (fun i =>
    let rounds := i + 1
    let seed : UInt64 := UInt64.ofNat (100 + rounds)
    let moves := (List.range rounds).map (fun j =>
      match j % 3 with
      | 0 => "R"
      | 1 => "P"
      | _ => "S")
    matchTranscript seed rounds moves)

def budgetTranscript (count : Nat) : List String :=
  (List.range count).map (fun _ => jMove "R")

def scriptedTranscripts : List (String × List String) :=
  [ ("full_match_seed42", matchTranscript 42 5 ["R", "P", "S", "R", "P"]),
    ("best_of_1", matchTranscript 7 1 ["R"]),
    ("rounds_9_max_seed",
      matchTranscript 18446744073709551615 9
        ["R", "P", "S", "R", "P", "S", "R", "P", "S"]),
    ("rejections_and_reset",
      [ jMove "R",
        jNew 42 0,
        jNew 42 10,
        jNew 42 5,
        jMove "R",
        jMove "p",
        jReset,
        jMove "S",
        jNewDefault 9,
        jMove "S",
        jReset ]),
    ("wire_parse_failures",
      [ jNew 1 2,
        "{\"intent\":\"play_move\",\"move\":\"X\"}",
        "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":256}",
        "{\"intent\":\"new_match\",\"seed\":18446744073709551616,\"rounds\":5}",
        "{\"intent\":\"unknown\"}",
        "{\"intent\":\"reset\",\"seed\":1}",
        "{\"intent\":\"new_match\",\"seed\":1,\"extra\":0}",
        "{\"intent\":\"play_move\"}",
        "{\"intent\":\"play_move\",\"move\":\"RR\"}",
        "{\"seed\":2,\"rounds\":1,\"intent\":\"new_match\"}",
        "{\"intent\":\"play_move\",\"move\":\"r\"}",
        "{\"intent\":\"play_move\",\"move\":\"R\"}",
        "",
        "  \n\t" ]),
    ("new_match_from_any_phase",
      [ jNew 5 3,
        jMove "R",
        jMove "P",
        jNew 6 2,
        jMove "S",
        jMove "R",
        jMove "P",
        jNew 8 1,
        jMove "P",
        jReset ]),
    ("journal_ring_overflow",
      budgetTranscript 40 ++ [ jNew 11 2, jMove "R", jMove "P", jReset ]),
    ("different_seed_a", matchTranscript 42 3 ["R", "R", "R"]),
    ("different_seed_b", matchTranscript 43 3 ["R", "R", "R"]),
    ("seed_zero_rounds2", matchTranscript 0 2 ["R", "P"]),
    ("all_round_counts_1_to_9", transcriptForRounds ++ [ jMove "R", jReset ]) ]

def runTranscriptLines (name : String) (inputs : List String) : List String :=
  let rec go (idx : Nat) (a : Authority) (rest : List String) : List String :=
    match rest with
    | [] => []
    | line :: tail =>
        match parseIntent line with
        | .error e =>
            ("trace " ++ name ++ " " ++ toString idx ++ " parse_err " ++ e.asStr) ::
              go (idx + 1) a tail
        | .ok intent =>
            let result := a.apply intent
            let a' := result.1
            let log := result.2
            let header :=
              "trace " ++ name ++ " " ++ toString idx ++ " intent " ++ intentKey intent
            let evLines := log.events.map (fun ev =>
              "event " ++ name ++ " " ++ toString idx ++ " " ++ renderEvent ev)
            let stateLine :=
              "state " ++ name ++ " " ++ toString idx ++ " " ++ stateKey a'.state
            let jHead :=
              "journal " ++ name ++ " " ++ toString idx ++
                " len=" ++ toString a'.journal.len ++
                " dropped=" ++ toString a'.journal.dropped ++
                " next_seq=" ++ toString a'.journal.nextSeq
            let jLines := a'.journal.entries.map (fun entry =>
              "jline " ++ name ++ " " ++ toString idx ++ " " ++ renderJournalEntry entry)
            header :: (evLines ++ [stateLine, jHead] ++ jLines ++
              go (idx + 1) a' tail)
  go 0 Authority.new inputs

def transcriptReport : List String :=
  scriptedTranscripts.flatMap (fun (name, inputs) =>
    runTranscriptLines name inputs)

/-! ## Direct state / journal checks -/

def latchedState : State :=
  { phase := .playing
    round := 2
    rounds := 5
    seed := 5
    wins := 0
    losses := 0
    draws := 0
    commitment := FNV_OFFSET_BASIS
    moves_this_round := 1 }


def journalRebuildEvents : List Event :=
  [ .matchStarted 42 5,
    .rejected .noMatch,
    .moveAccepted 1 .rock,
    .aiMoved 1 .paper,
    .roundResolved 1 .loss 0 1 0 ]

def journalRebuildReport : List String :=
  let showJournal (label : String) (result : Option EventJournal) : List String :=
    match result with
    | none => [ label ++ " none" ]
    | some j =>
        (label ++ " ok len=" ++ toString j.len ++
          " next_seq=" ++ toString j.nextSeq ++
          " dropped=" ++ toString j.dropped) ::
        j.entries.map (fun entry => label ++ " entry " ++ renderJournalEntry entry)
  let many := List.replicate 33 (Event.rejected .outOfTurn)
  showJournal "from_events sample" (EventJournal.fromEvents journalRebuildEvents 10 2) ++
  showJournal "from_events empty" (EventJournal.fromEvents [] 0 0) ++
  showJournal "from_events exact" (EventJournal.fromEvents journalRebuildEvents 5 0) ++
  showJournal "from_events underflow" (EventJournal.fromEvents journalRebuildEvents 4 0) ++
  showJournal "from_events overcap" (EventJournal.fromEvents many 33 0)

def directReport : List String :=
  let latchedResult := latchedState.apply (.playMove .paper)
  let latchedLines :=
    [ "latched before " ++ stateKey latchedState,
      "latched after " ++ stateKey latchedResult.1,
      "latched unchanged " ++ toString (decide (latchedResult.1 = latchedState)),
      "latched events " ++ eventsKey latchedResult.2 ]
  -- Snapshot/restore is a value copy; suffix behavior is identical.
  let base0 := State.new
  let (base1, _) := base0.apply (.newMatch 99 5)
  let (base2, _) := base1.apply (.playMove .rock)
  let (base3, _) := base2.apply (.playMove .paper)
  let snap := base3.snapshot
  let suffix : List Move := [.scissors, .rock, .paper]
  let (origState, origEvents) := suffix.foldl (fun (s, evs) mv =>
    let r := s.apply (.playMove mv)
    (r.1, evs ++ r.2.events)) (base3, [])
  let restored := (State.new).restore snap
  let (restState, restEvents) := suffix.foldl (fun (s, evs) mv =>
    let r := s.apply (.playMove mv)
    (r.1, evs ++ r.2.events)) (restored, [])
  let snapshotLines :=
    [ "snapshot equal " ++ toString (decide (snap = restored)),
      "snapshot final " ++ stateKey origState,
      "snapshot suffix equal " ++
        toString (decide (origState = restState && origEvents = restEvents)),
      "snapshot events " ++ eventsKey { events := origEvents } ]
  -- Authority adapter record/reset checks.
  let auth0 := Authority.new
  let (auth1, _) := auth0.apply (.newMatch 3 2)
  let auth2 := auth1.record (.rejected .invalidMove)
  let auth3 := auth2.reset
  let recordLines :=
    [ "record state unchanged " ++
        toString (decide (auth2.state = auth1.state)),
      "record hash unchanged " ++
        toString (decide (auth2.hash = auth1.hash)),
      "record journal len=" ++ toString auth2.journal.len ++
        " next_seq=" ++ toString auth2.journal.nextSeq ++
        " last=" ++
        match auth2.journal.entries.getLast? with
        | some entry => renderJournalEntry entry
        | none => "-",
      "reset state " ++ stateKey auth3.state,
      "reset journal len=" ++ toString auth3.journal.len ++
        " dropped=" ++ toString auth3.journal.dropped ++
        " next_seq=" ++ toString auth3.journal.nextSeq,
      "from_parts equal " ++
        toString (decide (Authority.fromParts auth2.state auth2.journal = auth2)) ]
  latchedLines ++ snapshotLines ++ recordLines

/-! ## Exhaustive bounded state walk -/

def walkActions : List Intent :=
  let seeds : List UInt64 := [0, 1, 42]
  let rounds : List Nat := [0, 1, 2, 3, 10]
  seeds.flatMap (fun seed => rounds.map (fun r => Intent.newMatch seed r)) ++
    [ Intent.playMove .rock, Intent.playMove .paper, Intent.playMove .scissors,
      Intent.reset ]

partial def boundedWalk (queue : List State) (visited : Std.HashSet String)
    (lines : List String) (count : Nat) : List String × Nat :=
  match queue with
  | [] => (lines, count)
  | s :: rest =>
      let fromKey := stateKey s
      let step := walkActions.foldl
        (fun (acc : List String × List State × Std.HashSet String × Nat) intent =>
          let (ls, q, vis, cnt) := acc
          let result := s.apply intent
          let key := stateKey result.1
          let tr := fromKey ++ "|" ++ renderIntent intent ++ "|" ++ key ++ "|" ++
            eventsKey result.2
          let (q', vis', cnt') :=
            if vis.contains key then (q, vis, cnt)
            else (q ++ [result.1], vis.insert key, cnt + 1)
          (tr :: ls, q', vis', cnt'))
        (lines, rest, visited, count)
      boundedWalk step.2.1 step.2.2.1 step.1 step.2.2.2

def boundedResult : List String × Nat :=
  let initial := State.new
  let seen : Std.HashSet String := ∅
  boundedWalk [initial] (seen.insert (stateKey initial)) [] 1

def boundedLinesSorted : List String :=
  List.mergeSort boundedResult.1

def fnvLines (lines : List String) : UInt64 :=
  lines.foldl (fun h line => fnvFrom (fnvFrom h line) "\n") FNV_OFFSET_BASIS

def boundedReport : List String :=
  [ "bounded_states " ++ toString boundedResult.2,
    "bounded_transitions " ++ toString boundedLinesSorted.length,
    "bounded_fnv " ++ hexU64 (fnvLines boundedLinesSorted) ]

/-! ## Full report -/

def report : String :=
  let fixed :=
    contractLines ++ aiReport ++ fnvReport ++ eventJsonReport ++ journalLineReport ++
    parseIntentReport ++ parseEventReport ++ transcriptReport ++ directReport ++
    journalRebuildReport ++ boundedReport
  String.intercalate "\n" fixed ++
    "\nmanifest_begin\n" ++ manifest ++
    "manifest_end\nhelp_begin\n" ++ help ++
    "help_end\nmanual_begin\n" ++ manual ++
    "manual_end\n"

end Conformance

def main : IO Unit := do
  let verbose ← IO.getEnv "UMPIRE_CONFORMANCE_VERBOSE"
  match verbose with
  | some _ =>
      for line in Conformance.boundedLinesSorted do
        IO.println line
  | none => pure ()
  IO.print Conformance.report
