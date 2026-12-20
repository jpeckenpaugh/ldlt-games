import Umpire.Types

/-!
# Minimal canonical JSONL parser

Mirrors `parse_intent` / `parse_event` in `crates/ldlt-umpire/src/wire.rs`.
This is intentionally not a general JSON parser: keys are a fixed schema,
keys may be in any order, each key at most once, unknown keys are rejected,
escapes are rejected, and only ASCII whitespace (space, tab, CR, LF) is
tolerated. Conformance covers ASCII inputs; the Lean parser is character
based.
-/

namespace Umpire

inductive ParseError where
  | empty
  | unknownIntent
  | badField
  | badMove
  | badRounds
  | overflow
  deriving DecidableEq, Repr, Inhabited

namespace ParseError

def asStr : ParseError → String
  | .empty => "empty"
  | .unknownIntent => "unknown_intent"
  | .badField => "bad_field"
  | .badMove => "bad_move"
  | .badRounds => "bad_rounds"
  | .overflow => "overflow"

end ParseError

private def isDigitChar (c : Char) : Bool :=
  let n := c.toNat
  48 ≤ n && n ≤ 57

private def isAlphaChar (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)

private def isAlnumChar (c : Char) : Bool :=
  isDigitChar c || isAlphaChar c

private def skipWs : List Char → List Char
  | ' ' :: rest => skipWs rest
  | '\t' :: rest => skipWs rest
  | '\r' :: rest => skipWs rest
  | '\n' :: rest => skipWs rest
  | rest => rest

private def expectChar (expected : Char) : List Char → Except ParseError (List Char)
  | c :: rest => if c = expected then .ok rest else .error .badField
  | [] => .error .badField

private def parseStringAux (acc : List Char) : List Char → Except ParseError (String × List Char)
  | '"' :: rest => .ok (String.ofList (acc.reverse), rest)
  | '\\' :: _ => .error .badField
  | c :: rest =>
      if c.toNat < 0x20 then .error .badField
      else parseStringAux (c :: acc) rest
  | [] => .error .badField

private def parseString : List Char → Except ParseError (String × List Char)
  | '"' :: rest => parseStringAux [] rest
  | _ => .error .badField

private def MAX_U64 : Nat := 18446744073709551615

private partial def parseNumberAux (digits : Nat) (acc : Nat) :
    List Char → Except ParseError (Nat × List Char)
  | c :: rest =>
      if isDigitChar c then
        let acc' := acc * 10 + (c.toNat - 48)
        if acc' > MAX_U64 then .error .overflow
        else parseNumberAux (digits + 1) acc' rest
      else if digits = 0 then .error .badField
      else if isAlnumChar c || c = '_' || c = '.' then .error .badField
      else .ok (acc, c :: rest)
  | [] =>
      if digits = 0 then .error .badField else .ok (acc, [])

private def parseNumber : List Char → Except ParseError (Nat × List Char)
  | chars => parseNumberAux 0 0 chars

private def parseMoveToken (token : String) : Except ParseError Move :=
  match token.toList with
  | [c] => match Move.parse c with
    | some mv => .ok mv
    | none => .error .badMove
  | _ => .error .badMove

private def parseHash (token : String) : Except ParseError UInt64 := do
  let chars := token.toList
  match chars with
  | '0' :: 'x' :: rest =>
      if rest.length ≠ 16 then .error .badField
      else
        let rec loop (acc : Nat) : List Char → Except ParseError Nat
          | [] => .ok acc
          | c :: cs =>
              let n := c.toNat
              if 48 ≤ n && n ≤ 57 then loop (acc * 16 + (n - 48)) cs
              else if 97 ≤ n && n ≤ 102 then loop (acc * 16 + (n - 97 + 10)) cs
              else .error .badField
        match loop 0 rest with
        | .ok value => .ok (UInt64.ofNat value)
        | .error e => .error e
  | _ => .error .badField

private def checkNo (cond : Bool) : Except ParseError Unit :=
  if cond then .error .badField else .ok ()

/-- Fields collected from an intent object. -/
private structure IntentFields where
  intent : Option String := none
  seed : Option Nat := none
  rounds : Option Nat := none
  move : Option String := none

private def IntentFields.setIntent (f : IntentFields) (v : String) :
    Except ParseError IntentFields :=
  if f.intent.isSome then .error .badField else .ok { f with intent := some v }

private def IntentFields.setSeed (f : IntentFields) (v : Nat) :
    Except ParseError IntentFields :=
  if f.seed.isSome then .error .badField else .ok { f with seed := some v }

private def IntentFields.setRounds (f : IntentFields) (v : Nat) :
    Except ParseError IntentFields :=
  if f.rounds.isSome then .error .badField else .ok { f with rounds := some v }

private def IntentFields.setMove (f : IntentFields) (v : String) :
    Except ParseError IntentFields :=
  if f.move.isSome then .error .badField else .ok { f with move := some v }

private partial def parseIntentsMore (p : List Char) (f : IntentFields) :
    Except ParseError (IntentFields × List Char) :=
  match parseString (skipWs p) with
  | .error e => .error e
  | .ok (key, p1) =>
      match expectChar ':' (skipWs p1) with
      | .error e => .error e
      | .ok p2 =>
          let pv := skipWs p2
          let parsed : Except ParseError (IntentFields × List Char) :=
            match key with
            | "intent" =>
                match parseString pv with
                | .error e => .error e
                | .ok (v, rest) =>
                    match f.setIntent v with
                    | .error e => .error e
                    | .ok f' => .ok (f', rest)
            | "seed" =>
                match parseNumber pv with
                | .error e => .error e
                | .ok (v, rest) =>
                    match f.setSeed v with
                    | .error e => .error e
                    | .ok f' => .ok (f', rest)
            | "rounds" =>
                match parseNumber pv with
                | .error e => .error e
                | .ok (v, rest) =>
                    match f.setRounds v with
                    | .error e => .error e
                    | .ok f' => .ok (f', rest)
            | "move" =>
                match parseString pv with
                | .error e => .error e
                | .ok (v, rest) =>
                    match f.setMove v with
                    | .error e => .error e
                    | .ok f' => .ok (f', rest)
            | _ => .error .badField
          match parsed with
          | .error e => .error e
          | .ok (f', rest) =>
              match skipWs rest with
              | ',' :: after => parseIntentsMore after f'
              | '}' :: after => .ok (f', after)
              | _ => .error .badField

private def parseIntentFields (p : List Char) : Except ParseError (IntentFields × List Char) :=
  let q := skipWs p
  match q with
  | '}' :: rest => .ok ({}, rest)
  | _ => parseIntentsMore q {}

/-- Parse one JSONL intent line (trailing newline optional). -/
def parseIntent (line : String) : Except ParseError Intent := do
  let chars := line.toList
  let p := skipWs chars
  if p.isEmpty then .error .empty
  else
    let p ← expectChar '{' p
    let (f, rest) ← parseIntentFields p
    let tail := skipWs rest
    if !tail.isEmpty then .error .badField
    else
      match f.intent with
      | none => .error .badField
      | some "new_match" =>
          match f.move with
          | some _ => .error .badField
          | none =>
              match f.seed with
              | none => .error .badField
              | some seed =>
                  let rounds := f.rounds.getD 5
                  if rounds = 0 || rounds > 9 then .error .badRounds
                  else .ok (.newMatch (UInt64.ofNat seed) rounds)
      | some "play_move" =>
          match f.seed, f.rounds with
          | some _, _ | _, some _ => .error .badField
          | none, none =>
              match f.move with
              | none => .error .badField
              | some token =>
                  let mv ← parseMoveToken token
                  .ok (.playMove mv)
      | some "reset" =>
          match f.seed, f.rounds, f.move with
          | none, none, none => .ok .reset
          | _, _, _ => .error .badField
      | some _ => .error .unknownIntent

/-- Fields collected from an event object. -/
private structure EventFields where
  event : Option String := none
  seed : Option Nat := none
  rounds : Option Nat := none
  round : Option Nat := none
  wins : Option Nat := none
  losses : Option Nat := none
  draws : Option Nat := none
  move : Option String := none
  result : Option String := none
  reason : Option String := none
  hash : Option String := none

private def EventFields.setStr (field : String) (v : String) (f : EventFields) :
    Except ParseError EventFields :=
  match field with
  | "event" =>
      if f.event.isSome then .error .badField else .ok { f with event := some v }
  | "move" =>
      if f.move.isSome then .error .badField else .ok { f with move := some v }
  | "result" =>
      if f.result.isSome then .error .badField else .ok { f with result := some v }
  | "reason" =>
      if f.reason.isSome then .error .badField else .ok { f with reason := some v }
  | "hash" =>
      if f.hash.isSome then .error .badField else .ok { f with hash := some v }
  | _ => .error .badField

private def EventFields.setNum (field : String) (v : Nat) (f : EventFields) :
    Except ParseError EventFields :=
  match field with
  | "seed" =>
      if f.seed.isSome then .error .badField else .ok { f with seed := some v }
  | "rounds" =>
      if f.rounds.isSome then .error .badField else .ok { f with rounds := some v }
  | "round" =>
      if f.round.isSome then .error .badField else .ok { f with round := some v }
  | "wins" =>
      if f.wins.isSome then .error .badField else .ok { f with wins := some v }
  | "losses" =>
      if f.losses.isSome then .error .badField else .ok { f with losses := some v }
  | "draws" =>
      if f.draws.isSome then .error .badField else .ok { f with draws := some v }
  | _ => .error .badField

private partial def parseEventsMore (p : List Char) (f : EventFields) :
    Except ParseError (EventFields × List Char) :=
  match parseString (skipWs p) with
  | .error e => .error e
  | .ok (key, p1) =>
      match expectChar ':' (skipWs p1) with
      | .error e => .error e
      | .ok p2 =>
          let pv := skipWs p2
          let isStr := key == "event" || key == "move" || key == "result" ||
                       key == "reason" || key == "hash"
          let isNum := key == "seed" || key == "rounds" || key == "round" ||
                       key == "wins" || key == "losses" || key == "draws"
          let parsed : Except ParseError (EventFields × List Char) :=
            if isStr then
              match parseString pv with
              | .error e => .error e
              | .ok (v, rest) =>
                  match f.setStr key v with
                  | .error e => .error e
                  | .ok f' => .ok (f', rest)
            else if isNum then
              match parseNumber pv with
              | .error e => .error e
              | .ok (v, rest) =>
                  match f.setNum key v with
                  | .error e => .error e
                  | .ok f' => .ok (f', rest)
            else .error .badField
          match parsed with
          | .error e => .error e
          | .ok (f', rest) =>
              match skipWs rest with
              | ',' :: after => parseEventsMore after f'
              | '}' :: after => .ok (f', after)
              | _ => .error .badField

private def parseEventFields (p : List Char) : Except ParseError (EventFields × List Char) :=
  let q := skipWs p
  match q with
  | '}' :: rest => .ok ({}, rest)
  | _ => parseEventsMore q {}

private def requiredU8 (value : Option Nat) : Except ParseError Nat :=
  match value with
  | none => .error .badField
  | some v => if v ≤ 255 then .ok v else .error .overflow

private def parseRejectReason (token : String) : Except ParseError RejectReason :=
  match token with
  | "invalid_move" => .ok .invalidMove
  | "out_of_turn" => .ok .outOfTurn
  | "match_over" => .ok .matchOver
  | "bad_rounds" => .ok .badRounds
  | "no_match" => .ok .noMatch
  | _ => .error .badField

private def parseOutcome (token : String) : Except ParseError Outcome :=
  match token with
  | "WIN" => .ok .win
  | "LOSS" => .ok .loss
  | "DRAW" => .ok .draw
  | _ => .error .badField

/-- Parse one canonical event line (trailing newline optional). -/
def parseEvent (line : String) : Except ParseError Event := do
  let p := skipWs line.toList
  if p.isEmpty then .error .empty
  else
    let p ← expectChar '{' p
    let (f, rest) ← parseEventFields p
    let tail := skipWs rest
    if !tail.isEmpty then .error .badField
    else
      match f.event with
      | none => .error .badField
      | some "match_started" =>
          checkNo (f.round.isSome || f.wins.isSome || f.losses.isSome ||
                   f.draws.isSome || f.move.isSome || f.result.isSome ||
                   f.reason.isSome || f.hash.isSome)
          let seed ← match f.seed with | some v => .ok v | none => .error .badField
          let rounds ← requiredU8 f.rounds
          .ok (.matchStarted (UInt64.ofNat seed) rounds)
      | some "move_accepted" =>
          checkNo (f.seed.isSome || f.rounds.isSome || f.wins.isSome ||
                   f.losses.isSome || f.draws.isSome || f.result.isSome ||
                   f.reason.isSome || f.hash.isSome)
          let round ← requiredU8 f.round
          let token ← match f.move with | some v => .ok v | none => .error .badField
          let mv ← parseMoveToken token
          .ok (.moveAccepted round mv)
      | some "ai_moved" =>
          checkNo (f.seed.isSome || f.rounds.isSome || f.wins.isSome ||
                   f.losses.isSome || f.draws.isSome || f.result.isSome ||
                   f.reason.isSome || f.hash.isSome)
          let round ← requiredU8 f.round
          let token ← match f.move with | some v => .ok v | none => .error .badField
          let mv ← parseMoveToken token
          .ok (.aiMoved round mv)
      | some "round_resolved" =>
          checkNo (f.seed.isSome || f.rounds.isSome || f.reason.isSome ||
                   f.hash.isSome)
          let token ← match f.result with | some v => .ok v | none => .error .badField
          let outcome ← parseOutcome token
          let round ← requiredU8 f.round
          let wins ← requiredU8 f.wins
          let losses ← requiredU8 f.losses
          let draws ← requiredU8 f.draws
          .ok (.roundResolved round outcome wins losses draws)
      | some "match_over" =>
          checkNo (f.seed.isSome || f.rounds.isSome || f.round.isSome ||
                   f.move.isSome || f.result.isSome || f.reason.isSome)
          let wins ← requiredU8 f.wins
          let losses ← requiredU8 f.losses
          let draws ← requiredU8 f.draws
          let token ← match f.hash with | some v => .ok v | none => .error .badField
          let hash ← parseHash token
          .ok (.matchOver wins losses draws hash)
      | some "rejected" =>
          checkNo (f.seed.isSome || f.rounds.isSome || f.round.isSome ||
                   f.wins.isSome || f.losses.isSome || f.draws.isSome ||
                   f.move.isSome || f.result.isSome || f.hash.isSome)
          let token ← match f.reason with | some v => .ok v | none => .error .badField
          let reason ← parseRejectReason token
          .ok (.rejected reason)
      | some _ => .error .unknownIntent

end Umpire
