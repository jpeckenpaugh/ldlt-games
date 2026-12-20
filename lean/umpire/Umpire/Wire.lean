import Umpire.Types

/-!
# Canonical JSONL rendering and FNV-1a 64

Mirrors the canonical event encoder, journal line wrapper, and commitment
fold in `crates/ldlt-umpire/src/wire.rs`, `hash.rs`, and `state.rs`.
-/


namespace Umpire

/-- FNV-1a 64 offset basis. -/
def FNV_OFFSET_BASIS : UInt64 := 0xcbf29ce484222325

/-- FNV-1a 64 prime. -/
def FNV_PRIME : UInt64 := 0x00000100000001b3

/-- Fold one byte into an FNV-1a 64 state. -/
def fnvByte (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * FNV_PRIME

/-- Continue an FNV-1a 64 state over a UTF-8 string. -/
def fnvFrom (init : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl fnvByte init

/-- FNV-1a 64 over a string. -/
def fnv1a (s : String) : UInt64 := fnvFrom FNV_OFFSET_BASIS s

private def hexDigit (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Lowercase bare 16-digit hex. -/
def hexU64Bare (n : UInt64) : String :=
  let shifts := [60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0]
  let digits := shifts.map (fun sh =>
    let d := ((n >>> UInt64.ofNat sh) &&& 15).toNat
    hexDigit d)
  String.ofList digits

/-- Lowercase, zero-padded `0x` + 16 hex digits. -/
def hexU64 (n : UInt64) : String :=
  "0x" ++ hexU64Bare n

/-- Canonical JSON encoding of an event, without trailing newline. -/
def renderEvent : Event → String
  | .matchStarted seed rounds =>
      "{\"event\":\"match_started\",\"seed\":" ++ toString seed ++
        ",\"rounds\":" ++ toString rounds ++ "}"
  | .moveAccepted round mv =>
      "{\"event\":\"move_accepted\",\"round\":" ++ toString round ++
        ",\"move\":\"" ++ mv.asStr ++ "\"}"
  | .aiMoved round mv =>
      "{\"event\":\"ai_moved\",\"round\":" ++ toString round ++
        ",\"move\":\"" ++ mv.asStr ++ "\"}"
  | .roundResolved round outcome wins losses draws =>
      "{\"event\":\"round_resolved\",\"round\":" ++ toString round ++
        ",\"result\":\"" ++ outcome.asStr ++ "\",\"wins\":" ++ toString wins ++
        ",\"losses\":" ++ toString losses ++ ",\"draws\":" ++ toString draws ++ "}"
  | .matchOver wins losses draws hash =>
      "{\"event\":\"match_over\",\"wins\":" ++ toString wins ++
        ",\"losses\":" ++ toString losses ++ ",\"draws\":" ++ toString draws ++
        ",\"hash\":\"" ++ hexU64 hash ++ "\"}"
  | .rejected reason =>
      "{\"event\":\"rejected\",\"reason\":\"" ++ reason.asStr ++ "\"}"

/-- Canonical JSON encoding of an intent. -/
def renderIntent : Intent → String
  | .newMatch seed rounds =>
      "{\"intent\":\"new_match\",\"seed\":" ++ toString seed ++
        ",\"rounds\":" ++ toString rounds ++ "}"
  | .playMove mv =>
      "{\"intent\":\"play_move\",\"move\":\"" ++ mv.asStr ++ "\"}"
  | .reset => "{\"intent\":\"reset\"}"

/-- Fold a committed event's canonical JSON plus LF into a commitment. -/
def foldEvent (h : UInt64) (event : Event) : UInt64 :=
  if event.isCommitted then
    fnvFrom (fnvFrom h (renderEvent event)) "\n"
  else h

/-- Journal severity label. -/
structure JournalEntry where
  seq : Nat
  event : Event
  deriving DecidableEq, Repr, Inhabited

/-- Canonical journal wrapper line, without trailing newline. -/
def renderJournalEntry (entry : JournalEntry) : String :=
  "{\"seq\":" ++ toString entry.seq ++
    ",\"level\":\"" ++ entry.event.level.asStr ++ "\",\"event\":" ++
    renderEvent entry.event ++ "}"

end Umpire
