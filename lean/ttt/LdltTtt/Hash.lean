import LdltTtt.Round
import LdltTtt.Game

/-!
# Canonical hashing and contract fingerprint for `ldlt-ttt`

This file mirrors the byte-oriented hashing in `crates/ldlt-ttt/src/hash.rs`,
`crates/ldlt-ttt/src/contract.rs`, `crates/ldlt-ttt/src/round.rs`, and
`crates/ldlt-ttt/src/game.rs`.

FNV-1a 64 is modelled over `Nat` with an explicit reduction modulo `2^64`.
The serializations below produce exactly the UTF-8 byte sequences hashed by the
Rust implementation. `native_decide` is used only for finite golden-vector
checks (short FNV vectors, the contract fingerprint constant, and concrete
state-hash sensitivity witnesses); all structural laws are proved ordinarily.
-/

namespace LdltTtt

/-! ## FNV-1a 64 -/

/-- FNV-1a 64-bit offset basis. -/
def fnvOffsetBasis : Nat := 0xcbf29ce484222325

/-- FNV-1a 64-bit prime. -/
def fnvPrime : Nat := 0x00000100000001b3

/-- One FNV-1a round: xor the byte, multiply, and reduce modulo `2^64`. -/
def fnvStep (h b : Nat) : Nat :=
  ((h ^^^ b) * fnvPrime) % 2^64

/-- Fold FNV-1a over a list of byte values starting from `init`. -/
def fnv1a64Bytes (init : Nat) : List Nat → Nat
  | [] => init
  | b :: rest => fnv1a64Bytes (fnvStep init b) rest

/-- FNV-1a 64 over a byte list from the standard offset basis. -/
def fnv1a64 (bytes : List Nat) : Nat :=
  fnv1a64Bytes fnvOffsetBasis bytes

/-- UTF-8 byte values of a Lean string, in order. -/
def stringBytes (s : String) : List Nat :=
  s.toUTF8.toList.map (fun b => b.toNat)

/-- FNV-1a 64 over a string's UTF-8 bytes, continuing from `init`. -/
def fnv1a64StringFrom (init : Nat) (s : String) : Nat :=
  fnv1a64Bytes init (stringBytes s)

/-- FNV-1a 64 over a string's UTF-8 bytes. -/
def fnv1a64String (s : String) : Nat :=
  fnv1a64StringFrom fnvOffsetBasis s

theorem fnv1a64Bytes_nil (init : Nat) :
    fnv1a64Bytes init [] = init := rfl

theorem fnv1a64Bytes_append (init : Nat) (xs ys : List Nat) :
    fnv1a64Bytes init (xs ++ ys) =
      fnv1a64Bytes (fnv1a64Bytes init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, fnv1a64Bytes]
    exact ih (fnvStep init b)

theorem fnv1a64Step_lt (h b : Nat) : fnvStep h b < 2^64 := by
  unfold fnvStep
  exact Nat.mod_lt _ (by decide)

theorem fnv1a64Bytes_lt (init : Nat) (bytes : List Nat) (hinit : init < 2^64) :
    fnv1a64Bytes init bytes < 2^64 := by
  induction bytes generalizing init with
  | nil => exact hinit
  | cons b rest ih =>
    exact ih (fnvStep init b) (fnv1a64Step_lt init b)

theorem fnv1a64_lt (bytes : List Nat) : fnv1a64 bytes < 2^64 :=
  fnv1a64Bytes_lt fnvOffsetBasis bytes (by decide)

theorem fnv1a64_empty : fnv1a64 [] = 0xcbf29ce484222325 := rfl

theorem fnv1a64_a : fnv1a64 [97] = 0xaf63dc4c8601ec8c := by decide

theorem fnv1a64_foobar :
    fnv1a64 [102, 111, 111, 98, 97, 114] = 0x85944171f73967e8 := by decide

/-- Lower-case hexadecimal with a `0x` prefix, zero-padded to 16 digits. -/
def hex16 (n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  let padded := List.replicate (16 - digits.length) '0' ++ digits
  "0x" ++ String.ofList padded

/-! ## Contract manifest, actions, and fingerprint -/

/-- One declared contract argument. -/
structure ContractArgSpec where
  name : String
  min : Int
  max : Int
  required : Bool
  deriving DecidableEq, Repr

/-- One declared contract action. -/
structure ContractActionSpec where
  id : Nat
  name : String
  label : String
  key : String
  args : List ContractArgSpec
  deriving DecidableEq, Repr

/-- The declared game shape. -/
structure Contract where
  game : String
  variant : String
  abi : Nat
  manifest : String
  actions : List ContractActionSpec
  roundsMin : Nat
  roundsMax : Nat
  roundsDefault : Nat
  deriving DecidableEq, Repr

/-- Rust `bool` display spelling. -/
def boolString : Bool → String
  | true => "true"
  | false => "false"

/-- Canonical action declaration line written by `Contract::fingerprint`. -/
def ContractActionSpec.declaration (action : ContractActionSpec) : String :=
  "action|" ++ toString action.id ++ "|" ++ action.name ++ "|" ++
    action.label ++ "|" ++ action.key ++ "\n"

/-- Canonical argument declaration line written by `Contract::fingerprint`. -/
def ContractArgSpec.declaration (actionName : String) (arg : ContractArgSpec) : String :=
  "arg|" ++ actionName ++ "|" ++ arg.name ++ "|" ++ toString arg.min ++ "|" ++
    toString arg.max ++ "|" ++ boolString arg.required ++ "\n"

/-- All argument declarations for one action. -/
def ContractActionSpec.argsDeclaration (action : ContractActionSpec) : String :=
  action.args.foldl
    (fun acc arg => acc ++ arg.declaration action.name)
    ""

/-- All action and argument declaration lines. -/
def Contract.actionsDeclaration (contract : Contract) : String :=
  contract.actions.foldl
    (fun acc action => acc ++ action.declaration ++ action.argsDeclaration)
    ""

/-- Exact UTF-8 input hashed by `Contract::fingerprint`. -/
def Contract.fingerprintInput (contract : Contract) : String :=
  contract.manifest ++ contract.actionsDeclaration

/-- FNV-1a 64 over the manifest plus all action and argument declarations. -/
def Contract.fingerprint (contract : Contract) : Nat :=
  fnv1a64String contract.fingerprintInput

/-- Canonical manifest text, matching `contract::MANIFEST` byte-for-byte. -/
def tttManifest : String :=
  String.intercalate "\n"
    [ "schema|contract|1"
    , "abi|2"
    , "game|lodolite-ttt"
    , "variant|best-of-n"
    , "version|2"
    , "seats|2"
    , "players|X,O"
    , "turn_mode|alternating"
    , "visibility|open"
    , "board|3x3"
    , "squares|0..8"
    , "rounds_min|1"
    , "rounds_max|10"
    , "rounds_default|3"
    , "opening|X_first_then_alternate"
    , "clinch|opponent_cannot_catch_up"
    , "draw|equal_wins_after_all_rounds"
    , "tiebreak|none"
    , "states|in_progress,x_wins,o_wins,draw"
    , "round_states|in_progress,x_wins,o_wins,draw"
    , "rejections|match_over,round_over,round_in_progress,out_of_range,occupied"
    , "actions|place,next_round,reset"
    , "state_hash|fnv1a64"
    ] ++ "\n"

/-- The declared actions, matching `contract::ACTIONS` in order. -/
def tttActions : List ContractActionSpec :=
  [ { id := 1
      name := "place"
      label := "Place the current mark"
      key := "0-8"
      args := [{ name := "square", min := 0, max := 8, required := true }] }
  , { id := 2
      name := "next_round"
      label := "Start the next round"
      key := "n"
      args := [] }
  , { id := 3
      name := "reset"
      label := "Start a new match"
      key := "r"
      args := [] }
  ]

/-- The `lodolite-ttt` contract. -/
def tttContract : Contract :=
  { game := "lodolite-ttt"
    variant := "best-of-n"
    abi := 2
    manifest := tttManifest
    actions := tttActions
    roundsMin := 1
    roundsMax := 10
    roundsDefault := 3 }

/-- Convenience: the contract fingerprint. -/
def contractFingerprint : Nat :=
  tttContract.fingerprint

/-- Trusted-by-`native_decide` golden check against the Rust test constant. -/
theorem contractFingerprint_golden :
    contractFingerprint = 0x3eaaab202591e6a5 := by
  native_decide

theorem contractFingerprint_hex :
    hex16 contractFingerprint = "0x3eaaab202591e6a5" := by
  rw [contractFingerprint_golden]
  rfl

theorem contractFingerprint_ne_zero :
    contractFingerprint ≠ 0 := by
  rw [contractFingerprint_golden]
  decide

/-! ## Round serialization and state hash -/

namespace Round

/-- Stable display glyph for a mark. -/
def markGlyph : Mark → Char
  | .X => 'X'
  | .O => 'O'

/-- Nine-character board serialization (`.`, `X`, `O`), row-major. -/
def boardString (r : Round) : String :=
  (List.finRange 9).foldl
    (fun acc i =>
      acc ++ match r.board i with
      | none => "."
      | some m => String.singleton (markGlyph m))
    ""

/-- Exact UTF-8 input hashed by `Round::state_hash`. -/
def stateHashInput (r : Round) : String :=
  "game|lodolite-ttt|round|1\n" ++
    r.boardString ++
    "|turn|" ++ (match r.turn with | .X => "X" | .O => "O") ++
    "|status|" ++ r.status.asString ++
    "|ply|" ++ toString r.ply ++ "\n"

/-- Deterministic FNV-1a 64 hash of the round state. -/
def stateHash (r : Round) : Nat :=
  fnv1a64String r.stateHashInput

theorem stateHash_eq_of_input_eq {r₁ r₂ : Round}
    (h : r₁.stateHashInput = r₂.stateHashInput) :
    r₁.stateHash = r₂.stateHash := by
  rw [stateHash, stateHash, h]

theorem stateHash_congr {r₁ r₂ : Round}
    (hboard : r₁.board = r₂.board) (hturn : r₁.turn = r₂.turn)
    (hstatus : r₁.status = r₂.status) (hply : r₁.ply = r₂.ply) :
    r₁.stateHash = r₂.stateHash := by
  rcases r₁ with ⟨b₁, t₁, s₁, p₁, w₁⟩
  rcases r₂ with ⟨b₂, t₂, s₂, p₂, w₂⟩
  simp only at hboard hturn hstatus hply
  subst hboard
  subst hturn
  subst hstatus
  subst hply
  rfl

/-- `winningLine` is redundant for hashing: it matches the board and status. -/
theorem stateHash_winningLine_irrel (r : Round) (l₁ l₂ : Option WinLine) :
    ({ r with winningLine := l₁ } : Round).stateHash =
      ({ r with winningLine := l₂ } : Round).stateHash := rfl

end Round

/-! ## Game serialization and state hash -/

namespace Game

/-- Canonical ten-slot result history, matching Rust's fixed `[Option; 10]`. -/
def resultSlots (g : Game) : List (Option RoundStatus) :=
  (g.results ++ List.replicate (10 - g.results.length) none).take 10

/-- Character mapping used by `Game::state_hash` for each result slot. -/
def resultSlotChar : Option RoundStatus → Char
  | none => '-'
  | some .inProgress => '?'
  | some .xWins => 'X'
  | some .oWins => 'O'
  | some .draw => 'D'

/-- Ten-character result history serialization. -/
def resultsString (g : Game) : String :=
  String.ofList ((g.resultSlots).map resultSlotChar)

/-- Exact UTF-8 input hashed by `Game::state_hash`. -/
def stateHashInput (g : Game) : String :=
  "game|lodolite-ttt|match|1|contract|" ++ hex16 contractFingerprint ++ "\n" ++
    "rounds|" ++ toString g.rounds ++
    "|status|" ++ g.status.asString ++
    "|played|" ++ toString g.completedRounds ++ "\n" ++
    g.resultsString ++
    "|round|" ++ hex16 g.round.stateHash ++ "\n"

/-- Deterministic FNV-1a 64 hash of the full match state. -/
def stateHash (g : Game) : Nat :=
  fnv1a64String g.stateHashInput

theorem resultSlots_eq_of_length_le {g : Game}
    (hlen : g.results.length ≤ 10) :
    g.resultSlots = g.results ++ List.replicate (10 - g.results.length) none := by
  unfold resultSlots
  have htake : (g.results ++ List.replicate (10 - g.results.length) none).length = 10 := by
    simp [List.length_append]
    omega
  rw [← htake]
  exact List.take_of_length_le (by simp)

theorem stateHash_eq_of_input_eq {g₁ g₂ : Game}
    (h : g₁.stateHashInput = g₂.stateHashInput) :
    g₁.stateHash = g₂.stateHash := by
  rw [stateHash, stateHash, h]

theorem stateHash_congr {g₁ g₂ : Game}
    (hrounds : g₁.rounds = g₂.rounds) (hround : g₁.round = g₂.round)
    (hresults : g₁.results = g₂.results) (hstatus : g₁.status = g₂.status) :
    g₁.stateHash = g₂.stateHash := by
  rcases g₁ with ⟨r₁, rd₁, res₁, s₁⟩
  rcases g₂ with ⟨r₂, rd₂, res₂, s₂⟩
  simp only at hrounds hround hresults hstatus
  subst hrounds
  subst hround
  subst hresults
  subst hstatus
  rfl

theorem stateHash_congr_round_hash {g₁ g₂ : Game}
    (hrounds : g₁.rounds = g₂.rounds)
    (hroundHash : g₁.round.stateHash = g₂.round.stateHash)
    (hresults : g₁.results = g₂.results)
    (hstatus : g₁.status = g₂.status) :
    g₁.stateHash = g₂.stateHash := by
  rcases g₁ with ⟨r₁, rd₁, res₁, s₁⟩
  rcases g₂ with ⟨r₂, rd₂, res₂, s₂⟩
  simp only at hrounds hroundHash hresults hstatus
  subst hrounds
  subst hresults
  subst hstatus
  unfold stateHash stateHashInput resultsString resultSlots completedRounds
  simp only [hroundHash]

theorem stateHash_roundWinningLine_irrel (g : Game) (l₁ l₂ : Option WinLine) :
    ({ g with round := { g.round with winningLine := l₁ } } : Game).stateHash =
      ({ g with round := { g.round with winningLine := l₂ } } : Game).stateHash := by
  exact stateHash_congr_round_hash rfl (Round.stateHash_winningLine_irrel g.round l₁ l₂) rfl rfl

end Game

/-! ## Finite concrete sensitivity witnesses -/

/-- A round after `X` plays the center square. -/
def roundAfterCenter : Round :=
  match Round.new.place 4 with
  | .ok r => r
  | .error _ => Round.new

theorem round_stateHash_turn_sensitive :
    Round.new.stateHash ≠ (Round.newWithFirst .O).stateHash := by
  native_decide

theorem round_stateHash_move_sensitive :
    Round.new.stateHash ≠ roundAfterCenter.stateHash := by
  native_decide

theorem game_stateHash_format_sensitive :
    (Game.fromRounds 1).stateHash ≠ (Game.fromRounds 2).stateHash := by
  native_decide

/-- A fresh best-of-3 match after one center placement. -/
def gameAfterCenter : Game :=
  match Game.new? 3 with
  | .ok g =>
    match g.apply (.place 4) with
    | .ok g' => g'
    | .error _ => g
  | .error _ => Game.fromRounds 3

theorem game_stateHash_move_sensitive :
    (Game.fromRounds 3).stateHash ≠ gameAfterCenter.stateHash := by
  native_decide

end LdltTtt
