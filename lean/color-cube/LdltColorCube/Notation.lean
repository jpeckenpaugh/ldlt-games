import LdltColorCube.Coords

/-!
# Allocation-free Singmaster formatting and parsing

Mirrors `crates/ldlt-color-cube/src/notation.rs`.  Formatting is all-or-nothing
and tokens are single-space separated with no trailing space.  Parsing is
uppercase-only, splits on ASCII whitespace, accepts at most 64 moves, and checks
capacity before token validity (so a 65th token is always `TooManyMoves`).
-/

namespace LdltColorCube

def MAX_PARSED_MOVES : Nat := 64

inductive NotationError
  | BufferTooSmall
  deriving DecidableEq, Repr, Inhabited

inductive ParseError
  | InvalidToken
  | TooManyMoves
  deriving DecidableEq, Repr, Inhabited

def notationErrorName : NotationError → String
  | .BufferTooSmall => "BufferTooSmall"

def parseErrorName : ParseError → String
  | .InvalidToken => "InvalidToken"
  | .TooManyMoves => "TooManyMoves"

/-- Characters formatted as a list, to support both execution and proofs. -/
def formatChars : List Move → List Char
  | [] => []
  | [m] => (Move.toSingmaster m).toList
  | m :: ms => (Move.toSingmaster m).toList ++ (' ' :: formatChars ms)

/-- Formats moves as single-space-separated Singmaster tokens. -/
def formatMoves (moves : List Move) : String :=
  String.ofList (formatChars moves)

def notationBytes (moves : List Move) : List UInt8 :=
  (formatChars moves).map (fun c => UInt8.ofNat c.toNat)

/-- Mirrors `write_singmaster`: all-or-nothing buffer write. -/
def writeSingmaster (moves : List Move) (out : List UInt8) :
    Except NotationError (Nat × List UInt8) :=
  let bytes := notationBytes moves
  if out.length < bytes.length then .error .BufferTooSmall
  else .ok (bytes.length, bytes ++ out.drop bytes.length)

def isAsciiWhitespace (c : Char) : Bool :=
  c == ' ' || c.toNat == 9 || c.toNat == 10 || c.toNat == 11 ||
  c.toNat == 12 || c.toNat == 13

def tokensGo : List Char → List Char → List String
  | [], acc =>
      if acc.isEmpty then [] else [String.ofList acc.reverse]
  | c :: cs, acc =>
      if isAsciiWhitespace c then
        if acc.isEmpty then tokensGo cs []
        else String.ofList acc.reverse :: tokensGo cs []
      else tokensGo cs (c :: acc)

def tokenize (s : String) : List String := tokensGo s.toList []

def parseToken : String → Option Move
  | "U" => some .U | "U2" => some .U2 | "U'" => some .Up
  | "R" => some .R | "R2" => some .R2 | "R'" => some .Rp
  | "F" => some .F | "F2" => some .F2 | "F'" => some .Fp
  | "D" => some .D | "D2" => some .D2 | "D'" => some .Dp
  | "L" => some .L | "L2" => some .L2 | "L'" => some .Lp
  | "B" => some .B | "B2" => some .B2 | "B'" => some .Bp
  | _ => none

def parseTokensGo : List String → Nat → List Move → Except ParseError (List Move)
  | [], _, acc => .ok acc.reverse
  | tok :: rest, count, acc =>
      if count == MAX_PARSED_MOVES then .error .TooManyMoves
      else
        match parseToken tok with
        | some mv => parseTokensGo rest (count + 1) (mv :: acc)
        | none => .error .InvalidToken

/-- Parses a whitespace-separated uppercase Singmaster move list. -/
def parseMoves (s : String) : Except ParseError (List Move) :=
  parseTokensGo (tokenize s) 0 []

/-! ## Basic lemmas -/

theorem parseToken_toSingmaster (m : Move) :
    parseToken (Move.toSingmaster m) = some m := by
  cases m <;> rfl

theorem moveName_no_whitespace (m : Move) :
    ∀ c ∈ (Move.toSingmaster m).toList, isAsciiWhitespace c = false := by
  cases m <;> decide

theorem tokensGo_nontoken : ∀ (l : List Char)
    (_hno : ∀ c ∈ l, isAsciiWhitespace c = false)
    (rest : List Char)
    (_hrest : rest = [] ∨ ∃ c cs, rest = c :: cs ∧ isAsciiWhitespace c = true)
    (acc : List Char) (_hacc : acc ≠ [] ∨ l ≠ []),
    tokensGo (l ++ rest) acc =
      String.ofList (acc.reverse ++ l) :: tokensGo rest [] := by
  intro l
  induction l with
  | nil =>
    intro hno rest hrest acc hacc
    rcases hrest with rfl | ⟨c, cs, rfl, hws⟩
    · rcases hacc with haccNonempty | hnil
      · cases acc with
        | nil => exact absurd rfl haccNonempty
        | cons a restAcc =>
          simp [tokensGo]
      · exact absurd rfl hnil
    · rcases hacc with haccNonempty | hnil
      · cases acc with
        | nil => exact absurd rfl haccNonempty
        | cons a restAcc =>
          simp [tokensGo, hws]
      · exact absurd rfl hnil
  | cons c cs ih =>
    intro hno rest hrest acc hacc
    have hc : isAsciiWhitespace c = false := hno c (by simp)
    simp only [List.cons_append, tokensGo, hc, Bool.false_eq_true, ite_false]
    have hcs : ∀ x ∈ cs, isAsciiWhitespace x = false := by
      intro x hx; exact hno x (by simp [hx])
    have hacc' : (c :: acc) ≠ [] ∨ cs ≠ [] := Or.inl (by simp)
    rw [ih hcs rest hrest (c :: acc) hacc']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem tokensGo_formatMoves (moves : List Move) :
    tokensGo (formatChars moves) [] = moves.map Move.toSingmaster := by
  induction moves with
  | nil => rfl
  | cons m ms ih =>
    cases ms with
    | nil =>
      simp only [formatChars, List.map_cons, List.map_nil]
      have hno := moveName_no_whitespace m
      have hrest : ([] : List Char) = [] ∨
          ∃ c cs, ([] : List Char) = c :: cs ∧ isAsciiWhitespace c = true := Or.inl rfl
      have hacc : ([] : List Char) ≠ [] ∨ (Move.toSingmaster m).toList ≠ [] :=
        Or.inr (by cases m <;> decide)
      have h := tokensGo_nontoken (Move.toSingmaster m).toList hno [] hrest [] hacc
      simpa [tokensGo, String.ofList_toList] using h
    | cons m2 ms2 =>
      have hfmt : formatChars (m :: m2 :: ms2) =
          (Move.toSingmaster m).toList ++
            (' ' :: formatChars (m2 :: ms2)) := by
        simp only [formatChars]
      rw [hfmt]
      have hno := moveName_no_whitespace m
      have hws : isAsciiWhitespace ' ' = true := by decide
      have hrest : (' ' :: formatChars (m2 :: ms2)) = [] ∨
          ∃ c cs, (' ' :: formatChars (m2 :: ms2)) = c :: cs ∧
            isAsciiWhitespace c = true :=
        Or.inr ⟨' ', formatChars (m2 :: ms2), rfl, hws⟩
      have hacc : ([] : List Char) ≠ [] ∨ (Move.toSingmaster m).toList ≠ [] :=
        Or.inr (by cases m <;> decide)
      have h := tokensGo_nontoken (Move.toSingmaster m).toList hno
        (' ' :: formatChars (m2 :: ms2)) hrest [] hacc
      rw [h]
      have hskip : tokensGo (' ' :: formatChars (m2 :: ms2)) [] =
          tokensGo (formatChars (m2 :: ms2)) [] := by
        simp [tokensGo, hws]
      rw [hskip, ih]
      simp only [List.map_cons]
      simp

theorem tokenize_formatMoves (moves : List Move) :
    tokenize (formatMoves moves) = moves.map Move.toSingmaster := by
  unfold tokenize formatMoves
  rw [String.toList_ofList]
  exact tokensGo_formatMoves moves

theorem parseMoves_formatMoves (moves : List Move) (hlen : moves.length ≤ MAX_PARSED_MOVES) :
    parseMoves (formatMoves moves) = .ok moves := by
  unfold parseMoves
  rw [tokenize_formatMoves]
  have hgo : ∀ (tokens : List Move) (count : Nat) (acc : List Move),
      tokens.length + count ≤ MAX_PARSED_MOVES →
      parseTokensGo (tokens.map Move.toSingmaster) count acc = .ok (acc.reverse ++ tokens) := by
    intro tokens
    induction tokens with
    | nil =>
      intro count acc _
      simp [parseTokensGo]
    | cons m ms ih =>
      intro count acc hlen'
      have hlt : count < MAX_PARSED_MOVES := by
        simp only [List.length_cons] at hlen'
        omega
      have hne : (count == MAX_PARSED_MOVES) = false := by
        have : count ≠ MAX_PARSED_MOVES := by omega
        simp [this]
      simp only [List.map_cons, parseTokensGo, hne, Bool.false_eq_true, ite_false,
        parseToken_toSingmaster]
      have hrec := ih (count + 1) (m :: acc) (by
        simp only [List.length_cons] at hlen'
        omega)
      rw [hrec]
      simp [List.reverse_cons, List.append_assoc]
  exact hgo moves 0 [] (by simpa using hlen)

theorem writeSingmaster_error_iff (moves : List Move) (out : List UInt8) :
    (writeSingmaster moves out = .error .BufferTooSmall ↔
      out.length < (notationBytes moves).length) := by
  unfold writeSingmaster
  dsimp only
  by_cases h : out.length < (notationBytes moves).length
  · simp [h]
  · simp [h]

theorem writeSingmaster_ok_prefix (moves : List Move) (out : List UInt8) (n : Nat) (buf : List UInt8)
    (h : writeSingmaster moves out = .ok (n, buf)) :
    n = (notationBytes moves).length ∧
      buf.take n = notationBytes moves ∧
      buf.drop n = out.drop n := by
  unfold writeSingmaster at h
  dsimp only at h
  by_cases hlt : out.length < (notationBytes moves).length
  · simp [hlt] at h
  · simp only [hlt, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hn, hbuf⟩
    subst hn
    subst hbuf
    exact ⟨rfl, by simp, by simp⟩

theorem formatMoves_injective {moves1 moves2 : List Move}
    (h1 : moves1.length ≤ MAX_PARSED_MOVES) (h2 : moves2.length ≤ MAX_PARSED_MOVES)
    (h : formatMoves moves1 = formatMoves moves2) : moves1 = moves2 := by
  have p1 := parseMoves_formatMoves moves1 h1
  have p2 := parseMoves_formatMoves moves2 h2
  rw [h] at p1
  have heq : Except.ok moves1 = Except.ok moves2 := p1.symm.trans p2
  exact Except.ok.inj heq

end LdltColorCube
