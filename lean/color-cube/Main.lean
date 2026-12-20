import Std
import LdltColorCube

/-!
# Rust/Lean conformance oracle for `ldlt-color-cube`

Emits a deterministic report covering move metadata and transitions, exhaustive
short move sequences, facelet/cubie round-trips and rejection fixtures, raw
validity checks, coordinate exhaustiveness, Singmaster notation/errors/buffer
behavior, seeded states, scrambles, observations, and canonical masks.

`rust_conformance/src/main.rs` emits the exact same report directly from the
Rust crate; `check_conformance.sh` diffs them byte for byte.
-/

open LdltColorCube

namespace ColorCubeConformance

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def natList (l : List Nat) : String :=
  String.intercalate "," (l.map toString)

def cubeKey (c : Cube) : String :=
  let cp := natList ((List.finRange 8).map (fun i => (c.cp i).val))
  let co := natList ((List.finRange 8).map (fun i => (c.co i).val))
  let ep := natList ((List.finRange 12).map (fun i => (c.ep i).val))
  let eo := natList ((List.finRange 12).map (fun i => (c.eo i).val))
  s!"cp={cp}|co={co}|ep={ep}|eo={eo}"

def faceletsStr (c : Cube) : String :=
  String.intercalate "" ((List.finRange 54).map (fun f => toString (facelets c f).val))

def fnvOffset : UInt64 := 0xcbf29ce484222325

def fnvStep (h : UInt64) (byte : UInt8) : UInt64 :=
  (h ^^^ UInt64.ofNat byte.toNat) * 0x100000001b3

def fnvString (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl fnvStep h

def fnvLine (h : UInt64) (s : String) : UInt64 :=
  fnvString (fnvString h s) "\n"

def fnvLines (lines : List String) : UInt64 :=
  lines.foldl fnvLine fnvOffset

def fnvFacelets (c : Cube) : UInt64 :=
  (List.finRange 54).foldl (fun h f => fnvStep h (UInt8.ofNat (facelets c f).val)) fnvOffset

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexU64 (x : UInt64) : String :=
  let rec go (n : Nat) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => go (n / 16) k (hexDigit (n % 16) :: acc)
  String.ofList (go x.toNat 16 [])

def hexByte (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

def hexBytes (bs : List UInt8) : String :=
  String.intercalate "" (bs.map hexByte)

def cubeSummary (c : Cube) : String :=
  s!"key={cubeKey c}|facelets={faceletsStr c}|fnv={hexU64 (fnvFacelets c)}|valid={boolStr (isValid c)}|solved={boolStr (isSolved c)}|twist={cornerTwist c}|flip={edgeFlip c}|slice={sliceCombination c}"

def cubeBrief (c : Cube) : String :=
  s!"key={cubeKey c}|fnv={hexU64 (fnvFacelets c)}|valid={boolStr (isValid c)}|solved={boolStr (isSolved c)}|twist={cornerTwist c}|flip={edgeFlip c}|slice={sliceCombination c}"

def movesToken (ms : List Move) : String :=
  if ms.isEmpty then "-" else formatMoves ms

def parseMovesOk (s : String) : List Move :=
  match parseMoves s with
  | .ok ms => ms
  | .error _ => []

def superflipSeq : List Move :=
  parseMovesOk "U R2 F B R B2 R U2 L B2 R U' D' R2 F R' L B2 U2 F2"

def checkerSeq : List Move :=
  parseMovesOk "U2 D2 R2 L2 F2 B2"

def repeatMoves (n : Nat) (ms : List Move) : List Move :=
  match n with
  | 0 => []
  | n + 1 => ms ++ repeatMoves n ms

def baseStates : List (String × Cube) :=
  [("solved", Cube.solved),
   ("seed0", fromSeed 0),
   ("seed42", fromSeed 42),
   ("seedmax", fromSeed 0xFFFFFFFFFFFFFFFF),
   ("seed_id", fromSeed 0x0123456789ABCDEF),
   ("scramble_7_25", (fromScramble 7 25).1),
   ("superflip", applyAll Cube.solved superflipSeq),
   ("checker", applyAll Cube.solved checkerSeq)]

def moveMetadataLines : List String :=
  Move.all.map (fun m =>
    s!"move idx={Move.index m} name={Move.toSingmaster m} face={(Move.face m).val} power={Move.power m} qt={Move.quarterTurns m} inv={Move.index (Move.inverse m)} invname={Move.toSingmaster (Move.inverse m)} from_index_ok={boolStr ((Move.fromIndex (Move.index m)) == some m)} inv_inv_ok={boolStr ((Move.inverse (Move.inverse m)) == m)}")

def transitionLines : List String :=
  baseStates.flatMap (fun (name, c) =>
    Move.all.map (fun m =>
      let next := apply c m
      let cancelOk := cubeKey (apply next (Move.inverse m)) == cubeKey c
      s!"apply base={name} move={Move.index m} name={Move.toSingmaster m} cancel={boolStr cancelOk} -> {cubeSummary next}"))

def seqsOfLen : Nat → List (List Move)
  | 0 => [[]]
  | n + 1 => Move.all.flatMap (fun m => (seqsOfLen n).map (fun s => m :: s))

def shortSequenceLines : List String :=
  let lens := [1, 2, 3]
  lens.flatMap (fun len =>
    (seqsOfLen len).map (fun seq =>
      s!"seq len={len} moves={movesToken seq} -> {cubeSummary (applyAll Cube.solved seq)}"))

def scriptedSequenceLines : List String :=
  let cases : List (String × List Move) :=
    [("superflip", superflipSeq),
     ("checker", checkerSeq),
     ("sexy6", repeatMoves 6 (parseMovesOk "R U R' U'")),
     ("sexy6_alt", repeatMoves 6 (parseMovesOk "U R U' R'")),
     ("inverse_pairs", Move.all.flatMap (fun m => [m, Move.inverse m])),
     ("all_moves", Move.all),
     ("double_all", Move.all ++ Move.all)]
  cases.map (fun (name, seq) =>
    s!"script name={name} moves={movesToken seq} -> {cubeSummary (applyAll Cube.solved seq)}")

def algebraicCheckLines : List String :=
  let base := (fromScramble 12345 20).1
  let cancelLines := Move.all.map (fun m =>
    let c1 := apply base m
    let c2 := apply c1 (Move.inverse m)
    s!"cancel idx={Move.index m} ok={boolStr (cubeKey c2 == cubeKey base)}")
  let order4Lines := Move.all.map (fun m =>
    let c4 := apply (apply (apply (apply base m) m) m) m
    s!"order4 idx={Move.index m} ok={boolStr (cubeKey c4 == cubeKey base)}")
  let pairs : List (Nat × Nat) := [(0, 3), (1, 4), (2, 5)]
  let commuteLines :=
    pairs.flatMap (fun (fa, fb) =>
      [0, 1, 2].flatMap (fun pa =>
        [0, 1, 2].map (fun pb =>
          let ma := moveFromIndex (fa * 3 + pa)
          let mb := moveFromIndex (fb * 3 + pb)
          let c1 := apply (apply base ma) mb
          let c2 := apply (apply base mb) ma
          s!"commute a={Move.index ma} b={Move.index mb} ok={boolStr (cubeKey c1 == cubeKey c2)}")))
  cancelLines ++ order4Lines ++ commuteLines

/-! ## Facelets and from_facelets fixtures -/

def faceletsList (c : Cube) : List Color :=
  (List.finRange 54).map (facelets c)

def faceletFunc (l : List Color) : Fin 54 → Color :=
  fun f => l.getD f.val 0

def fromFaceletsList (l : List Color) : Except CubeError Cube :=
  fromFacelets (faceletFunc l)

def faceletResultStr : Except CubeError Cube → String
  | .ok c => s!"ok:{cubeKey c}|valid={boolStr (isValid c)}"
  | .error e => s!"err:{cubeErrorName e}"

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: as, 0, v => v :: as
  | a :: as, n + 1, v => a :: listSet as n v

def swapListAt {α : Type} [Inhabited α] (l : List α) (i j : Nat) : List α :=
  let a := l.getD i default
  let b := l.getD j default
  listSet (listSet l i b) j a

def faceletFixtureLines : List String :=
  let solved := faceletsList Cube.solved
  let malformed := listSet solved 0 Color.D
  let center := swapListAt solved 4 31
  let dup := listSet (listSet solved 8 Color.L) 36 Color.U
  let missing := listSet (listSet solved 9 Color.F) 18 Color.R
  let twist := listSet (listSet solved 8 Color.R) 9 Color.U
  let flip := listSet (listSet solved 5 Color.R) 10 Color.U
  let parityCube :=
    let cp0 := (Cube.solved.cp 0)
    let cp1 := (Cube.solved.cp 1)
    { Cube.solved with cp := fun i =>
        if i.val = 0 then cp1 else if i.val = 1 then cp0 else Cube.solved.cp i }
  let parity := faceletsList parityCube
  let precedence1 := listSet (listSet solved 0 Color.D) 4 Color.D
  let precedence2 := swapListAt center 8 36
  let mirrored := swapListAt solved 9 20
  let cases : List (String × List Color) :=
    [("solved", solved),
     ("malformed", malformed),
     ("center", center),
     ("duplicate", dup),
     ("missing", missing),
     ("twist", twist),
     ("flip", flip),
     ("parity", parity),
     ("precedence_counts_before_center", precedence1),
     ("precedence_center_before_perm", precedence2),
     ("mirrored_corner", mirrored)]
  let main := cases.map (fun (name, fs) =>
    s!"facelet_case name={name} result={faceletResultStr (fromFaceletsList fs)}")
  let mirrorLine :=
    match fromFaceletsList mirrored with
    | .ok c => s!"mirror_reencode_equals_input={boolStr (faceletsList c == mirrored)}"
    | .error e => s!"mirror_error={cubeErrorName e}"
  let roundtrips := baseStates.map (fun (name, c) =>
    let fs := faceletsList c
    s!"facelet_roundtrip base={name} ok={boolStr (faceletResultStr (fromFaceletsList fs) == s!"ok:{cubeKey c}|valid={boolStr (isValid c)}")}")
  main ++ [mirrorLine] ++ roundtrips

/-! ## Validity fixtures -/

def updateCp (c : Cube) (i : Fin 8) (v : Fin 8) : Cube :=
  { c with cp := fun k => if k = i then v else c.cp k }
def updateCo (c : Cube) (i : Fin 8) (v : Fin 3) : Cube :=
  { c with co := fun k => if k = i then v else c.co k }
def updateEp (c : Cube) (i : Fin 12) (v : Fin 12) : Cube :=
  { c with ep := fun k => if k = i then v else c.ep k }
def updateEo (c : Cube) (i : Fin 12) (v : Fin 2) : Cube :=
  { c with eo := fun k => if k = i then v else c.eo k }

def boundedValidLines : List String :=
  let cpg := (Cube.solved.cp 1)
  let cp0 := (Cube.solved.cp 0)
  let cases : List (String × Cube) :=
    [("solved", Cube.solved),
     ("dup_cp", updateCp Cube.solved 0 cpg),
     ("dup_ep", updateEp Cube.solved 0 (Cube.solved.ep 1)),
     ("twist", updateCo Cube.solved 0 1),
     ("flip", updateEo Cube.solved 0 1),
     ("parity", updateCp (updateCp Cube.solved 0 cpg) 1 cp0)]
  cases.map (fun (name, c) => s!"bounded_valid name={name} valid={boolStr (isValid c)}")

def rawIsPerm (l : List Nat) (n : Nat) : Bool :=
  l.length == n && (List.range n).all (fun v => l.countP (fun x => x == v) == 1)

def rawIsValid (cp co ep eo : List Nat) : Bool :=
  cp.all (fun x => x < 8) && ep.all (fun x => x < 12) &&
  co.all (fun x => x < 3) && eo.all (fun x => x < 2) &&
  rawIsPerm cp 8 && rawIsPerm ep 12 &&
  (co.sum % 3 == 0) && (eo.sum % 2 == 0) &&
  (invCount cp % 2 == invCount ep % 2)

def rawValidLines : List String :=
  let cp := [0, 1, 2, 3, 4, 5, 6, 7]
  let co := [0, 0, 0, 0, 0, 0, 0, 0]
  let ep := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let eo := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let cases : List (String × List Nat × List Nat × List Nat × List Nat) :=
    [("solved", cp, co, ep, eo),
     ("cp_range", listSet cp 0 8, co, ep, eo),
     ("ep_range", cp, co, listSet ep 0 200, eo),
     ("co_range", cp, listSet co 0 3, ep, eo),
     ("eo_range", cp, co, ep, listSet eo 0 2),
     ("cosolved_range", listSet cp 0 255, co, ep, eo),
     ("dup_cp", listSet cp 1 0, co, ep, eo),
     ("dup_ep", cp, co, listSet ep 1 0, eo),
     ("twist", cp, listSet co 0 1, ep, eo),
     ("flip", cp, co, ep, listSet eo 0 1),
     ("parity", [1, 0, 2, 3, 4, 5, 6, 7], co, ep, eo)]
  cases.map (fun (name, a, b, c, d) =>
    s!"raw_valid name={name} valid={boolStr (rawIsValid a b c d)}")

/-! ## Coordinates -/

def coordBaseLines : List String :=
  baseStates.map (fun (name, c) =>
    let tw := cornerTwist c
    let fl := edgeFlip c
    let sl := sliceCombination c
    s!"coords base={name} twist={tw} twist_lt={boolStr (tw < N_TWIST)} flip={fl} flip_lt={boolStr (fl < N_FLIP)} slice={sl} set_twist_roundtrip={boolStr (cornerTwist (setCornerTwist c tw) == tw && cubeKey (setCornerTwist c tw) == cubeKey c)} set_flip_roundtrip={boolStr (edgeFlip (setEdgeFlip c fl) == fl && cubeKey (setEdgeFlip c fl) == cubeKey c)} set_slice_roundtrip={boolStr (sliceCombination (setSliceCombination c sl) == sl && cubeKey (setSliceCombination c sl) == cubeKey c)}")

def twistCoordLines : List String :=
  (List.range N_TWIST).map (fun v =>
    let c := setCornerTwist Cube.solved v
    let got := cornerTwist c
    s!"twist v={v} got={got} ok={boolStr (got == v)} valid={boolStr (isValid c)}")

def flipCoordLines : List String :=
  (List.range N_FLIP).map (fun v =>
    let c := setEdgeFlip Cube.solved v
    let got := edgeFlip c
    s!"flip v={v} got={got} ok={boolStr (got == v)} valid={boolStr (isValid c)}")

def sliceCoordLines : List String :=
  (List.range N_SLICE).map (fun v =>
    let c := setSliceCombination Cube.solved v
    let got := sliceCombination c
    s!"slice v={v} got={got} ok={boolStr (got == v)} valid={boolStr (isValid c)}")

def coordinateDigestLines : List String :=
  let t := twistCoordLines
  let f := flipCoordLines
  let s := sliceCoordLines
  [s!"coord_twist count={t.length} fnv={hexU64 (fnvLines t)}",
   s!"coord_flip count={f.length} fnv={hexU64 (fnvLines f)}",
   s!"coord_slice count={s.length} fnv={hexU64 (fnvLines s)}",
   s!"slice_solved_rank={sliceCombination Cube.solved}"]

/-! ## Notation -/

def notationSampleLists : List (List Move) :=
  [ [],
    [moveFromIndex 0],
    [moveFromIndex 0, moveFromIndex 1, moveFromIndex 2],
    Move.all,
    [moveFromIndex 4, moveFromIndex 8, moveFromIndex 9, moveFromIndex 13, moveFromIndex 17],
    repeatMoves 64 [moveFromIndex 0],
    repeatMoves 32 Move.all ]

def notationFormatLines : List String :=
  notationSampleLists.map (fun ms =>
    let text := formatMoves ms
    let parsed := parseMoves text
    let parsedOk := match parsed with | .ok ms2 => boolStr (ms2 == ms) | .error _ => "false"
    s!"notation_format moves={movesToken ms} text=\"{text}\" parse_ok={parsedOk}")

def notationBufferCases : List (String × List Move × Nat) :=
  let m3 := [moveFromIndex 0, moveFromIndex 1, moveFromIndex 2]
  [("empty_cap0", [], 0),
   ("three_cap0", m3, 0),
   ("three_cap6", m3, 6),
   ("three_cap7", m3, 7),
   ("three_cap10", m3, 10),
   ("all18_cap100", Move.all, 100)]

def notationBufferLines : List String :=
  notationBufferCases.map (fun (name, ms, cap) =>
    let out : List UInt8 := (List.range cap).map (fun _ => 0xAA)
    match writeSingmaster ms out with
    | .error e => s!"notation_buf name={name} cap={cap} result=err:{notationErrorName e} bytes={hexBytes out}"
    | .ok (n, buf) => s!"notation_buf name={name} cap={cap} result=ok len={n} bytes={hexBytes buf}")

def parseInputs : List String :=
  [ "U",
    "U2",
    "U'",
    "R U R' U'",
    "  R\tU'\nR2 \r ",
    "",
    "   \t\n ",
    "U U'",
    "u",
    "X",
    "U3",
    "U2'",
    "U''",
    "M",
    "U '",
    "R3",
    "U  R   F2",
    String.join (List.replicate 64 "U "),
    String.join (List.replicate 64 "U ") ++ "U",
    String.join (List.replicate 64 "U ") ++ "X",
    String.join (List.replicate 64 "U ") ++ " U",
    String.join (List.replicate 63 "U ") ++ "X",
    " R ",
    "R2\tL'",
    "R\u00a0U" ]

def parseResultString (s : String) : String :=
  match parseMoves s with
  | .ok ms => s!"ok:{movesToken ms}:len={ms.length}"
  | .error e => s!"err:{parseErrorName e}"

def notationParseLines : List String :=
  parseInputs.zipIdx.map (fun (s, i) =>
    let shown := String.intercalate "" (s.toList.map (fun c =>
      if c.toNat == 10 then "\\n" else if c.toNat == 9 then "\\t"
      else if c.toNat == 13 then "\\r" else if c.toNat == 160 then "\\u00a0"
      else String.singleton c))
    s!"notation_parse idx={i} input=\"{shown}\" result={parseResultString s}")

def notationRoundtripLines : List String :=
  (List.range 65).map (fun n =>
    let ms := (List.range n).map (fun i => moveFromIndex ((i * 7 + 3) % 18))
    let text := formatMoves ms
    let text2 := match parseMoves text with | .ok p => formatMoves p | .error _ => "ERR"
    s!"notation_roundtrip n={n} same={boolStr (text == text2)} len={text.toList.length}")

/-! ## Seeds, scrambles, observations, masks -/

def seedList : List UInt64 :=
  (List.range 64).map UInt64.ofNat ++
    [0x0123456789ABCDEF, 0xDEADBEEFCAFEBABE, 0xFFFFFFFFFFFFFFFF]

def seedLines : List String :=
  seedList.map (fun seed =>
    match fromSeedOpt seed with
    | some c => s!"seed seed={seed.toNat} some=true {cubeBrief c}"
    | none => s!"seed seed={seed.toNat} some=false")

def seedDigestLine : String :=
  let lines := (List.range 1000).map (fun s =>
    let c := fromSeed (UInt64.ofNat s)
    s!"{s}:{hexU64 (fnvFacelets c)}:{boolStr (isValid c)}:{boolStr (isSolved c)}")
  s!"seed_digest_1000 count={lines.length} fnv={hexU64 (fnvLines lines)}"

def seedDependenceLines : List String :=
  let pairs : List (UInt64 × UInt64) :=
    [(0, 1), (0, 42), (1, 2), (42, 0xFFFFFFFFFFFFFFFF)]
  pairs.map (fun (a, b) =>
    s!"seed_pair a={a.toNat} b={b.toNat} distinct={boolStr (cubeKey (fromSeed a) != cubeKey (fromSeed b))}")

def scrambleSeeds : List UInt64 :=
  (List.range 32).map UInt64.ofNat ++
    [0x0123456789ABCDEF, 0xFFFFFFFFFFFFFFFF]

def scrambleTurns : List Nat := [0, 1, 2, 5, 25, 30, 32, 33, 200, 255]

def canonicalPairs (ms : List Move) : Bool :=
  match ms with
  | [] => true
  | [_] => true
  | a :: (b :: rest) =>
      let mask := canonicalMask (some a)
      (mask.getD (Move.index b) 0 == 1) && canonicalPairs (b :: rest)

def scrambleLines : List String :=
  scrambleSeeds.flatMap (fun seed =>
    scrambleTurns.map (fun turns =>
      let (cube, ms) := fromScramble seed turns
      let expectedLen := Nat.min turns MAX_SCRAMBLE_LEN
      let replay := applyAll Cube.solved ms
      s!"scramble seed={seed.toNat} turns={turns} len={ms.length} len_ok={boolStr (ms.length == expectedLen)} moves={movesToken ms} replay={boolStr (cubeKey replay == cubeKey cube)} canonical={boolStr (canonicalPairs ms)} solved_status={boolStr (isSolved cube)} {cubeBrief cube}"))

def scrambleDigestLine : String :=
  let seeds := List.range 128
  let turns := [0, 1, 25, 32, 255]
  let lines := seeds.flatMap (fun s =>
    turns.map (fun t =>
      let (cube, ms) := fromScramble (UInt64.ofNat s) t
      s!"{s}:{t}:{ms.length}:{hexU64 (fnvFacelets cube)}:{boolStr (isValid cube)}:{boolStr (isSolved cube)}:{movesToken ms}"))
  s!"scramble_digest count={lines.length} fnv={hexU64 (fnvLines lines)}"

def obsString (c : Cube) : String :=
  String.intercalate "" ((List.finRange 324).map (fun i => if observationAt c i == 1 then "1" else "0"))

def observationLines : List String :=
  let baseLines := baseStates.map (fun (name, c) =>
    let obs := obsString c
    s!"obs base={name} len={obs.toList.length} ones={obs.toList.countP (fun ch => ch == '1')} bits={obs}")
  let maskLines :=
    let allOnes := String.intercalate "" (actionMask.map toString)
    let canon :=
      (none :: Move.all.map some).zipIdx.map (fun (last, i) =>
        let bits := String.intercalate "" (canonicalMask last |>.map toString)
        s!"cmask idx={i} last={match last with | none => "none" | some m => toString (Move.index m)} bits={bits}")
    s!"action_mask bits={allOnes}" :: canon
  let obsDigest :=
    let lines := (List.range 100).map (fun s => obsString (fromSeed (UInt64.ofNat s)))
    s!"obs_digest_100 count={lines.length} fnv={hexU64 (fnvLines lines)}"
  baseLines ++ maskLines ++ [obsDigest]

def headerLines : List String :=
  [ "color_cube_conformance v1" ]

def reportBodyLines : List String :=
  headerLines ++
  [ "section moves" ] ++ moveMetadataLines ++
  [ "section transitions" ] ++ transitionLines ++
  [ "section short_sequences" ] ++ shortSequenceLines ++
  [ "section scripted_sequences" ] ++ scriptedSequenceLines ++
  [ "section algebraic" ] ++ algebraicCheckLines ++
  [ "section facelets" ] ++ faceletFixtureLines ++
  [ "section validity" ] ++ boundedValidLines ++ rawValidLines ++
  [ "section coordinates" ] ++ coordBaseLines ++ coordinateDigestLines ++
  [ "section notation" ] ++ notationFormatLines ++ notationBufferLines ++
    notationParseLines ++ notationRoundtripLines ++
  [ "section seeds" ] ++ seedLines ++ [seedDigestLine] ++ seedDependenceLines ++
  [ "section scrambles" ] ++ scrambleLines ++ [scrambleDigestLine] ++
  [ "section observation" ] ++ observationLines

def reportLines : List String :=
  reportBodyLines ++ [ s!"report_lines={reportBodyLines.length + 1}" ]

def reportString : String :=
  String.intercalate "\n" reportLines ++ "\n"

end ColorCubeConformance

def main : IO Unit := do
  IO.print ColorCubeConformance.reportString
