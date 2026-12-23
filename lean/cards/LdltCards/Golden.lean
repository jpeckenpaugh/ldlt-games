import LdltCards.Deck

/-!
# Deterministic shuffle golden vectors and permutation preservation

Each golden theorem kernel-checks (via `decide`, with a raised recursion depth
for the 52-element list literal) the full Fisher–Yates output index list and
the final SplitMix64 state for a documented seed.  All structural shuffle
properties (permutation, length, nodup, validity) are proved separately in
`LdltCards.Deck`/`LdltCards.Rng`.
-/

namespace LdltCards

/-- Runs a seeded shuffle, returning shuffled card indices and final RNG state. -/
def shuffleRun (cards : List Card) (seed : UInt64) : List Nat × Nat :=
  let result := Deck.shuffleCards cards (SplitMix64.new seed)
  (result.1.map Card.index, result.2.state.toNat)

set_option maxRecDepth 200000

theorem standardSeed0_golden :
    shuffleRun Deck.standardCards (0 : UInt64) =
      (      [46, 36, 8, 40, 14, 24, 44, 9, 15, 0, 10, 6, 34, 7, 50, 38, 30, 1, 28, 4, 26, 5, 42, 22,
      17, 33, 20, 13, 37, 48, 11, 23, 41, 16, 27, 21, 2, 25, 39, 45, 47, 19, 49, 31, 51, 3, 32,
      43, 18, 29, 12, 35],
       0x850D3FF45BD6B82F) := by
  decide

theorem standardSeed0_indices :
    (shuffleRun Deck.standardCards (0 : UInt64)).1 =
            [46, 36, 8, 40, 14, 24, 44, 9, 15, 0, 10, 6, 34, 7, 50, 38, 30, 1, 28, 4, 26, 5, 42, 22,
      17, 33, 20, 13, 37, 48, 11, 23, 41, 16, 27, 21, 2, 25, 39, 45, 47, 19, 49, 31, 51, 3, 32,
      43, 18, 29, 12, 35] :=
  congrArg Prod.fst standardSeed0_golden

theorem standardSeed0_state :
    (shuffleRun Deck.standardCards (0 : UInt64)).2 = 0x850D3FF45BD6B82F :=
  congrArg Prod.snd standardSeed0_golden

theorem standardSeed0_length :
    (shuffleRun Deck.standardCards (0 : UInt64)).1.length = 52 := by
  rw [standardSeed0_indices]
  decide

theorem standardSeed1_golden :
    shuffleRun Deck.standardCards (1 : UInt64) =
      (      [19, 8, 16, 33, 20, 43, 23, 18, 47, 10, 17, 25, 2, 14, 36, 30, 32, 29, 1, 13, 44, 12, 38,
      35, 48, 49, 22, 46, 11, 42, 5, 6, 39, 4, 26, 51, 31, 50, 37, 24, 21, 15, 41, 0, 3, 27, 7,
      9, 28, 40, 34, 45],
       0x850D3FF45BD6B830) := by
  decide

theorem standardSeed1_indices :
    (shuffleRun Deck.standardCards (1 : UInt64)).1 =
            [19, 8, 16, 33, 20, 43, 23, 18, 47, 10, 17, 25, 2, 14, 36, 30, 32, 29, 1, 13, 44, 12, 38,
      35, 48, 49, 22, 46, 11, 42, 5, 6, 39, 4, 26, 51, 31, 50, 37, 24, 21, 15, 41, 0, 3, 27, 7,
      9, 28, 40, 34, 45] :=
  congrArg Prod.fst standardSeed1_golden

theorem standardSeed1_state :
    (shuffleRun Deck.standardCards (1 : UInt64)).2 = 0x850D3FF45BD6B830 :=
  congrArg Prod.snd standardSeed1_golden

theorem standardSeed1_length :
    (shuffleRun Deck.standardCards (1 : UInt64)).1.length = 52 := by
  rw [standardSeed1_indices]
  decide

theorem standardSeed42_golden :
    shuffleRun Deck.standardCards (42 : UInt64) =
      (      [6, 28, 12, 39, 40, 0, 26, 25, 22, 4, 46, 36, 27, 42, 31, 17, 14, 43, 18, 13, 19, 1, 33,
      7, 16, 32, 51, 48, 29, 15, 35, 49, 3, 44, 45, 41, 20, 24, 47, 38, 30, 5, 50, 21, 23, 11,
      2, 34, 37, 8, 10, 9],
       0x850D3FF45BD6B859) := by
  decide

theorem standardSeed42_indices :
    (shuffleRun Deck.standardCards (42 : UInt64)).1 =
            [6, 28, 12, 39, 40, 0, 26, 25, 22, 4, 46, 36, 27, 42, 31, 17, 14, 43, 18, 13, 19, 1, 33,
      7, 16, 32, 51, 48, 29, 15, 35, 49, 3, 44, 45, 41, 20, 24, 47, 38, 30, 5, 50, 21, 23, 11,
      2, 34, 37, 8, 10, 9] :=
  congrArg Prod.fst standardSeed42_golden

theorem standardSeed42_state :
    (shuffleRun Deck.standardCards (42 : UInt64)).2 = 0x850D3FF45BD6B859 :=
  congrArg Prod.snd standardSeed42_golden

theorem standardSeed42_length :
    (shuffleRun Deck.standardCards (42 : UInt64)).1.length = 52 := by
  rw [standardSeed42_indices]
  decide

theorem euchreSeed0_golden :
    shuffleRun Deck.euchreCards (0 : UInt64) =
      (      [37, 9, 22, 25, 48, 7, 20, 46, 23, 50, 49, 36, 34, 35, 38, 10, 24, 12, 33, 51, 11, 8, 47,
      21],
       0x36FBEFAA6FB125E3) := by
  decide

theorem euchreSeed0_indices :
    (shuffleRun Deck.euchreCards (0 : UInt64)).1 =
            [37, 9, 22, 25, 48, 7, 20, 46, 23, 50, 49, 36, 34, 35, 38, 10, 24, 12, 33, 51, 11, 8, 47,
      21] :=
  congrArg Prod.fst euchreSeed0_golden

theorem euchreSeed0_state :
    (shuffleRun Deck.euchreCards (0 : UInt64)).2 = 0x36FBEFAA6FB125E3 :=
  congrArg Prod.snd euchreSeed0_golden

theorem euchreSeed0_length :
    (shuffleRun Deck.euchreCards (0 : UInt64)).1.length = 24 := by
  rw [euchreSeed0_indices]
  decide

theorem euchreSeed42_golden :
    shuffleRun Deck.euchreCards (42 : UInt64) =
      (      [48, 22, 38, 7, 21, 46, 37, 51, 25, 20, 11, 33, 49, 36, 35, 12, 47, 8, 10, 24, 23, 50, 9,
      34],
       0x36FBEFAA6FB1260D) := by
  decide

theorem euchreSeed42_indices :
    (shuffleRun Deck.euchreCards (42 : UInt64)).1 =
            [48, 22, 38, 7, 21, 46, 37, 51, 25, 20, 11, 33, 49, 36, 35, 12, 47, 8, 10, 24, 23, 50, 9,
      34] :=
  congrArg Prod.fst euchreSeed42_golden

theorem euchreSeed42_state :
    (shuffleRun Deck.euchreCards (42 : UInt64)).2 = 0x36FBEFAA6FB1260D :=
  congrArg Prod.snd euchreSeed42_golden

theorem euchreSeed42_length :
    (shuffleRun Deck.euchreCards (42 : UInt64)).1.length = 24 := by
  rw [euchreSeed42_indices]
  decide

theorem customSeed7_golden :
    shuffleRun [Card.new .ace .spades, Card.new .two .clubs, Card.new .seven .diamonds, Card.new .king .hearts, Card.new .ten .diamonds, Card.new .nine .spades] (7 : UInt64) =
      (      [0, 46, 51, 18, 21, 37],
       0x1715609F7C746C70) := by
  decide

theorem customSeed7_indices :
    (shuffleRun [Card.new .ace .spades, Card.new .two .clubs, Card.new .seven .diamonds, Card.new .king .hearts, Card.new .ten .diamonds, Card.new .nine .spades] (7 : UInt64)).1 =
            [0, 46, 51, 18, 21, 37] :=
  congrArg Prod.fst customSeed7_golden

theorem customSeed7_state :
    (shuffleRun [Card.new .ace .spades, Card.new .two .clubs, Card.new .seven .diamonds, Card.new .king .hearts, Card.new .ten .diamonds, Card.new .nine .spades] (7 : UInt64)).2 = 0x1715609F7C746C70 :=
  congrArg Prod.snd customSeed7_golden

theorem customSeed7_length :
    (shuffleRun [Card.new .ace .spades, Card.new .two .clubs, Card.new .seven .diamonds, Card.new .king .hearts, Card.new .ten .diamonds, Card.new .nine .spades] (7 : UInt64)).1.length = 6 := by
  rw [customSeed7_indices]
  decide

theorem standardSeed0_first8 :
    (shuffleRun Deck.standardCards (0 : UInt64)).1.take 8 =
      [46, 36, 8, 40, 14, 24, 44, 9] := by
  rw [standardSeed0_indices]
  decide

theorem standardSeed0_last8 :
    (shuffleRun Deck.standardCards (0 : UInt64)).1.drop 44 =
      [51, 3, 32, 43, 18, 29, 12, 35] := by
  rw [standardSeed0_indices]
  decide

theorem standardSeed42_first8 :
    (shuffleRun Deck.standardCards (42 : UInt64)).1.take 8 =
      [6, 28, 12, 39, 40, 0, 26, 25] := by
  rw [standardSeed42_indices]
  decide

theorem standardSeed42_last8 :
    (shuffleRun Deck.standardCards (42 : UInt64)).1.drop 44 =
      [23, 11, 2, 34, 37, 8, 10, 9] := by
  rw [standardSeed42_indices]
  decide

theorem euchreSeed42_first8 :
    (shuffleRun Deck.euchreCards (42 : UInt64)).1.take 8 =
      [48, 22, 38, 7, 21, 46, 37, 51] := by
  rw [euchreSeed42_indices]
  decide

theorem euchreSeed42_last8 :
    (shuffleRun Deck.euchreCards (42 : UInt64)).1.drop 16 =
      [47, 8, 10, 24, 23, 50, 9, 34] := by
  rw [euchreSeed42_indices]
  decide

theorem shuffleRun_deterministic (cards : List Card) (seed : UInt64) :
    shuffleRun cards seed = shuffleRun cards seed := rfl

theorem standardSeed0_state_documented :
    (shuffleRun Deck.standardCards (0 : UInt64)).2 = 0x850D3FF45BD6B82F :=
  standardSeed0_state

end LdltCards
