import LdltSolitaire.Types

/-!
# Klondike rule engine

This module mirrors `check_action`, `check_move`, `check_tableau_place`,
`check_foundation_place`, `apply`, and `legal_actions` from
`crates/ldlt-solitaire/src/lib.rs`, including the exact rejection order and
deterministic legal-action enumeration order.
-/

namespace LdltSolitaire

/-- A descending alternating build relation: `above` can sit on `below`. -/
def descAlt (below above : Card) : Bool :=
  (Card.color below != Card.color above) &&
    (Card.buildRank below == Card.buildRank above + 1)

/-- All adjacent pairs of a card list form descending alternating runs. -/
def runValidCards : List Card → Bool
  | [] => true
  | [_] => true
  | below :: above :: rest =>
      descAlt below above && runValidCards (above :: rest)

def runValidSlots (slots : List TableauCard) : Bool :=
  runValidCards (slots.map TableauCard.card)

/-- Offset of the first face-down slot in a list, starting at `offset`. -/
def findFaceDown (offset : Nat) : List TableauCard → Option Nat
  | [] => none
  | slot :: rest =>
      if slot.faceUp then findFaceDown (offset + 1) rest else some offset

/-- Check that `card` may be placed on tableau column `destination`. -/
def checkTableauPlace (g : Game) (destination : Nat) (card : Card) :
    Except Reject Unit :=
  if destination >= 7 then
    .error (.invalidTableauColumn destination)
  else
    let column := g.tableauAt destination
    match column.getLast? with
    | none =>
        if Card.buildRank card == 12 then .ok () else
          .error (.emptyTableauNeedsKing card)
    | some top =>
        if !top.faceUp then
          .error (.faceDownCard destination (column.length - 1))
        else if descAlt top.card card then
          .ok ()
        else
          .error (.tableauBuildMismatch card top.card)

/-- Check that `card` may be placed on the foundation for `suit`. -/
def checkFoundationPlace (g : Game) (card : Card) (suit : Suit) :
    Except Reject Unit :=
  if card.suit != suit then
    .error (.foundationSuitMismatch card suit)
  else
    let pile := g.foundationAt suit
    match pile.getLast? with
    | none =>
        if Card.buildRank card == 0 then .ok () else
          .error (.foundationNotNext card none)
    | some top =>
        if Card.buildRank card == Card.buildRank top + 1 then .ok () else
          .error (.foundationNotNext card (some top))

/-- The body of `check_move` after the generic count/source/destination and
bounds checks. -/
def checkMoveBody (g : Game) (src dst : PileRef) (count : Nat) :
    Except Reject Unit :=
  match src with
  | .stock => .error (.invalidSource .stock)
  | .waste =>
      match g.waste.getLast? with
      | none => .error (.sourceEmpty .waste)
      | some card =>
          match dst with
          | .tableau destination => checkTableauPlace g destination card
          | .foundation suit => checkFoundationPlace g card suit
          | .stock | .waste => .error (.invalidDestination dst)
  | .foundation suit =>
      let pile := g.foundationAt suit
      match pile.getLast? with
      | none => .error (.sourceEmpty (.foundation suit))
      | some card =>
          match dst with
          | .tableau destination => checkTableauPlace g destination card
          | _ => .error (.invalidDestination dst)
  | .tableau column =>
      let source := g.tableauAt column
      let len := source.length
      if len == 0 then
        .error (.sourceEmpty (.tableau column))
      else if count > len then
        .error (.notEnoughCards (.tableau column) count len)
      else
        let start := len - count
        let topRun := source.drop start
        match findFaceDown start topRun with
        | some index => .error (.faceDownCard column index)
        | none =>
            if !runValidSlots topRun then
              .error (.runNotDescendingAlternating column)
            else
              match topRun with
              | [] => .error (.invalidCount count)
              | lead :: _ =>
                  match dst with
                  | .tableau destination => checkTableauPlace g destination lead.card
                  | .foundation suit =>
                      if count != 1 then .error (.invalidCount count)
                      else checkFoundationPlace g lead.card suit
                  | .stock | .waste => .error (.invalidDestination dst)

/-- Validate a move action in the same order as `Game::check_move`. -/
def checkMove (g : Game) (src dst : PileRef) (count : Nat) : Except Reject Unit :=
  if count == 0 then
    .error (.invalidCount count)
  else
    match src with
    | .stock => .error (.invalidSource src)
    | _ =>
        match dst with
        | .stock => .error (.invalidDestination dst)
        | .waste => .error (.invalidDestination dst)
        | _ =>
            if src == dst then
              .error (.invalidDestination dst)
            else
              let badFrom : Option Nat :=
                match src with
                | .tableau column => if column >= 7 then some column else none
                | _ => none
              match badFrom with
              | some column => .error (.invalidTableauColumn column)
              | none =>
                  let badTo : Option Nat :=
                    match dst with
                    | .tableau column => if column >= 7 then some column else none
                    | _ => none
                  match badTo with
                  | some column => .error (.invalidTableauColumn column)
                  | none =>
                      let multiAllowed :=
                        match src, dst with
                        | .tableau _, .tableau _ => true
                        | _, _ => false
                      if count != 1 && !multiAllowed then
                        .error (.invalidCount count)
                      else
                        checkMoveBody g src dst count

/-- Validate an action, including the game-over gate and exact check order. -/
def checkAction (g : Game) (action : Action) : Except Reject Unit :=
  if g.isWon then
    .error .gameOver
  else
    match action with
    | .draw =>
        if g.stock.length == 0 then .error .stockEmpty else .ok ()
    | .recycle =>
        if g.stock.length != 0 then
          .error .stockNotEmpty
        else if g.waste.length == 0 then
          .error .wasteEmpty
        else
          .ok ()
    | .move src dst count => checkMove g src dst count

/-- One draw step: move stock top to waste top, if the stock is non-empty. -/
def drawOnce (stock waste : List Card) : List Card × List Card :=
  match stock.getLast? with
  | none => (stock, waste)
  | some card => (stock.dropLast, waste ++ [card])

/-- Repeated draw loop matching the Rust `for _ in 0..wanted` loop. -/
def drawLoop : Nat → List Card → List Card → Nat →
    Nat × List Card × List Card
  | 0, stock, waste, drawn => (drawn, stock, waste)
  | fuel + 1, stock, waste, drawn =>
      match stock.getLast? with
      | none => (drawn, stock, waste)
      | some card =>
          drawLoop fuel stock.dropLast (waste ++ [card]) (drawn + 1)

def drawMany (wanted : Nat) (stock waste : List Card) :
    Nat × List Card × List Card :=
  drawLoop wanted stock waste 0

/-- Flip the last slot of a column face-up if it is face-down. -/
def flipLastFaceUp (column : List TableauCard) : List TableauCard × Option Card :=
  match column.getLast? with
  | none => (column, none)
  | some slot =>
      if slot.faceUp then (column, none) else
        (column.dropLast ++ [{ slot with faceUp := true }], some slot.card)

/-- Remove the moved cards from the source pile. -/
def takeFrom (g : Game) (src : PileRef) (count : Nat) :
    Game × List Card × Option Card :=
  match src with
  | .stock => (g, [], none)
  | .waste =>
      match g.waste.getLast? with
      | none => (g, [], none)
      | some card => ({ g with waste := g.waste.dropLast }, [card], none)
  | .foundation suit =>
      let pile := g.foundationAt suit
      match pile.getLast? with
      | none => (g, [], none)
      | some card =>
          ({ g with foundations := setFoundation g.foundations suit.index pile.dropLast },
            [card], none)
  | .tableau column =>
      let source := g.tableauAt column
      let start := source.length - count
      let movedSlots := source.drop start
      let movedCards := movedSlots.map TableauCard.card
      let remaining := source.take start
      let flipped := flipLastFaceUp remaining
      let g1 := { g with tableau := setColumn g.tableau column flipped.1 }
      (g1, movedCards, flipped.2)

/-- Append moved cards to the destination pile. -/
def placeTo (g : Game) (dst : PileRef) (moved : List Card) : Game :=
  match dst with
  | .tableau column =>
      let destination := g.tableauAt column
      let slots := moved.map (fun card => ({ card := card, faceUp := true } : TableauCard))
      { g with tableau := setColumn g.tableau column (destination ++ slots) }
  | .foundation suit =>
      let pile := g.foundationAt suit
      match moved with
      | card :: _ =>
          { g with foundations := setFoundation g.foundations suit.index (pile ++ [card]) }
      | [] => g
  | .stock | .waste => g

/-- Apply an action after validation, returning the event and next state. -/
def applyUnchecked (g : Game) (action : Action) : Event × Game :=
  match action with
  | .draw =>
      let result := drawMany g.config.drawMode.count g.stock g.waste
      (.drew result.1, { g with stock := result.2.1, waste := result.2.2 })
  | .recycle =>
      let count := g.waste.length
      (.recycled count, { g with stock := g.waste.reverse, waste := [] })
  | .move src dst count =>
      let taken := takeFrom g src count
      let placed := placeTo taken.1 dst taken.2.1
      (.moved src dst count taken.2.2, placed)

/-- Public transition function. Rejections return no state at all. -/
def apply (g : Game) (action : Action) : Except Reject (Event × Game) :=
  match checkAction g action with
  | .error reject => .error reject
  | .ok () =>
      let result := applyUnchecked g action
      .ok (result.1, result.2)

/-- Transition function that also returns the unchanged state on rejection. -/
def applyWithState (g : Game) (action : Action) : Game × Except Reject Event :=
  match checkAction g action with
  | .error reject => (g, .error reject)
  | .ok () =>
      let result := applyUnchecked g action
      (result.2, .ok result.1)

/-- Append `action` if it passes `checkAction`. -/
def addIfLegal (g : Game) (acc : List Action) (action : Action) : List Action :=
  match checkAction g action with
  | .ok () => acc ++ [action]
  | .error _ => acc

/-- Legal actions in the exact deterministic order of `Game::legal_actions`. -/
def legalActions (g : Game) : List Action :=
  if g.isWon then [] else
    let acc0 :=
      if g.stock.length > 0 then addIfLegal g [] .draw
      else if g.waste.length > 0 then addIfLegal g [] .recycle
      else []
    let acc1 := (List.range 7).foldl (fun acc column =>
      let cards := g.tableauAt column
      if cards.isEmpty then acc else
        let accFoundation := Suit.all.foldl (fun acc suit =>
          addIfLegal g acc (.move (.tableau column) (.foundation suit) 1)) acc
        (List.range cards.length).foldl (fun acc k =>
          let count := k + 1
          (List.range 7).foldl (fun acc destination =>
            if destination == column then acc else
              addIfLegal g acc (.move (.tableau column) (.tableau destination) count))
            acc) accFoundation) acc0
    let acc2 :=
      if g.waste.length > 0 then
        let accWasteTableau := (List.range 7).foldl (fun acc destination =>
          addIfLegal g acc (.move .waste (.tableau destination) 1)) acc1
        Suit.all.foldl (fun acc suit =>
          addIfLegal g acc (.move .waste (.foundation suit) 1)) accWasteTableau
      else acc1
    Suit.all.foldl (fun acc suit =>
      match g.foundationTop suit with
      | none => acc
      | some _ =>
          (List.range 7).foldl (fun acc destination =>
            addIfLegal g acc (.move (.foundation suit) (.tableau destination) 1)) acc)
      acc2

end LdltSolitaire
