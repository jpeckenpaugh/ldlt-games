# Spades rules

`ldlt-spades` implements four-player partnership Spades with seats `0..=3`
clockwise. Seats `0` and `2` are team `0`; seats `1` and `3` are team `1`.
Partners are `0 <-> 2` and `1 <-> 3`.

## Deal and dealer rotation

A hand uses a standard 52-card deck. Each seat receives 13 cards, sorted in
canonical card order (`Clubs`, `Diamonds`, `Hearts`, `Spades`, then `Two`
through `Ace`) inside `Hand`.

`shuffled_permutation(seed)` starts from `Deck::standard()`, shuffles it in
place with `Deck::shuffle` and `SplitMix64::new(seed)`, and returns the deck
order. Card `i` is dealt to seat `i % 4` for `i` in `0..52`.

The initial dealer is `Config::dealer` (default seat `0`). Each call to
`Game::start_next_hand` or `Game::start_next_hand_with_permutation` advances
the dealer clockwise to `dealer.next()`. `Game::deal_with_permutation` redeals
the current hand without rotating the dealer.

## Bidding

Bidding is a single round of four bids in turn order starting left of the
dealer (`dealer.next()`, then clockwise). The active seat must choose
`Action::Bid(n)` with `n` in `0..=13`. A bid of `0` is a nil bid. If
`Config::nil_bids_enabled` is `false`, `0` is rejected with
`IllegalMove::NilBidsDisabled` and legal bids are `1..=13`.

After all four seats have bid, each partnership's total is the sum of its two
bids (a nil bid contributes `0`). The higher total becomes the contract team;
the contract bid is that higher total.

If both partnership totals are equal, the tie goes to the team whose running
partnership total first reached the tied final total during the bidding
sequence. Equivalently, compare each tied team's last positive bid position in
bidding order; a team with a total of zero uses its first seat's position.
If both teams bid zero, the team of the seat left of the dealer wins the tie.
This makes ties deterministic and independent of table orientation.

## Play

Play begins with the seat left of the dealer leading the first trick. Spades
are permanent trump.

- A player must follow the led suit if their hand contains any card of that
  suit.
- A player void in the led suit may play any card, including a spade.
- A player may not lead a spade until spades are broken. Spades become broken
  as soon as any spade is played (led, followed, or discarded) and remain
  broken for the rest of the hand. A player whose hand contains only spades
  may lead a spade while spades are unbroken.
- There are no first-trick point restrictions.
- A trick is won by the highest spade if any spade was played; otherwise it is
  won by the highest card of the led suit. Off-suit non-spade cards can never
  win. The trick winner leads the next trick.

The hand ends after 13 tricks.

## Scoring

Scoring is applied to both teams after the thirteenth trick. Nil bidders are
scored separately from the regular partnership contract:

- A nil bidder who takes zero tricks scores `+100` for their team; a nil
  bidder who takes one or more tricks scores `-100`.
- A nil bidder's tricks never count toward the team's regular contract,
  overtricks, or bags.
- For the regular contract, a team's bid is the sum of its non-nil bids and
  its eligible tricks are the tricks won by its non-nil bidders.
  - If eligible tricks are at least the bid: `+10 * bid` plus one bag per
    overtrick.
  - If eligible tricks are below the bid: `-10 * bid` (set), with no bags
    gained.
- Bags accumulate for each team across hands. Every ten bags deducts `100`
  points and removes ten bags from that team's bag count. For example, 11
  bags after a hand produces a `-100` penalty and leaves 1 bag.
- A ten-for-two-hundred bonus (bidding 10 tricks) is out of scope.

If both players on a team bid nil, that team's regular bid is zero and its
eligible tricks are zero, so the regular contract scores zero and only the two
nil bids are scored.

## Match end

The default winning score is `500` (`Config::winning_score`). A match is over
when at least one team has a score greater than or equal to the winning score
after a hand is scored. If only one team reaches the threshold, that team
wins. If both teams reach it on the same hand, the higher score wins; if their
scores are equal, the match ends in a draw (`MatchResult::Tie`). A drawn match
is over and `start_next_hand` returns `IllegalMove::MatchOver`.

## Determinism and views

All randomness is derived from the hand seed passed to `Game::new` or
`start_next_hand`, or supplied through the explicit permutation and deck entry
points. State is fixed in capacity; no heap allocation is used by the library.

`Game::masked_view(seat)` exposes the viewer's own hand, public table state,
public histories, and the viewer's legal moves. Other hands appear only as
counts. The seed, deck order, and hidden cards are not present in the view.

`Game::state_hash()` is FNV-1a 64 over the complete canonical state. The
encoding is documented on the method and covered by golden tests.
