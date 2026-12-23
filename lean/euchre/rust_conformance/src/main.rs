//! Rust/Lean differential conformance oracle for `ldlt-euchre`.
//!
//! Emits the canonical report compared byte-for-byte with `Main.lean`.

use ldlt_cards::{Card, Deck, Rank, Suit};
use ldlt_euchre::{
    effective_suit, is_left_bower, is_right_bower, non_trump_strength, shuffled_permutation,
    trick_strength, trump_strength, Action, BidAction, Config, DealError, Event, Game, HandResult,
    IllegalMove, MaskedView, ScoredHand, Seat, Team, TrickPlay,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn rank_of_char(c: char) -> Rank {
    match c {
        '2' => Rank::Two,
        '3' => Rank::Three,
        '4' => Rank::Four,
        '5' => Rank::Five,
        '6' => Rank::Six,
        '7' => Rank::Seven,
        '8' => Rank::Eight,
        '9' => Rank::Nine,
        'T' => Rank::Ten,
        'J' => Rank::Jack,
        'Q' => Rank::Queen,
        'K' => Rank::King,
        'A' => Rank::Ace,
        _ => Rank::Nine,
    }
}

fn suit_of_char(c: char) -> Suit {
    match c {
        'C' => Suit::Clubs,
        'D' => Suit::Diamonds,
        'H' => Suit::Hearts,
        'S' => Suit::Spades,
        _ => Suit::Clubs,
    }
}

fn card(name: &str) -> Card {
    let mut chars = name.chars();
    let r = chars.next().unwrap_or('9');
    let s = chars.next().unwrap_or('C');
    Card::new(rank_of_char(r), suit_of_char(s))
}

fn suit_label(s: Suit) -> &'static str {
    match s {
        Suit::Clubs => "C",
        Suit::Diamonds => "D",
        Suit::Hearts => "H",
        Suit::Spades => "S",
    }
}

fn card_label(c: Card) -> String {
    format!("{c}")
}

fn hands_permutation(hands: &[[Card; 5]; 4], up: Card, buried: [Card; 3]) -> [Card; 24] {
    let mut p = [Card::new(Rank::Nine, Suit::Clubs); 24];
    for (seat, hand) in hands.iter().enumerate() {
        for (round, &c) in hand.iter().enumerate() {
            p[round * 4 + seat] = c;
        }
    }
    p[20] = up;
    p[21] = buried[0];
    p[22] = buried[1];
    p[23] = buried[2];
    p
}

fn config(win: u16, stick: bool, seed: u64, dealer: Seat) -> Config {
    Config {
        winning_score: win,
        stick_the_dealer: stick,
        seed,
        dealer,
    }
}

fn canonical_permutation() -> [Card; 24] {
    let mut p = [Card::new(Rank::Nine, Suit::Clubs); 24];
    p.copy_from_slice(Deck::euchre().cards());
    p
}

fn game_from_perm(cfg: Config, p: [Card; 24]) -> Game {
    Game::new_with_permutation(cfg, p).unwrap_or_else(|_| Game::new(cfg))
}

fn list_cards_key(cs: &[Card]) -> String {
    if cs.is_empty() {
        "-".to_string()
    } else {
        cs.iter()
            .map(|c| card_label(*c))
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn action_key(a: Action) -> String {
    match a {
        Action::Pass => "pass".to_string(),
        Action::OrderUp => "order_up".to_string(),
        Action::CallTrump(s) => format!("call:{}", suit_label(s)),
        Action::Discard(c) => format!("discard:{}", card_label(c)),
        Action::PlayCard(c) => format!("play:{}", card_label(c)),
    }
}

fn list_actions_key(as_: &[Action]) -> String {
    if as_.is_empty() {
        "-".to_string()
    } else {
        as_.iter()
            .map(|a| action_key(*a))
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn bid_action_key(a: BidAction) -> String {
    match a {
        BidAction::Pass => "pass".to_string(),
        BidAction::OrderUp { trump, dealer } => {
            format!("order_up:{}:{}", suit_label(trump), dealer.index())
        }
        BidAction::CallTrump { trump } => format!("call_trump:{}", suit_label(trump)),
    }
}

fn bid_key(r: &ldlt_euchre::BidRecord) -> String {
    format!(
        "{}:{}:{}",
        r.player.index(),
        r.round,
        bid_action_key(r.action)
    )
}

fn list_bids_key(bs: &[ldlt_euchre::BidRecord]) -> String {
    if bs.is_empty() {
        "-".to_string()
    } else {
        bs.iter().map(bid_key).collect::<Vec<_>>().join(";")
    }
}

fn trick_play_key(p: &TrickPlay) -> String {
    format!("{}:{}", p.player.index(), card_label(p.card))
}

fn list_current_trick_key(ps: &[TrickPlay]) -> String {
    if ps.is_empty() {
        "-".to_string()
    } else {
        ps.iter().map(trick_play_key).collect::<Vec<_>>().join(";")
    }
}

fn trick_record_key(r: &ldlt_euchre::TrickRecord) -> String {
    let plays = r
        .plays
        .iter()
        .map(trick_play_key)
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "{}>{}/{}:{}",
        r.leader.index(),
        r.winner.index(),
        suit_label(r.led_suit),
        plays
    )
}

fn list_trick_history_key(rs: &[ldlt_euchre::TrickRecord]) -> String {
    if rs.is_empty() {
        "-".to_string()
    } else {
        rs.iter()
            .map(trick_record_key)
            .collect::<Vec<_>>()
            .join(";")
    }
}

fn opt_seat_key(s: Option<Seat>) -> String {
    match s {
        None => "-".to_string(),
        Some(seat) => seat.index().to_string(),
    }
}

fn opt_card_key(c: Option<Card>) -> String {
    match c {
        None => "-".to_string(),
        Some(card) => card_label(card),
    }
}

fn opt_suit_key(s: Option<Suit>) -> String {
    match s {
        None => "-".to_string(),
        Some(suit) => suit_label(suit).to_string(),
    }
}

fn opt_team_key(t: Option<Team>) -> String {
    match t {
        None => "-".to_string(),
        Some(team) => team.index().to_string(),
    }
}

fn hand_result_key(h: HandResult) -> String {
    match h {
        HandResult::PassedOut => "passed_out".to_string(),
        HandResult::Scored(s) => {
            let ScoredHand {
                winner_team,
                maker_team,
                maker_tricks,
                defender_tricks,
                points,
                euchred,
                march,
                game_over,
            } = s;
            format!(
                "scored:wt={},mt={},m={},d={},p={},e={},ma={},go={}",
                winner_team.index(),
                maker_team.index(),
                maker_tricks,
                defender_tricks,
                points,
                bool_str(euchred),
                bool_str(march),
                bool_str(game_over)
            )
        }
    }
}

fn opt_hand_result_key(r: Option<HandResult>) -> String {
    match r {
        None => "-".to_string(),
        Some(result) => hand_result_key(result),
    }
}

fn scores_key(g: &Game) -> String {
    let s = g.scores();
    format!("{}:{}", s[0], s[1])
}

fn tricks_key(g: &Game) -> String {
    let t = g.tricks_won();
    format!("{}:{}", t[0], t[1])
}

fn hands_key(g: &Game) -> String {
    g.hands()
        .iter()
        .map(|h| list_cards_key(h.as_slice()))
        .collect::<Vec<_>>()
        .join("/")
}

fn state_key(g: &Game) -> String {
    let cfg = g.config();
    format!(
        "phase={}|dealer={}|leader={}|player={}|round={}|upcard={}|trump={}|maker={}|ordered={}|scores={}|tricks={}|hands={}|buried={}|bidding={}|trick={}|history={}|result={}|winning={}|over={}|seed={}|hand_number={}|config={}:{}:{}:{}|hash={:016x}",
        g.phase().as_str(),
        g.dealer().index(),
        opt_seat_key(g.leader()),
        opt_seat_key(g.current_player()),
        g.calling_round(),
        opt_card_key(g.upcard()),
        opt_suit_key(g.trump()),
        opt_seat_key(g.maker()),
        opt_seat_key(g.ordered_up_by()),
        scores_key(g),
        tricks_key(g),
        hands_key(g),
        list_cards_key(g.buried()),
        list_bids_key(g.bidding_history().as_slice()),
        list_current_trick_key(g.current_trick().as_slice()),
        list_trick_history_key(g.trick_history().as_slice()),
        opt_hand_result_key(g.hand_result()),
        opt_team_key(g.winning_team()),
        bool_str(g.is_match_over()),
        g.seed(),
        g.hand_number(),
        cfg.winning_score,
        bool_str(cfg.stick_the_dealer),
        cfg.seed,
        cfg.dealer.index(),
        g.state_hash()
    )
}

fn event_key(e: &Event) -> String {
    format!(
        "actor={}|action={}|before={}|after={}|trick={}|result={}|over={}",
        e.actor.index(),
        action_key(e.action),
        e.phase_before.as_str(),
        e.phase_after.as_str(),
        opt_seat_key(e.trick_winner),
        opt_hand_result_key(e.hand_result),
        bool_str(e.match_over)
    )
}

fn illegal_key(e: IllegalMove) -> String {
    match e {
        IllegalMove::MatchOver => "match_over".to_string(),
        IllegalMove::HandComplete => "hand_complete".to_string(),
        IllegalMove::NoCurrentPlayer { phase } => {
            format!("no_current_player:{}", phase.as_str())
        }
        IllegalMove::NotYourTurn { expected, actual } => format!(
            "not_your_turn:expected={},actual={}",
            expected.index(),
            actual.index()
        ),
        IllegalMove::ActionNotAllowed { phase, action } => format!(
            "action_not_allowed:{}:{}",
            phase.as_str(),
            action_key(action)
        ),
        IllegalMove::DealerMustCall { seat } => {
            format!("dealer_must_call:seat={}", seat.index())
        }
        IllegalMove::CannotCallUpcardSuit { suit } => {
            format!("cannot_call_upcard_suit:{}", suit_label(suit))
        }
        IllegalMove::CardNotInHand { seat, card } => format!(
            "card_not_in_hand:seat={},card={}",
            seat.index(),
            card_label(card)
        ),
        IllegalMove::MustFollowSuit { card, led_suit } => format!(
            "must_follow_suit:card={},led={}",
            card_label(card),
            suit_label(led_suit)
        ),
        IllegalMove::NoUpcard => "no_upcard".to_string(),
        IllegalMove::NoTrump => "no_trump".to_string(),
        IllegalMove::NoMaker => "no_maker".to_string(),
    }
}

fn deal_key(e: DealError) -> String {
    match e {
        DealError::InvalidCard(c) => format!("invalid_card:{}", card_label(c)),
        DealError::DuplicateCard(c) => format!("duplicate_card:{}", card_label(c)),
        DealError::MatchOver => "match_over".to_string(),
    }
}

fn start_line(name: &str, g: &Game) -> String {
    format!(
        "start scenario={} legal={} state={}",
        name,
        list_actions_key(g.legal_moves().as_slice()),
        state_key(g)
    )
}

fn run_apply(name: &str, start_step: usize, g: &mut Game, actions: &[Action]) -> Vec<String> {
    let mut out = Vec::new();
    for (offset, a) in actions.iter().enumerate() {
        let step = start_step + offset;
        let legal = list_actions_key(g.legal_moves().as_slice());
        let before = g.state_hash();
        match g.apply(*a) {
            Ok(ev) => {
                out.push(format!(
                    "step scenario={} n={} action={} legal={} ok=true event={} state={}",
                    name,
                    step,
                    action_key(*a),
                    legal,
                    event_key(&ev),
                    state_key(g)
                ));
            }
            Err(e) => {
                let after = g.state_hash();
                out.push(format!(
                    "step scenario={} n={} action={} legal={} ok=false err={} unchanged={} before={:016x} after={:016x}",
                    name,
                    step,
                    action_key(*a),
                    legal,
                    illegal_key(e),
                    bool_str(before == after),
                    before,
                    after
                ));
            }
        }
    }
    out
}

fn apply_as_line(name: &str, step: usize, g: &mut Game, actor: Seat, a: Action) -> Vec<String> {
    let before = g.state_hash();
    match g.apply_as(actor, a) {
        Ok(ev) => {
            let after = g.state_hash();
            vec![format!(
                "apply_as scenario={} n={} actor={} action={} ok=true event={} unchanged={} before={:016x} after={:016x} state={}",
                name,
                step,
                actor.index(),
                action_key(a),
                event_key(&ev),
                bool_str(before == after),
                before,
                after,
                state_key(g)
            )]
        }
        Err(e) => {
            let after = g.state_hash();
            vec![format!(
                "apply_as scenario={} n={} actor={} action={} ok=false err={} unchanged={} before={:016x} after={:016x} state={}",
                name,
                step,
                actor.index(),
                action_key(a),
                illegal_key(e),
                bool_str(before == after),
                before,
                after,
                state_key(g)
            )]
        }
    }
}

fn deal_reject_line(name: &str, g: &mut Game, p: [Card; 24]) -> Vec<String> {
    let before = g.state_hash();
    match g.deal_with_permutation(p) {
        Ok(()) => {
            let after = g.state_hash();
            vec![format!(
                "deal_reject scenario={} ok=true unchanged={} before={:016x} after={:016x} state={}",
                name,
                bool_str(before == after),
                before,
                after,
                state_key(g)
            )]
        }
        Err(e) => {
            let after = g.state_hash();
            vec![format!(
                "deal_reject scenario={} ok=false err={} unchanged={} before={:016x} after={:016x} state={}",
                name,
                deal_key(e),
                bool_str(before == after),
                before,
                after,
                state_key(g)
            )]
        }
    }
}

fn march_hands() -> [[Card; 5]; 4] {
    [
        [card("9C"), card("TC"), card("QC"), card("KC"), card("AC")],
        [card("JS"), card("JC"), card("AS"), card("KS"), card("QS")],
        [card("9D"), card("TD"), card("JD"), card("QD"), card("KD")],
        [card("9H"), card("TH"), card("JH"), card("QH"), card("KH")],
    ]
}

fn march_perm() -> [Card; 24] {
    hands_permutation(
        &march_hands(),
        card("9S"),
        [card("AD"), card("AH"), card("TS")],
    )
}

fn card_actions(names: &[&str]) -> Vec<Action> {
    names.iter().map(|n| Action::PlayCard(card(n))).collect()
}

fn march_script() -> Vec<Action> {
    card_actions(&[
        "JS", "9D", "9H", "9S", "JC", "TD", "TH", "TC", "QS", "JD", "JH", "QC", "KS", "QD", "QH",
        "KC", "AS", "KD", "KH", "AC",
    ])
}

fn normal_hands() -> [[Card; 5]; 4] {
    [
        [card("KD"), card("KH"), card("QC"), card("KS"), card("JD")],
        [card("AD"), card("AH"), card("9C"), card("QS"), card("TH")],
        [card("9D"), card("9H"), card("AC"), card("AS"), card("KC")],
        [card("QD"), card("QH"), card("TC"), card("9S"), card("JS")],
    ]
}

fn normal_perm() -> [Card; 24] {
    hands_permutation(
        &normal_hands(),
        card("TS"),
        [card("JC"), card("TD"), card("JH")],
    )
}

fn normal_script() -> Vec<Action> {
    card_actions(&[
        "AD", "9D", "QD", "KD", "AH", "9H", "QH", "KH", "9C", "AC", "TC", "QC", "AS", "9S", "KS",
        "QS", "KC", "JS", "JD", "TH",
    ])
}

fn euchred_hands() -> [[Card; 5]; 4] {
    [
        [card("JS"), card("JC"), card("AS"), card("KS"), card("QS")],
        [card("9C"), card("TC"), card("QC"), card("9D"), card("TD")],
        [card("TS"), card("JD"), card("QD"), card("KC"), card("AC")],
        [card("9H"), card("TH"), card("JH"), card("QH"), card("KH")],
    ]
}

fn euchred_perm() -> [Card; 24] {
    hands_permutation(
        &euchred_hands(),
        card("9S"),
        [card("KD"), card("AD"), card("AH")],
    )
}

fn euchred_script() -> Vec<Action> {
    card_actions(&[
        "9C", "KC", "9H", "JC", "JS", "TC", "TS", "TH", "AS", "QC", "JD", "JH", "KS", "9D", "QD",
        "QH", "9S", "TD", "AC", "KH",
    ])
}

fn bower_hands() -> [[Card; 5]; 4] {
    [
        [card("JC"), card("AC"), card("TD"), card("QD"), card("JS")],
        [card("KD"), card("9S"), card("TS"), card("QS"), card("KS")],
        [card("9C"), card("JH"), card("TC"), card("QC"), card("KC")],
        [card("9H"), card("TH"), card("QH"), card("KH"), card("AH")],
    ]
}

fn bower_perm() -> [Card; 24] {
    hands_permutation(
        &bower_hands(),
        card("9D"),
        [card("JD"), card("AD"), card("AS")],
    )
}

fn perm_index_key(p: &[Card; 24]) -> String {
    p.iter()
        .map(|c| c.index().to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn opt_nat_key(n: Option<u8>) -> String {
    match n {
        None => "-".to_string(),
        Some(v) => v.to_string(),
    }
}

fn rule_lines() -> Vec<String> {
    let mut out = Vec::new();
    let ranks = [
        Rank::Nine,
        Rank::Ten,
        Rank::Jack,
        Rank::Queen,
        Rank::King,
        Rank::Ace,
    ];
    for suit in Suit::ALL {
        for rank in ranks {
            let c = Card::new(rank, suit);
            for trump in Suit::ALL {
                for led in Suit::ALL {
                    let eff = effective_suit(c, Some(trump));
                    let key = trick_strength(c, led, trump);
                    out.push(format!(
                        "rules card={} trump={} led={} eff={} eff_none={} right={} left={} ts={} nts={} key={},{}",
                        card_label(c),
                        suit_label(trump),
                        suit_label(led),
                        suit_label(eff),
                        suit_label(effective_suit(c, None)),
                        bool_str(is_right_bower(c, trump)),
                        bool_str(is_left_bower(c, trump)),
                        opt_nat_key(trump_strength(c, trump)),
                        opt_nat_key(non_trump_strength(c)),
                        key.0,
                        key.1
                    ));
                }
            }
        }
    }
    out
}

fn view_public_cards(v: &MaskedView) -> Vec<Card> {
    let mut out = Vec::new();
    if let Some(c) = v.upcard {
        out.push(c);
    }
    out.extend(v.viewer_hand.iter().copied());
    out.extend(v.current_trick.iter().map(|p| p.card));
    for record in v.trick_history.iter() {
        for play in record.plays {
            out.push(play.card);
        }
    }
    for action in v.legal_moves.iter() {
        match *action {
            Action::Discard(c) | Action::PlayCard(c) => out.push(c),
            _ => {}
        }
    }
    out
}

fn masked_redacted(g: &Game, viewer: Seat) -> bool {
    let v = g.masked_view(viewer);
    let visible = view_public_cards(&v);
    let mut hidden = Vec::new();
    for seat in Seat::ALL {
        if seat != viewer {
            hidden.extend_from_slice(g.hand(seat).as_slice());
        }
    }
    hidden.extend_from_slice(g.buried());
    let no_hidden_exposed = hidden
        .iter()
        .all(|h| Some(*h) == g.upcard() || !visible.iter().any(|c| c == h));
    let counts_ok = Seat::ALL
        .iter()
        .all(|&s| v.hand_count(s) as usize == g.hand(s).len());
    let viewer_ok = v.viewer_hand.as_slice() == g.hand(viewer).as_slice();
    let buried_ok = v.buried_count as usize == g.buried().len();
    let legal_ok = v.legal_moves == g.legal_moves_for(viewer);
    no_hidden_exposed && counts_ok && viewer_ok && buried_ok && legal_ok
}

fn view_line(scenario: &str, g: &Game, viewer: Seat) -> String {
    let v = g.masked_view(viewer);
    let counts = Seat::ALL
        .iter()
        .map(|&s| v.hand_count(s).to_string())
        .collect::<Vec<_>>()
        .join(",");
    let scores = format!("{}:{}", v.scores[0], v.scores[1]);
    let tricks = format!("{}:{}", v.tricks_won[0], v.tricks_won[1]);
    format!(
        "view scenario={} viewer={} team={} partner={} phase={} dealer={} leader={} player={} round={} hand_number={} win_score={} stick={} scores={} tricks={} upcard={} trump={} maker={} ordered={} counts={} viewer_hand={} buried_count={} legal={} bidding={} trick={} history={} result={} winning={} over={} redacted={} no_seed=true",
        scenario,
        viewer.index(),
        v.viewer_team.index(),
        v.partner.index(),
        v.phase.as_str(),
        v.dealer.index(),
        opt_seat_key(v.leader),
        opt_seat_key(v.current_player),
        v.calling_round,
        v.hand_number,
        v.winning_score,
        bool_str(v.stick_the_dealer),
        scores,
        tricks,
        opt_card_key(v.upcard),
        opt_suit_key(v.trump),
        opt_seat_key(v.maker),
        opt_seat_key(v.ordered_up_by),
        counts,
        list_cards_key(v.viewer_hand.as_slice()),
        v.buried_count,
        list_actions_key(v.legal_moves.as_slice()),
        list_bids_key(v.bidding_history.as_slice()),
        list_current_trick_key(v.current_trick.as_slice()),
        list_trick_history_key(v.trick_history.as_slice()),
        opt_hand_result_key(v.hand_result),
        opt_team_key(v.winning_team),
        bool_str(v.is_match_over),
        bool_str(masked_redacted(g, viewer))
    )
}

fn view_lines(scenario: &str, g: &Game) -> Vec<String> {
    Seat::ALL
        .iter()
        .map(|&v| view_line(scenario, g, v))
        .collect()
}

fn golden_lines() -> Vec<String> {
    let explicit_cfg = config(10, true, 0x1234, Seat::Zero);
    let explicit_game = game_from_perm(explicit_cfg, canonical_permutation());
    let seeded42 = Game::new(Config::new(42));
    let explicit42 = game_from_perm(Config::new(42), shuffled_permutation(42));
    let deck = Deck::euchre();
    let deck_indices = deck
        .cards()
        .iter()
        .map(|c| c.index().to_string())
        .collect::<Vec<_>>()
        .join(",");
    vec![
        format!(
            "golden explicit_canonical_hash={:016x}",
            explicit_game.state_hash()
        ),
        format!("golden seeded_42_hash={:016x}", seeded42.state_hash()),
        format!(
            "golden explicit_equals_seeded_42={}",
            bool_str(explicit42.state_hash() == seeded42.state_hash())
        ),
        format!("deck length={} indices={}", deck.len(), deck_indices),
    ]
}

fn permutation_lines() -> Vec<String> {
    [0u64, 1, 7, 42, 99, 1234, 3735928559]
        .iter()
        .map(|&seed| {
            let p = shuffled_permutation(seed);
            format!("perm seed={} indices={}", seed, perm_index_key(&p))
        })
        .collect()
}

fn default_game_lines() -> Vec<String> {
    [0u64, 1, 7, 42, 99, 1234, 3735928559]
        .iter()
        .map(|&seed| {
            let g = Game::new(Config::new(seed));
            format!("game name=seed_{} state={}", seed, state_key(&g))
        })
        .collect()
}

fn bidding_order_up_lines() -> Vec<String> {
    let cfg = config(10, true, 0, Seat::Zero);
    let mut g = game_from_perm(cfg, march_perm());
    let mut out = vec![
        start_line("bidding_order_up", &g),
        format!(
            "hash_guard scenario=bidding_order_up initial={:016x}",
            g.state_hash()
        ),
    ];
    out.extend(apply_as_line(
        "bidding_order_up",
        0,
        &mut g,
        Seat::Two,
        Action::Pass,
    ));
    out.extend(run_apply(
        "bidding_order_up",
        1,
        &mut g,
        &[Action::CallTrump(Suit::Clubs)],
    ));
    out.extend(run_apply(
        "bidding_order_up",
        2,
        &mut g,
        &[Action::Discard(card("9C"))],
    ));
    out.extend(run_apply(
        "bidding_order_up",
        3,
        &mut g,
        &[Action::PlayCard(card("9C"))],
    ));
    out.extend(run_apply("bidding_order_up", 4, &mut g, &[Action::OrderUp]));
    out.extend(apply_as_line(
        "bidding_order_up",
        5,
        &mut g,
        Seat::Zero,
        Action::Discard(card("AD")),
    ));
    out.extend(apply_as_line(
        "bidding_order_up",
        6,
        &mut g,
        Seat::One,
        Action::Discard(card("9C")),
    ));
    out.extend(run_apply("bidding_order_up", 7, &mut g, &[Action::Pass]));
    out.extend(run_apply(
        "bidding_order_up",
        8,
        &mut g,
        &[Action::PlayCard(card("9C"))],
    ));
    out.extend(apply_as_line(
        "bidding_order_up",
        9,
        &mut g,
        Seat::One,
        Action::Discard(card("9C")),
    ));
    out.extend(run_apply(
        "bidding_order_up",
        10,
        &mut g,
        &[Action::Discard(card("9C"))],
    ));
    out
}

fn bidding_order_up_other_lines() -> Vec<String> {
    let mut g = game_from_perm(config(10, true, 0, Seat::Zero), march_perm());
    let mut out = vec![start_line("bidding_order_up_other", &g)];
    out.extend(run_apply(
        "bidding_order_up_other",
        1,
        &mut g,
        &[Action::Pass, Action::OrderUp, Action::Discard(card("9S"))],
    ));
    out
}

fn bidding_call_trump_lines() -> Vec<String> {
    let mut g = game_from_perm(config(10, true, 0, Seat::Zero), march_perm());
    let mut out = vec![start_line("bidding_call_trump", &g)];
    out.extend(run_apply(
        "bidding_call_trump",
        1,
        &mut g,
        &[Action::Pass, Action::Pass, Action::Pass, Action::Pass],
    ));
    out.extend(apply_as_line(
        "bidding_call_trump",
        5,
        &mut g,
        Seat::One,
        Action::OrderUp,
    ));
    out.extend(run_apply(
        "bidding_call_trump",
        6,
        &mut g,
        &[Action::Pass, Action::Pass, Action::Pass],
    ));
    out.push(format!(
        "hash_guard scenario=bidding_call_trump forced_hash={:016x}",
        g.state_hash()
    ));
    out.extend(apply_as_line(
        "bidding_call_trump",
        9,
        &mut g,
        Seat::Zero,
        Action::Pass,
    ));
    out.extend(apply_as_line(
        "bidding_call_trump",
        10,
        &mut g,
        Seat::Zero,
        Action::CallTrump(Suit::Spades),
    ));
    out.extend(run_apply(
        "bidding_call_trump",
        11,
        &mut g,
        &[Action::CallTrump(Suit::Clubs)],
    ));
    out
}

fn bidding_passed_out_lines() -> Vec<String> {
    let mut g = game_from_perm(config(10, false, 0, Seat::Zero), march_perm());
    let mut out = vec![start_line("bidding_passed_out", &g)];
    out.extend(run_apply(
        "bidding_passed_out",
        1,
        &mut g,
        &[Action::Pass, Action::Pass, Action::Pass, Action::Pass],
    ));
    out.extend(run_apply("bidding_passed_out", 5, &mut g, &[Action::Pass]));
    out.extend(apply_as_line(
        "bidding_passed_out",
        6,
        &mut g,
        Seat::Zero,
        Action::Pass,
    ));
    out.extend(run_apply(
        "bidding_passed_out",
        7,
        &mut g,
        &[Action::Pass, Action::Pass, Action::Pass, Action::Pass],
    ));
    out.extend(run_apply("bidding_passed_out", 11, &mut g, &[Action::Pass]));
    match g.start_next_hand(99) {
        Ok(()) => out.push(format!(
            "next_hand scenario=bidding_passed_out kind=seeded ok=true state={}",
            state_key(&g)
        )),
        Err(e) => out.push(format!(
            "next_hand scenario=bidding_passed_out kind=seeded ok=false err={}",
            illegal_key(e)
        )),
    }
    out
}

fn bower_follow_suit_lines() -> Vec<String> {
    let mut g = game_from_perm(config(10, true, 0, Seat::Zero), bower_perm());
    let mut out = vec![start_line("bower_follow_suit", &g)];
    out.extend(run_apply(
        "bower_follow_suit",
        1,
        &mut g,
        &[Action::OrderUp],
    ));
    out.extend(run_apply(
        "bower_follow_suit",
        2,
        &mut g,
        &[Action::Discard(card("JC"))],
    ));
    out.extend(run_apply(
        "bower_follow_suit",
        3,
        &mut g,
        &[Action::PlayCard(card("KD"))],
    ));
    out.extend(run_apply(
        "bower_follow_suit",
        4,
        &mut g,
        &[Action::PlayCard(card("9C"))],
    ));
    out.extend(run_apply(
        "bower_follow_suit",
        5,
        &mut g,
        &[Action::PlayCard(card("AC"))],
    ));
    out.extend(run_apply(
        "bower_follow_suit",
        6,
        &mut g,
        &[
            Action::PlayCard(card("JH")),
            Action::PlayCard(card("9H")),
            Action::PlayCard(card("9D")),
        ],
    ));
    out.push(format!(
        "follow_vector scenario=bower_follow_suit seat=two legal_only_left_bower=true state={}",
        state_key(&g)
    ));
    out
}

fn full_hand_lines() -> Vec<String> {
    let cfg = config(10, true, 0, Seat::Zero);
    let mut g_march = game_from_perm(cfg, march_perm());
    let mut march_actions = vec![Action::OrderUp, Action::Discard(card("9C"))];
    march_actions.extend(march_script());
    let mut out = vec![start_line("hand_march", &g_march)];
    out.extend(run_apply("hand_march", 1, &mut g_march, &march_actions));

    let mut g_normal = game_from_perm(cfg, normal_perm());
    let mut normal_actions = vec![Action::OrderUp, Action::Discard(card("TS"))];
    normal_actions.extend(normal_script());
    out.push(start_line("hand_normal", &g_normal));
    out.extend(run_apply("hand_normal", 1, &mut g_normal, &normal_actions));

    let mut g_euchred = game_from_perm(cfg, euchred_perm());
    let mut euchred_actions = vec![Action::OrderUp, Action::Discard(card("QS"))];
    euchred_actions.extend(euchred_script());
    out.push(start_line("hand_euchred", &g_euchred));
    out.extend(run_apply(
        "hand_euchred",
        1,
        &mut g_euchred,
        &euchred_actions,
    ));

    for (name, g) in [
        ("hand_march", &g_march),
        ("hand_normal", &g_normal),
        ("hand_euchred", &g_euchred),
    ] {
        out.push(format!(
            "hand_summary name={} scores={} result={} over={} state={}",
            name,
            scores_key(g),
            opt_hand_result_key(g.hand_result()),
            bool_str(g.is_match_over()),
            state_key(g)
        ));
    }
    out
}

fn run_end(name: &str, cfg: Config, p: [Card; 24], actions: &[Action]) -> Vec<String> {
    let mut g = game_from_perm(cfg, p);
    let mut out = vec![start_line(name, &g)];
    out.extend(run_apply(name, 1, &mut g, actions));
    out.extend(apply_as_line(name, 100, &mut g, Seat::One, Action::Pass));
    let before = g.state_hash();
    match g.start_next_hand(5) {
        Ok(()) => out.push(format!(
            "match_end scenario={} kind=start_next_hand ok=true state={}",
            name,
            state_key(&g)
        )),
        Err(e) => {
            let after = g.state_hash();
            out.push(format!(
                "match_end scenario={} kind=start_next_hand ok=false err={} unchanged={} before={:016x} after={:016x}",
                name,
                illegal_key(e),
                bool_str(before == after),
                before,
                after
            ));
        }
    }
    match g.start_next_hand_with_permutation(normal_perm()) {
        Ok(()) => out.push(format!(
            "match_end scenario={} kind=start_next_perm ok=true state={}",
            name,
            state_key(&g)
        )),
        Err(e) => {
            let after = g.state_hash();
            out.push(format!(
                "match_end scenario={} kind=start_next_perm ok=false err={} unchanged={} before={:016x} after={:016x}",
                name,
                deal_key(e),
                bool_str(before == after),
                before,
                after
            ));
        }
    }
    out.extend(deal_reject_line(name, &mut g, normal_perm()));
    out
}

fn match_end_lines() -> Vec<String> {
    let mut out = Vec::new();
    let mut march_actions = vec![Action::OrderUp, Action::Discard(card("9C"))];
    march_actions.extend(march_script());
    out.extend(run_end(
        "match_march_end",
        config(2, true, 0, Seat::Zero),
        march_perm(),
        &march_actions,
    ));
    let mut normal_actions = vec![Action::OrderUp, Action::Discard(card("TS"))];
    normal_actions.extend(normal_script());
    out.extend(run_end(
        "match_normal_end",
        config(1, true, 0, Seat::Zero),
        normal_perm(),
        &normal_actions,
    ));
    let mut euchred_actions = vec![Action::OrderUp, Action::Discard(card("QS"))];
    euchred_actions.extend(euchred_script());
    out.extend(run_end(
        "match_euchred_end",
        config(2, true, 0, Seat::Zero),
        euchred_perm(),
        &euchred_actions,
    ));
    out
}

fn deal_validation_lines() -> Vec<String> {
    let cfg = config(10, true, 0, Seat::Zero);
    let canonical = canonical_permutation();
    let mut p_dup = canonical;
    p_dup[1] = card("9C");
    let mut p_invalid = canonical;
    p_invalid[0] = card("2C");
    let mut out = Vec::new();
    match Game::new_with_permutation(cfg, p_dup) {
        Ok(_) => out.push("deal_validate case=duplicate_new ok=true".to_string()),
        Err(e) => out.push(format!(
            "deal_validate case=duplicate_new ok=false err={}",
            deal_key(e)
        )),
    }
    match Game::new_with_permutation(cfg, p_invalid) {
        Ok(_) => out.push("deal_validate case=invalid_new ok=true".to_string()),
        Err(e) => out.push(format!(
            "deal_validate case=invalid_new ok=false err={}",
            deal_key(e)
        )),
    }
    let raw = config(0, true, 0, Seat::Zero);
    let normalized_game = Game::new(raw);
    out.push(format!(
        "config_normalize raw_win=0 normalized_win={} state={}",
        normalized_game.config().winning_score,
        state_key(&normalized_game)
    ));
    let mut g = game_from_perm(cfg, march_perm());
    out.extend(deal_reject_line("duplicate_existing", &mut g, p_dup));
    out.extend(deal_reject_line("valid_normal", &mut g, normal_perm()));
    match g.start_next_hand_with_permutation(normal_perm()) {
        Ok(()) => out.push(format!(
            "next_hand_perm scenario=start_next ok=true state={}",
            state_key(&g)
        )),
        Err(e) => out.push(format!(
            "next_hand_perm scenario=start_next ok=false err={}",
            deal_key(e)
        )),
    }
    match g.deal_with_permutation(euchred_perm()) {
        Ok(()) => out.push(format!(
            "deal_same_dealer scenario=valid_euchred ok=true state={}",
            state_key(&g)
        )),
        Err(e) => out.push(format!(
            "deal_same_dealer scenario=valid_euchred ok=false err={}",
            deal_key(e)
        )),
    };
    out
}

fn masked_view_lines() -> Vec<String> {
    let march0 = game_from_perm(config(10, true, 0, Seat::Zero), march_perm());
    let mut march_after_order = march0.clone();
    run_apply("view", 1, &mut march_after_order, &[Action::OrderUp]);
    let mut march_after_discard = march_after_order.clone();
    run_apply(
        "view",
        1,
        &mut march_after_discard,
        &[Action::Discard(card("9C"))],
    );
    let mut march_mid_trick = march_after_discard.clone();
    run_apply(
        "view",
        1,
        &mut march_mid_trick,
        &[Action::PlayCard(card("JS")), Action::PlayCard(card("9D"))],
    );
    let mut march_after_trick = march_mid_trick.clone();
    run_apply(
        "view",
        1,
        &mut march_after_trick,
        &[Action::PlayCard(card("9H")), Action::PlayCard(card("9S"))],
    );
    let mut march_done = march_after_discard.clone();
    run_apply("view", 1, &mut march_done, &march_script());
    let passed0 = game_from_perm(config(10, false, 0, Seat::Zero), march_perm());
    let mut passed_done = passed0;
    run_apply(
        "view",
        1,
        &mut passed_done,
        &[
            Action::Pass,
            Action::Pass,
            Action::Pass,
            Action::Pass,
            Action::Pass,
            Action::Pass,
            Action::Pass,
            Action::Pass,
        ],
    );
    let mut end_game = game_from_perm(config(2, true, 0, Seat::Zero), march_perm());
    let mut end_actions = vec![Action::OrderUp, Action::Discard(card("9C"))];
    end_actions.extend(march_script());
    run_apply("view", 1, &mut end_game, &end_actions);

    let mut out = Vec::new();
    out.extend(view_lines("view_initial", &march0));
    out.extend(view_lines("view_order_up", &march_after_order));
    out.extend(view_lines("view_discard", &march_after_discard));
    out.extend(view_lines("view_mid_trick", &march_mid_trick));
    out.extend(view_lines("view_after_trick", &march_after_trick));
    out.extend(view_lines("view_hand_complete", &march_done));
    out.extend(view_lines("view_passed_out", &passed_done));
    out.extend(view_lines("view_match_over", &end_game));
    out
}

fn report_lines() -> Vec<String> {
    let mut lines = vec!["ldlt-euchre conformance report v1".to_string()];
    lines.extend(golden_lines());
    lines.extend(permutation_lines());
    lines.extend(default_game_lines());
    lines.extend(rule_lines());
    lines.extend(deal_validation_lines());
    lines.extend(bidding_order_up_lines());
    lines.extend(bidding_order_up_other_lines());
    lines.extend(bidding_call_trump_lines());
    lines.extend(bidding_passed_out_lines());
    lines.extend(bower_follow_suit_lines());
    lines.extend(full_hand_lines());
    lines.extend(match_end_lines());
    lines.extend(masked_view_lines());
    lines
}

fn main() {
    for line in report_lines() {
        println!("{line}");
    }
}
