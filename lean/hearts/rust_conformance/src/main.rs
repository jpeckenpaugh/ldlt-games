//! Rust/Lean differential conformance oracle for `ldlt-hearts`.
//!
//! Emits the canonical report compared byte-for-byte with `Main.lean`.

use ldlt_cards::Card;
use ldlt_hearts::{
    is_heart, is_point_card, points_for_card, shuffled_permutation, Action, Config, DealError,
    Event, Game, HandResult, IllegalMove, MaskedView, MoonRule, PassDirection, Phase, Seat,
    QUEEN_OF_SPADES,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn seat_str(s: Seat) -> &'static str {
    match s {
        Seat::Zero => "Zero",
        Seat::One => "One",
        Seat::Two => "Two",
        Seat::Three => "Three",
    }
}

fn seat_lower(s: Seat) -> &'static str {
    match s {
        Seat::Zero => "zero",
        Seat::One => "one",
        Seat::Two => "two",
        Seat::Three => "three",
    }
}

fn opt_seat_str(o: Option<Seat>) -> String {
    match o {
        None => "-".to_string(),
        Some(s) => seat_str(s).to_string(),
    }
}

fn opt_seat_lower(o: Option<Seat>) -> String {
    match o {
        None => "-".to_string(),
        Some(s) => seat_lower(s).to_string(),
    }
}

fn join_strings(items: &[String], sep: &str) -> String {
    items.join(sep)
}

fn nat_list_str(xs: &[u32]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        join_strings(&xs.iter().map(u32::to_string).collect::<Vec<_>>(), ",")
    }
}

fn card_list_str(cards: &[Card]) -> String {
    if cards.is_empty() {
        "-".to_string()
    } else {
        join_strings(&cards.iter().map(Card::to_string).collect::<Vec<_>>(), ",")
    }
}

fn opt_card_triple_str(cards: Option<[Card; 3]>) -> String {
    match cards {
        None => "-".to_string(),
        Some(cs) => card_list_str(&cs),
    }
}

fn seat_nats_str(vals: [u16; 4]) -> String {
    vals.iter()
        .map(u16::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

fn seat_u8_str(vals: [u8; 4]) -> String {
    vals.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
}

fn seat_bools_str(vals: [bool; 4]) -> String {
    vals.iter()
        .map(|b| bool_str(*b).to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn hands_str(g: &Game) -> String {
    let parts = Seat::ALL
        .iter()
        .map(|s| card_list_str(g.hand(*s).as_slice()))
        .collect::<Vec<_>>();
    parts.join(";")
}

fn passed_str(g: &Game) -> String {
    match g.passed_cards() {
        None => "-".to_string(),
        Some(p) => Seat::ALL
            .iter()
            .map(|s| card_list_str(&p.for_seat(*s)))
            .collect::<Vec<_>>()
            .join(";"),
    }
}

fn action_plain_str(a: Action) -> String {
    match a {
        Action::Pass(cards) => format!("pass {},{},{}", cards[0], cards[1], cards[2]),
        Action::PlayCard(c) => format!("play {c}"),
    }
}

fn action_str(a: Action) -> String {
    match a {
        Action::Pass(cards) => format!("pass({},{},{})", cards[0], cards[1], cards[2]),
        Action::PlayCard(c) => format!("play({c})"),
    }
}

fn legal_str(actions: &[Action]) -> String {
    if actions.is_empty() {
        "-".to_string()
    } else {
        join_strings(
            &actions.iter().map(|a| action_str(*a)).collect::<Vec<_>>(),
            ";",
        )
    }
}

fn event_str(ev: Event) -> String {
    let points = match ev.trick_points {
        None => "-".to_string(),
        Some(p) => p.to_string(),
    };
    format!(
        "actor={}|action={}|before={}|after={}|trickWinner={}|trickPoints={}|hasResult={}|over={}|winner={}",
        seat_str(ev.actor),
        action_str(ev.action),
        ev.phase_before.as_str(),
        ev.phase_after.as_str(),
        opt_seat_str(ev.trick_winner),
        points,
        bool_str(ev.hand_result.is_some()),
        bool_str(ev.match_over),
        opt_seat_str(ev.winner),
    )
}

fn result_str(r: HandResult) -> String {
    format!(
        "hand={}|points={}|deltas={}|shooter={}|scores={}|over={}|winner={}",
        r.hand_number,
        seat_u8_str(r.points_taken),
        seat_nats_str(r.score_deltas),
        opt_seat_lower(r.shooter),
        seat_nats_str(r.scores),
        bool_str(r.match_over),
        opt_seat_lower(r.winner),
    )
}

fn result_opt_str(r: Option<HandResult>) -> String {
    match r {
        None => "-".to_string(),
        Some(r) => result_str(r),
    }
}

fn config_str(c: Config) -> String {
    format!(
        "seed={}|dealer={}|win={}|passing={}|first={}|max={}|moon={}",
        c.seed,
        seat_lower(c.dealer),
        c.winning_score,
        bool_str(c.passing_enabled),
        c.first_pass_direction.as_str(),
        c.max_hands,
        c.moon_rule.as_str(),
    )
}

fn game_key(g: &Game) -> String {
    let submitted = seat_bools_str(g.pass_submitted());
    let pending = Seat::ALL
        .iter()
        .map(|s| opt_card_triple_str(g.pending_pass(*s)))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "hand={}|seed={}|phase={}|dealer={}|leader={}|cur={}|dir={}|broken={}|scores={}|tricks={}|points={}|hands={}|submitted={}|pending={}|passed={}|trickLen={}|hist={}|result={}|over={}|winner={}|hash=0x{:016x}",
        g.hand_number(),
        g.seed(),
        g.phase().as_str(),
        seat_lower(g.dealer()),
        opt_seat_lower(g.leader()),
        opt_seat_lower(g.current_player()),
        g.pass_direction().as_str(),
        bool_str(g.hearts_broken()),
        seat_nats_str(g.scores()),
        seat_u8_str(g.tricks_won()),
        seat_u8_str(g.points_taken()),
        hands_str(g),
        submitted,
        pending,
        passed_str(g),
        g.current_trick().len(),
        g.trick_history().len(),
        result_opt_str(g.hand_result()),
        bool_str(g.is_match_over()),
        opt_seat_lower(g.winner()),
        g.state_hash(),
    )
}

fn illegal_str(e: IllegalMove) -> String {
    match e {
        IllegalMove::MatchOver => "match_over".to_string(),
        IllegalMove::HandComplete => "hand_complete".to_string(),
        IllegalMove::HandInProgress => "hand_in_progress".to_string(),
        IllegalMove::NoCurrentPlayer { phase } => {
            format!("no_current_player:{}", phase.as_str())
        }
        IllegalMove::NotYourTurn { expected, actual } => {
            format!("not_your_turn:{}:{}", seat_str(expected), seat_str(actual))
        }
        IllegalMove::ActionNotAllowed { phase, action } => {
            format!(
                "action_not_allowed:{}:{}",
                phase.as_str(),
                action_plain_str(action)
            )
        }
        IllegalMove::CardNotInHand { seat, card } => {
            format!("card_not_in_hand:{}:{}", seat_str(seat), card)
        }
        IllegalMove::DuplicatePassCard { seat, card } => {
            format!("duplicate_pass_card:{}:{}", seat_str(seat), card)
        }
        IllegalMove::HeartsNotBroken { seat, card } => {
            format!("hearts_not_broken:{}:{}", seat_str(seat), card)
        }
        IllegalMove::FirstTrickPointCard { seat, card } => {
            format!("first_trick_point_card:{}:{}", seat_str(seat), card)
        }
        IllegalMove::MustFollowSuit {
            seat,
            card,
            led_suit,
        } => format!(
            "must_follow_suit:{}:{}:{}",
            seat_str(seat),
            card,
            led_suit.index()
        ),
    }
}

fn deal_error_str(e: DealError) -> String {
    match e {
        DealError::WrongCardCount { count } => format!("wrong_card_count:{count}"),
        DealError::DuplicateCard(c) => format!("duplicate_card:{c}"),
        DealError::MatchOver => "match_over".to_string(),
        DealError::HandInProgress => "hand_in_progress".to_string(),
    }
}

fn reject_str<T>(r: &Result<T, IllegalMove>) -> String {
    match r {
        Ok(_) => "ok".to_string(),
        Err(e) => illegal_str(*e),
    }
}

fn deal_reject_str<T>(r: &Result<T, DealError>) -> String {
    match r {
        Ok(_) => "ok".to_string(),
        Err(e) => deal_error_str(*e),
    }
}

fn apply_error(g: &Game, action: Action) -> (String, bool) {
    let mut g2 = g.clone();
    let h0 = g.state_hash();
    let res = g2.apply(action);
    let h1 = g2.state_hash();
    match res {
        Ok(_) => ("ok".to_string(), h0 == h1),
        Err(e) => (illegal_str(e), h0 == h1),
    }
}

fn apply_as_error(g: &Game, seat: Seat, action: Action) -> (String, bool) {
    let mut g2 = g.clone();
    let h0 = g.state_hash();
    let res = g2.apply_as(seat, action);
    let h1 = g2.state_hash();
    match res {
        Ok(_) => ("ok".to_string(), h0 == h1),
        Err(e) => (illegal_str(e), h0 == h1),
    }
}

fn mk_card(n: u8) -> Card {
    Card::from_index(n % 52).expect("valid card index")
}

fn suit_hands() -> [[Card; 13]; 4] {
    core::array::from_fn(|s| {
        core::array::from_fn(|r| {
            Card::new(
                ldlt_cards::Rank::from_index(r as u8).expect("rank"),
                ldlt_cards::Suit::from_index(s as u8).expect("suit"),
            )
        })
    })
}

fn perm_from_hands(hands: &[[Card; 13]; 4]) -> [Card; 52] {
    let mut perm = [mk_card(0); 52];
    for r in 0..13 {
        for s in 0..4 {
            perm[r * 4 + s] = hands[s][r];
        }
    }
    perm
}

fn suit_block_perm() -> [Card; 52] {
    perm_from_hands(&suit_hands())
}

fn replace_in_hand(from: Card, to: Card, hand: [Card; 13]) -> [Card; 13] {
    core::array::from_fn(|i| if hand[i] == from { to } else { hand[i] })
}

fn swap_hands(hands: [[Card; 13]; 4], s1: usize, c1: u8, s2: usize, c2: u8) -> [[Card; 13]; 4] {
    let mut out = hands;
    out[s1] = replace_in_hand(mk_card(c1), mk_card(c2), out[s1]);
    out[s2] = replace_in_hand(mk_card(c2), mk_card(c1), out[s2]);
    out
}

fn game_with_hands(cfg: Config, hands: [[Card; 13]; 4]) -> Game {
    Game::new_with_permutation(cfg, perm_from_hands(&hands)).unwrap_or_else(|_| Game::new(cfg))
}

fn pass_first_three(g: &Game) -> (Game, bool) {
    match g.current_player() {
        None => (g.clone(), false),
        Some(s) => {
            let hand = *g.hand(s);
            let cards = hand.as_slice();
            if cards.len() >= 3 {
                let mut g2 = g.clone();
                match g2.apply(Action::Pass([cards[0], cards[1], cards[2]])) {
                    Ok(_) => (g2, true),
                    Err(_) => (g.clone(), false),
                }
            } else {
                (g.clone(), false)
            }
        }
    }
}

fn pass_all_first_three(fuel: usize, g: &Game) -> Game {
    let mut cur = g.clone();
    for _ in 0..fuel {
        if cur.phase() == Phase::Passing {
            let (g2, ok) = pass_first_three(&cur);
            if ok {
                cur = g2;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    cur
}

fn auto_play_loop(fuel: usize, g: &Game, steps: usize) -> (Game, usize) {
    let mut cur = g.clone();
    let mut step_count = steps;
    for _ in 0..fuel {
        if cur.phase() == Phase::HandComplete || cur.is_match_over() {
            break;
        }
        let moves = cur.legal_moves();
        let actions = moves.as_slice();
        if actions.is_empty() {
            break;
        }
        let action = actions[0];
        match cur.apply(action) {
            Ok(_) => step_count += 1,
            Err(_) => break,
        }
    }
    (cur, step_count)
}

fn auto_play(g: &Game) -> (Game, usize) {
    auto_play_loop(200, g, 0)
}

fn play_card(g: &Game, s: Seat, c: Card) -> (Game, Result<Event, IllegalMove>) {
    let _ = s;
    let mut g2 = g.clone();
    let res = g2.apply(Action::PlayCard(c));
    (g2, res)
}

fn pass_cards(g: &Game, s: Seat, a: Card, b: Card, c: Card) -> (Game, Result<Event, IllegalMove>) {
    let _ = s;
    let mut g2 = g.clone();
    let res = g2.apply(Action::Pass([a, b, c]));
    (g2, res)
}

fn event_str_of(r: &Result<Event, IllegalMove>) -> String {
    match r {
        Ok(ev) => event_str(*ev),
        Err(e) => format!("err:{}", illegal_str(*e)),
    }
}

fn str_contains(s: &str, sub: &str) -> bool {
    s.contains(sub)
}

fn view_key(g: &Game, v: Seat) -> String {
    let mv: MaskedView = g.masked_view(v);
    let pending = opt_card_triple_str(mv.viewer_pending_pass);
    let passed = match mv.passed_cards {
        None => "-".to_string(),
        Some(p) => Seat::ALL
            .iter()
            .map(|s| card_list_str(&p.for_seat(*s)))
            .collect::<Vec<_>>()
            .join(";"),
    };
    format!(
        "viewer={}|phase={}|dealer={}|leader={}|cur={}|handNo={}|passing={}|dir={}|submitted={}|pending={}|scores={}|tricks={}|points={}|broken={}|counts={}|hand={}|passed={}|legalCount={}|trickLen={}|hist={}|hasResult={}|over={}|winner={}",
        seat_str(mv.viewer),
        mv.phase.as_str(),
        seat_lower(mv.dealer),
        opt_seat_lower(mv.leader),
        opt_seat_lower(mv.current_player),
        mv.hand_number,
        bool_str(mv.passing_enabled),
        mv.pass_direction.as_str(),
        seat_bools_str(mv.pass_submitted),
        pending,
        seat_nats_str(mv.scores),
        seat_u8_str(mv.tricks_won),
        seat_u8_str(mv.points_taken),
        bool_str(mv.hearts_broken),
        seat_u8_str(mv.hand_counts),
        card_list_str(mv.viewer_hand.as_slice()),
        passed,
        mv.legal_moves.len(),
        mv.current_trick.len(),
        mv.trick_history.len(),
        bool_str(mv.hand_result.is_some()),
        bool_str(mv.is_match_over),
        opt_seat_lower(mv.winner),
    )
}

fn view_public_cards(g: &Game, v: Seat) -> Vec<Card> {
    let mv = g.masked_view(v);
    let mut out = Vec::new();
    out.extend_from_slice(mv.viewer_hand.as_slice());
    if let Some(cs) = mv.viewer_pending_pass {
        out.extend_from_slice(&cs);
    }
    if let Some(p) = mv.passed_cards {
        for s in Seat::ALL {
            out.extend_from_slice(&p.for_seat(s));
        }
    }
    for play in mv.current_trick.as_slice() {
        out.push(play.card);
    }
    for rec in mv.trick_history.as_slice() {
        for play in rec.plays {
            out.push(play.card);
        }
    }
    for action in mv.legal_moves.as_slice() {
        match *action {
            Action::Pass(cs) => out.extend_from_slice(&cs),
            Action::PlayCard(c) => out.push(c),
        }
    }
    out
}

fn view_hidden_cards(g: &Game, v: Seat) -> Vec<Card> {
    let mut out = Vec::new();
    for s in Seat::ALL {
        if s != v {
            out.extend_from_slice(g.hand(s).as_slice());
            if let Some(cs) = g.pending_pass(s) {
                out.extend_from_slice(&cs);
            }
        }
    }
    out
}

fn view_leak_count(g: &Game, v: Seat) -> usize {
    let public = view_public_cards(g, v);
    let passed_public: Vec<Card> = match g.passed_cards() {
        None => Vec::new(),
        Some(p) => Seat::ALL.iter().flat_map(|s| p.for_seat(*s)).collect(),
    };
    let debug = view_key(g, v);
    view_hidden_cards(g, v)
        .into_iter()
        .filter(|c| {
            let name = c.to_string();
            !passed_public.contains(c) && (public.contains(c) || str_contains(&debug, &name))
        })
        .count()
}

fn view_line(label: &str, g: &Game, v: Seat) -> String {
    let key = view_key(g, v);
    let debug_no_seed = !str_contains(&key, "seed");
    let debug_no_rng = !str_contains(&key, "rng");
    format!(
        "{}|{}|leaks={}|debug_no_seed={}|debug_no_rng={}",
        label,
        key,
        view_leak_count(g, v),
        bool_str(debug_no_seed),
        bool_str(debug_no_rng),
    )
}

fn print_all_views(label: &str, g: &Game) -> Vec<String> {
    Seat::ALL.iter().map(|v| view_line(label, g, *v)).collect()
}

fn config_variants() -> Vec<(&'static str, Config)> {
    vec![
        ("default_seed0", Config::new(0)),
        ("seed1", Config::new(1)),
        ("dealer_one", Config::new(0).with_dealer(Seat::One)),
        ("win50", Config::new(0).with_winning_score(50)),
        ("win0_normalized", Config::new(0).with_winning_score(0)),
        ("win1", Config::new(0).with_winning_score(1)),
        ("pass_disabled", Config::new(0).with_passing_enabled(false)),
        (
            "first_right",
            Config::new(0).with_first_pass_direction(PassDirection::Right),
        ),
        (
            "first_hold",
            Config::new(0).with_first_pass_direction(PassDirection::Hold),
        ),
        ("max5", Config::new(0).with_max_hands(5)),
        (
            "moon_shooter",
            Config::new(0).with_moon_rule(MoonRule::AddToShooter),
        ),
    ]
}

fn golden_deal_lines() -> Vec<String> {
    let mut out = Vec::new();
    for seed in [0u64, 9, 42] {
        let p = shuffled_permutation(seed);
        let indices: Vec<u32> = p.iter().map(|c| u32::from(c.index())).collect();
        let first: Vec<u32> = indices[..8].to_vec();
        let last: Vec<u32> = indices[44..].to_vec();
        let g = Game::new(Config::new(seed));
        out.push(format!(
            "deal seed={}|len={}|first={}|last={}",
            seed,
            indices.len(),
            nat_list_str(&first),
            nat_list_str(&last)
        ));
        out.push(format!(
            "initial seed={}|config={}|{}",
            seed,
            config_str(g.config()),
            game_key(&g)
        ));
    }
    out
}

fn passing_lines() -> Vec<String> {
    let base_cfg = Config::new(0);
    let mut out = Vec::new();
    for d in PassDirection::ALL {
        let g = game_with_hands(base_cfg.with_first_pass_direction(d), suit_hands());
        let legal = g.legal_moves();
        let actions = legal.as_slice();
        let head = actions.first().map_or("-".to_string(), |a| action_str(*a));
        let tail = actions.last().map_or("-".to_string(), |a| action_str(*a));
        out.push(format!(
            "pass_init dir={}|{}|legalCount={}|legalHead={}|legalTail={}",
            d.as_str(),
            game_key(&g),
            actions.len(),
            head,
            tail
        ));
    }
    let left0 = game_with_hands(
        base_cfg.with_first_pass_direction(PassDirection::Left),
        suit_hands(),
    );
    let left_legal = left0.legal_moves();
    out.push(format!(
        "pass_legal_list dir=left|count={}|moves={}",
        left_legal.len(),
        legal_str(left_legal.as_slice())
    ));
    for d in [
        PassDirection::Left,
        PassDirection::Right,
        PassDirection::Across,
    ] {
        let g0 = game_with_hands(base_cfg.with_first_pass_direction(d), suit_hands());
        let (g1, _) = pass_first_three(&g0);
        out.push(format!(
            "pass_step dir={}|step=1|{}|pending1={}",
            d.as_str(),
            game_key(&g1),
            opt_card_triple_str(g1.pending_pass(Seat::One))
        ));
        let (g2, _) = pass_first_three(&g1);
        let (g3, _) = pass_first_three(&g2);
        let (g4, _) = pass_first_three(&g3);
        out.push(format!(
            "pass_step dir={}|step=2|submitted={}|passed={}|pending2={}",
            d.as_str(),
            seat_bools_str(g2.pass_submitted()),
            passed_str(&g2),
            opt_card_triple_str(g2.pending_pass(Seat::Two))
        ));
        out.push(format!(
            "pass_step dir={}|step=3|submitted={}|passed={}|pending3={}",
            d.as_str(),
            seat_bools_str(g3.pass_submitted()),
            passed_str(&g3),
            opt_card_triple_str(g3.pending_pass(Seat::Three))
        ));
        out.push(format!(
            "pass_final dir={}|{}|passedsrc={}",
            d.as_str(),
            game_key(&g4),
            passed_str(&g4)
        ));
    }
    let hold_game = game_with_hands(
        base_cfg.with_first_pass_direction(PassDirection::Hold),
        suit_hands(),
    );
    let disabled_game = game_with_hands(Config::new(0).with_passing_enabled(false), suit_hands());
    out.push(format!(
        "hold_direct|{}|legalCount={}",
        game_key(&hold_game),
        hold_game.legal_moves().len()
    ));
    out.push(format!(
        "passing_disabled|{}|legalCount={}",
        game_key(&disabled_game),
        disabled_game.legal_moves().len()
    ));
    let after_one = pass_first_three(&left0).0;
    let bad_pass = apply_error(
        &after_one,
        Action::Pass([mk_card(13), mk_card(26), mk_card(27)]),
    );
    out.push(format!(
        "atomic_privacy|cur={}|pending1={}|pending2={}|passed={}|hand1Has2D={}|hand2Len={}|rejectCardFromOther={}|unchanged={}",
        opt_seat_str(after_one.current_player()),
        opt_card_triple_str(after_one.pending_pass(Seat::One)),
        opt_card_triple_str(after_one.pending_pass(Seat::Two)),
        passed_str(&after_one),
        bool_str(after_one.hand(Seat::One).contains(mk_card(13))),
        after_one.hand(Seat::Two).len(),
        bad_pass.0,
        bool_str(bad_pass.1)
    ));
    out
}

fn restriction_lines() -> Vec<String> {
    let no_pass = Config::new(0).with_passing_enabled(false);
    let mut out = Vec::new();
    let h1 = swap_hands(swap_hands(suit_hands(), 1, 13, 2, 38), 1, 14, 3, 49);
    let g0 = game_with_hands(no_pass, h1);
    let legal0 = g0.legal_moves();
    let ah_reject = apply_error(&g0, Action::PlayCard(mk_card(38)));
    let qs_reject = apply_error(&g0, Action::PlayCard(mk_card(49)));
    let (g1, e1) = play_card(&g0, Seat::One, mk_card(15));
    let legal1 = g1.legal_moves();
    let heart_reject = apply_error(&g1, Action::PlayCard(mk_card(26)));
    let (g2, e2) = play_card(&g1, Seat::Two, mk_card(13));
    let legal2 = g2.legal_moves();
    let (g3, e3) = play_card(&g2, Seat::Three, mk_card(14));
    let legal3 = g3.legal_moves();
    let (g4, e4) = play_card(&g3, Seat::Zero, mk_card(0));
    out.push(format!(
        "first_trick_points_init|{}|legal={}|legalCount={}",
        game_key(&g0),
        legal_str(legal0.as_slice()),
        legal0.len()
    ));
    out.push(format!(
        "first_trick_points_reject_heart|err={}|unchanged={}",
        ah_reject.0,
        bool_str(ah_reject.1)
    ));
    out.push(format!(
        "first_trick_points_reject_qs|err={}|unchanged={}",
        qs_reject.0,
        bool_str(qs_reject.1)
    ));
    out.push(format!("first_trick_points_play4d|{}", event_str_of(&e1)));
    out.push(format!(
        "first_trick_points_follow2|legal={}|rejectHeart={}|unchanged={}",
        legal_str(legal1.as_slice()),
        heart_reject.0,
        bool_str(heart_reject.1)
    ));
    out.push(format!("first_trick_points_play2d|{}", event_str_of(&e2)));
    out.push(format!(
        "first_trick_points_follow3|legal={}",
        legal_str(legal2.as_slice())
    ));
    out.push(format!("first_trick_points_play3d|{}", event_str_of(&e3)));
    out.push(format!(
        "first_trick_points_seat0|legalCount={}",
        legal3.len()
    ));
    out.push(format!(
        "first_trick_points_trick1|{}|{}",
        event_str_of(&e4),
        game_key(&g4)
    ));

    let h2 = swap_hands(suit_hands(), 1, 13, 0, 0);
    let ga = game_with_hands(no_pass, h2);
    let (gb, ea1) = play_card(&ga, Seat::One, mk_card(0));
    let (gc, ea2) = play_card(&gb, Seat::Two, mk_card(26));
    let legal_b = gb.legal_moves();
    let legal_c = gc.legal_moves();
    let (gd, ea3) = play_card(&gc, Seat::Three, mk_card(51));
    let legal_d = gd.legal_moves();
    let follow_reject = apply_error(&gd, Action::PlayCard(mk_card(13)));
    let (ge, ea4) = play_card(&gd, Seat::Zero, mk_card(12));
    out.push(format!("follow_suit_lead2c|{}", event_str_of(&ea1)));
    out.push(format!(
        "follow_suit_hearts_only|legalCount={}|play2h={}",
        legal_b.len(),
        event_str_of(&ea2)
    ));
    out.push(format!(
        "follow_suit_qs_legal|legalCount={}|hasQS={}|playAS={}",
        legal_c.len(),
        bool_str(legal_c.contains(Action::PlayCard(mk_card(49)))),
        event_str_of(&ea3)
    ));
    out.push(format!(
        "follow_suit_seat0|legal={}|reject2D={}|unchanged={}",
        legal_str(legal_d.as_slice()),
        follow_reject.0,
        bool_str(follow_reject.1)
    ));
    out.push(format!(
        "follow_suit_trick|{}|{}",
        event_str_of(&ea4),
        game_key(&ge)
    ));

    let base = suit_hands();
    let h3 = [base[0], base[2], base[3], base[1]];
    let gh = game_with_hands(no_pass, h3);
    let (gh2, eh1) = play_card(&gh, Seat::One, mk_card(26));
    let legal_h2 = gh2.legal_moves();
    out.push(format!(
        "hearts_only_init|{}|legalCount={}",
        game_key(&gh),
        gh.legal_moves().len()
    ));
    out.push(format!(
        "hearts_only_lead2h|{}|{}|nextLegalCount={}|qsLegal={}",
        event_str_of(&eh1),
        game_key(&gh2),
        legal_h2.len(),
        bool_str(legal_h2.contains(Action::PlayCard(mk_card(49))))
    ));

    let gt0 = game_with_hands(no_pass, suit_hands());
    let (gt1, et1) = play_card(&gt0, Seat::One, mk_card(25));
    let (gt2, et2) = play_card(&gt1, Seat::Two, mk_card(38));
    let (gt3, et3) = play_card(&gt2, Seat::Three, mk_card(39));
    let (gt4, et4) = play_card(&gt3, Seat::Zero, mk_card(0));
    let (gt5, et5) = play_card(&gt4, Seat::One, mk_card(24));
    let (gt6, et6) = play_card(&gt5, Seat::Two, mk_card(26));
    let (gt7, et7) = play_card(&gt6, Seat::Three, mk_card(49));
    let (gt8, et8) = play_card(&gt7, Seat::Zero, mk_card(1));
    let _ = (et1, et2, et3, et5, et6, et7);
    out.push(format!(
        "trick_points_trick1|{}|{}",
        event_str_of(&et4),
        game_key(&gt4)
    ));
    out.push(format!(
        "trick_points_trick2|{}|{}",
        event_str_of(&et8),
        game_key(&gt8)
    ));
    out
}

fn find_normal(seed: u64) -> u64 {
    for s in seed..32 {
        let g = Game::new(Config::new(s).with_passing_enabled(false));
        let (gd, _) = auto_play(&g);
        if let Some(r) = gd.hand_result() {
            if r.shooter.is_none() {
                return s;
            }
        }
    }
    0
}

fn scoring_lines() -> Vec<String> {
    let no_pass = Config::new(0).with_passing_enabled(false);
    let mut out = Vec::new();
    let suit_moon = game_with_hands(no_pass, suit_hands());
    let (suit_done, steps) = auto_play(&suit_moon);
    let history_points: u32 = suit_done
        .trick_history()
        .iter()
        .map(|r| u32::from(r.points))
        .sum();
    out.push(format!(
        "moon_default|steps={}|result={}|{}|historyPoints={}|legalCount={}",
        steps,
        result_opt_str(suit_done.hand_result()),
        game_key(&suit_done),
        history_points,
        suit_done.legal_moves().len()
    ));
    let shooter_cfg = no_pass
        .with_winning_score(26)
        .with_moon_rule(MoonRule::AddToShooter);
    let shooter_start = game_with_hands(shooter_cfg, suit_hands());
    let (shooter_done, steps2) = auto_play(&shooter_start);
    out.push(format!(
        "moon_shooter|steps={}|result={}|{}",
        steps2,
        result_opt_str(shooter_done.hand_result()),
        game_key(&shooter_done)
    ));
    let normal_seed = find_normal(0);
    let normal_cfg = Config::new(normal_seed).with_passing_enabled(false);
    let normal_start = Game::new(normal_cfg);
    let (normal_done, normal_steps) = auto_play(&normal_start);
    out.push(format!(
        "normal_seed={}|steps={}|result={}|{}",
        normal_seed,
        normal_steps,
        result_opt_str(normal_done.hand_result()),
        game_key(&normal_done)
    ));
    let (ck, _) = auto_play_loop(10, &normal_start, 0);
    let (cka, _) = auto_play_loop(10, &ck, 0);
    let (ckb, _) = auto_play_loop(10, &ck, 0);
    out.push(format!(
        "replay|checkpoint=0x{:016x}|a=0x{:016x}|b=0x{:016x}|equal={}",
        ck.state_hash(),
        cka.state_hash(),
        ckb.state_hash(),
        bool_str(cka.state_hash() == ckb.state_hash())
    ));
    let multi_cfg = no_pass.with_winning_score(30);
    let mh0 = game_with_hands(multi_cfg, suit_hands());
    let (mh1, _) = auto_play(&mh0);
    out.push(format!(
        "multi_hand1|result={}|{}",
        result_opt_str(mh1.hand_result()),
        game_key(&mh1)
    ));
    let mut after_pass1 = mh1.clone();
    let _ = after_pass1.start_next_hand_with_permutation(suit_block_perm());
    let (mh2, _) = auto_play(&after_pass1);
    out.push(format!(
        "multi_hand2|result={}|{}",
        result_opt_str(mh2.hand_result()),
        game_key(&mh2)
    ));
    let lim_cfg = no_pass.with_winning_score(100).with_max_hands(1);
    let lim_start = game_with_hands(lim_cfg, suit_hands());
    let (lim_done, _) = auto_play(&lim_start);
    out.push(format!(
        "max_hands_1|result={}|{}",
        result_opt_str(lim_done.hand_result()),
        game_key(&lim_done)
    ));
    let over_apply = apply_error(&mh2, Action::PlayCard(mk_card(13)));
    let over_apply_as = apply_as_error(&mh2, Seat::Zero, Action::PlayCard(mk_card(0)));
    let mut sn = mh2.clone();
    let sn_res = sn.start_next_hand(99);
    let mut snp = mh2.clone();
    let snp_res = snp.start_next_hand_with_permutation(suit_block_perm());
    let mut dp = mh2.clone();
    let dp_res = dp.deal_with_permutation(suit_block_perm());
    out.push(format!(
        "match_over_reject_apply={}|unchanged={}",
        over_apply.0,
        bool_str(over_apply.1)
    ));
    out.push(format!(
        "match_over_reject_apply_as={}|unchanged={}",
        over_apply_as.0,
        bool_str(over_apply_as.1)
    ));
    out.push(format!(
        "match_over_reject_start_next={}",
        reject_str(&sn_res)
    ));
    out.push(format!(
        "match_over_reject_start_next_perm={}",
        deal_reject_str(&snp_res)
    ));
    out.push(format!(
        "match_over_reject_deal_perm={}",
        deal_reject_str(&dp_res)
    ));
    out.push(format!(
        "match_over_legal_count={}",
        mh2.legal_moves().len()
    ));
    out
}

fn reject_lines() -> Vec<String> {
    let base = game_with_hands(Config::new(0), suit_hands());
    let h0 = base.state_hash();
    let r1 = apply_error(&base, Action::PlayCard(mk_card(13)));
    let r2 = apply_as_error(
        &base,
        Seat::Zero,
        Action::Pass([mk_card(0), mk_card(1), mk_card(2)]),
    );
    let r3 = apply_error(&base, Action::Pass([mk_card(13), mk_card(13), mk_card(14)]));
    let r4 = apply_error(&base, Action::Pass([mk_card(13), mk_card(14), mk_card(0)]));
    let mut s1 = base.clone();
    let r5 = s1.start_next_hand(1);
    let mut s2 = base.clone();
    let r6 = s2.start_next_hand_with_permutation(suit_block_perm());
    let mut out = vec![
        format!("reject_initial|{}", game_key(&base)),
        format!(
            "reject_passing_playCard={}|unchanged={}",
            r1.0,
            bool_str(r1.1)
        ),
        format!(
            "reject_passing_not_your_turn={}|unchanged={}",
            r2.0,
            bool_str(r2.1)
        ),
        format!(
            "reject_passing_duplicate={}|unchanged={}",
            r3.0,
            bool_str(r3.1)
        ),
        format!(
            "reject_passing_card_not_in_hand={}|unchanged={}",
            r4.0,
            bool_str(r4.1)
        ),
        format!("reject_start_next_in_progress={}", reject_str(&r5)),
        format!(
            "reject_start_next_perm_in_progress={}",
            deal_reject_str(&r6)
        ),
        format!(
            "reject_initial_hash_unchanged={}|hash=0x{:016x}",
            bool_str(base.state_hash() == h0),
            h0
        ),
    ];
    let after_pass = pass_all_first_three(4, &base);
    let p0 = after_pass.state_hash();
    let p1 = apply_error(
        &after_pass,
        Action::Pass([mk_card(39), mk_card(40), mk_card(41)]),
    );
    let p2 = apply_as_error(&after_pass, Seat::Two, Action::PlayCard(mk_card(13)));
    let p3 = apply_error(&after_pass, Action::PlayCard(mk_card(38)));
    out.push(format!(
        "reject_playing_after_pass|{}",
        game_key(&after_pass)
    ));
    out.push(format!(
        "reject_playing_pass_action={}|unchanged={}",
        p1.0,
        bool_str(p1.1)
    ));
    out.push(format!(
        "reject_playing_not_your_turn={}|unchanged={}",
        p2.0,
        bool_str(p2.1)
    ));
    out.push(format!(
        "reject_playing_card_not_in_hand={}|unchanged={}",
        p3.0,
        bool_str(p3.1)
    ));
    out.push(format!(
        "reject_playing_hash_unchanged={}",
        bool_str(after_pass.state_hash() == p0)
    ));
    let hand_start = game_with_hands(Config::new(0).with_passing_enabled(false), suit_hands());
    let (hand_done, _) = auto_play(&hand_start);
    let hr1 = apply_error(&hand_done, Action::PlayCard(mk_card(13)));
    let hr2 = apply_as_error(
        &hand_done,
        Seat::Zero,
        Action::Pass([mk_card(0), mk_card(1), mk_card(2)]),
    );
    let mut next = hand_done.clone();
    let _ = next.start_next_hand(7);
    let mut dup_perm = suit_block_perm();
    dup_perm[0] = mk_card(1);
    let mut rd_game = next.clone();
    let rd = rd_game.deal_with_permutation(dup_perm);
    let rd_before = next.state_hash();
    let rd_after = if rd.is_ok() {
        rd_game.state_hash()
    } else {
        next.state_hash()
    };
    out.push(format!("reject_hand_complete|{}", game_key(&hand_done)));
    out.push(format!(
        "reject_hand_complete_apply={}|unchanged={}",
        hr1.0,
        bool_str(hr1.1)
    ));
    out.push(format!(
        "reject_hand_complete_apply_as={}|unchanged={}",
        hr2.0,
        bool_str(hr2.1)
    ));
    out.push(format!(
        "after_start_next_hand|{}|seed={}",
        game_key(&next),
        next.seed()
    ));
    out.push(format!(
        "reject_redeal_duplicate={}|unchanged={}",
        deal_reject_str(&rd),
        bool_str(rd_after == rd_before)
    ));
    out
}

fn scripted_lines() -> Vec<String> {
    let base = Game::new(Config::new(42));
    let (done, steps) = auto_play(&base);
    let checkpoints = [0usize, 1, 2, 3, 4, 5, 10, 20, 30, 40, 50, 56];
    let mut out = Vec::new();
    let mut g = base.clone();
    for step in 0..steps {
        if checkpoints.contains(&step) {
            out.push(format!("script_seed42|step={}|{}", step, game_key(&g)));
        }
        if g.phase() == Phase::HandComplete || g.is_match_over() {
            break;
        }
        let moves = g.legal_moves();
        let actions = moves.as_slice();
        if actions.is_empty() {
            break;
        }
        let action = actions[0];
        if g.apply(action).is_err() {
            break;
        }
    }
    out.push(format!(
        "script_seed42_final|steps={}|result={}|{}",
        steps,
        result_opt_str(done.hand_result()),
        game_key(&done)
    ));
    let base11 = Game::new(Config::new(11));
    let (g1, _) = pass_cards(&base11, Seat::One, mk_card(8), mk_card(21), mk_card(34));
    out.push(format!("privacy_seed11_after_one_pass|{}", game_key(&g1)));
    out.extend(print_all_views(
        "views_seed7_passing_init",
        &Game::new(Config::new(7)),
    ));
    out.extend(print_all_views("views_seed11_after_one_pass", &g1));
    let g_mid = pass_all_first_three(4, &Game::new(Config::new(7)));
    let (g_mid_play, _) = auto_play_loop(6, &g_mid, 0);
    out.extend(print_all_views("views_seed7_playing_step6", &g_mid_play));
    let g_no_pass = game_with_hands(Config::new(0).with_passing_enabled(false), suit_hands());
    let (g_complete, _) = auto_play(&g_no_pass);
    out.extend(print_all_views("views_suit_no_pass_complete", &g_complete));
    let over_cfg = Config::new(0)
        .with_passing_enabled(false)
        .with_winning_score(26)
        .with_moon_rule(MoonRule::AddToShooter);
    let (g_over, _) = auto_play(&game_with_hands(over_cfg, suit_hands()));
    out.extend(print_all_views("views_match_over", &g_over));
    out
}

fn report_lines() -> Vec<String> {
    let mut out = vec![
        "ldlt-hearts conformance report v1".to_string(),
        format!(
            "constants|deck=52|hand=13|maxLegal=286|totalPoints=26|qs={}",
            QUEEN_OF_SPADES
        ),
        format!(
            "helpers|seatNext={}|seatPrev={}|seatAcross={}|dirNext={}|heart2H={}|pointQS={}|points2H={}|pointsQS={}",
            seat_str(Seat::Zero.next()),
            seat_str(Seat::Zero.previous()),
            seat_str(Seat::Zero.across()),
            PassDirection::Left.next().as_str(),
            bool_str(is_heart(mk_card(26))),
            bool_str(is_point_card(mk_card(49))),
            points_for_card(mk_card(26)),
            points_for_card(mk_card(49)),
        ),
    ];
    out.extend(golden_deal_lines());
    for (name, cfg) in config_variants() {
        let g = Game::new(cfg);
        out.push(format!("config_variant name={}|{}", name, game_key(&g)));
    }
    out.extend(passing_lines());
    out.extend(restriction_lines());
    out.extend(scoring_lines());
    out.extend(reject_lines());
    out.extend(scripted_lines());
    out
}

fn main() {
    for line in report_lines() {
        println!("{line}");
    }
}
