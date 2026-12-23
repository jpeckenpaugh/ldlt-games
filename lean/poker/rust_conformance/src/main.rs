//! Rust/Lean differential conformance report for `ldlt-poker`.
//!
//! Drives the real crate and emits the byte-identical report produced by
//! `Main.lean`.

use std::cmp::Ordering;

use ldlt_cards::{Card, Deck, Rank, Suit};
use ldlt_poker::{
    best_five, evaluate_five, hand_seed_for, shuffled_deck, Action, Config, ConfigError, Event,
    Game, HandResult, HandValue, HoleCardView, LegalActions, MaskedResult, MaskedView, Phase,
    Reject, Seat, SetupError, Showdown, Street,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn opt_seat_str(s: Option<Seat>) -> String {
    match s {
        Some(x) => x.index().to_string(),
        None => "-".to_string(),
    }
}

fn street_name(s: Street) -> &'static str {
    match s {
        Street::Preflop => "preflop",
        Street::Flop => "flop",
        Street::Turn => "turn",
        Street::River => "river",
    }
}

fn phase_str(p: Phase) -> String {
    match p {
        Phase::Betting(s) => format!("betting:{}", street_name(s)),
        Phase::HandComplete => "hand_complete".to_string(),
    }
}

fn actions_str(list: &LegalActions) -> String {
    if list.is_empty() {
        "-".to_string()
    } else {
        list.as_slice()
            .iter()
            .map(|a| a.name())
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn cards_string(cards: &[Card]) -> String {
    if cards.is_empty() {
        "-".to_string()
    } else {
        cards
            .iter()
            .map(|c| c.to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn value_str(v: HandValue) -> String {
    let ks = v
        .kickers()
        .iter()
        .map(|k| k.to_string())
        .collect::<Vec<_>>()
        .join(",");
    format!("{}({})", v.category().name(), ks)
}

fn config_error_str(e: ConfigError) -> String {
    match e {
        ConfigError::SmallBlindZero => "small_blind_zero".to_string(),
        ConfigError::BigBlindZero => "big_blind_zero".to_string(),
        ConfigError::SmallBlindExceedsBigBlind {
            small_blind,
            big_blind,
        } => format!("small_blind_exceeds_big_blind:{small_blind}>{big_blind}"),
        ConfigError::SmallBetZero => "small_bet_zero".to_string(),
        ConfigError::BigBetZero => "big_bet_zero".to_string(),
        ConfigError::SmallBetExceedsBigBet { small_bet, big_bet } => {
            format!("small_bet_exceeds_big_bet:{small_bet}>{big_bet}")
        }
        ConfigError::StartingStackBelowBigBlind {
            starting_stack,
            big_blind,
        } => format!("starting_stack_below_big_blind:{starting_stack}<{big_blind}"),
        ConfigError::MaxRaisesZero => "max_raises_zero".to_string(),
    }
}

fn setup_error_str(e: SetupError) -> String {
    match e {
        SetupError::Config(c) => format!("config:{}", config_error_str(c)),
        SetupError::DeckLength { len } => format!("deck_length:{len}"),
        SetupError::DuplicateCard(c) => format!("duplicate_card:{c}"),
    }
}

fn reject_str(r: Reject) -> String {
    match r {
        Reject::WrongPlayer { expected, actual } => {
            format!("wrong_player:{}:{}", expected.index(), actual.index())
        }
        Reject::IllegalAction { action } => format!("illegal_action:{}", action.name()),
        Reject::HandInProgress => "hand_in_progress".to_string(),
        Reject::HandComplete => "hand_complete".to_string(),
        Reject::MatchOver => "match_over".to_string(),
    }
}

fn result_string(r: &HandResult) -> String {
    format!(
        "hand={},pot={},awards={}:{},folded={},showdown={},odd={},winner={},split={}",
        r.hand_number,
        r.pot,
        r.awards[0],
        r.awards[1],
        opt_seat_str(r.folded),
        bool_str(r.showdown.is_some()),
        opt_seat_str(r.odd_chip),
        opt_seat_str(r.winner()),
        bool_str(r.is_split())
    )
}

fn event_string(e: &Event) -> String {
    match e {
        Event::Fold {
            seat,
            street,
            result,
        } => format!(
            "fold|seat={}|street={}|result={}",
            seat.index(),
            street_name(*street),
            result_string(result)
        ),
        Event::Check {
            seat,
            street,
            street_complete,
        } => format!(
            "check|seat={}|street={}|complete={}",
            seat.index(),
            street_name(*street),
            bool_str(*street_complete)
        ),
        Event::Call {
            seat,
            street,
            amount,
            all_in,
            street_complete,
        } => format!(
            "call|seat={}|street={}|amount={}|all_in={}|complete={}",
            seat.index(),
            street_name(*street),
            amount,
            bool_str(*all_in),
            bool_str(*street_complete)
        ),
        Event::Bet {
            seat,
            street,
            amount,
            to,
            all_in,
        } => format!(
            "bet|seat={}|street={}|amount={}|to={}|all_in={}",
            seat.index(),
            street_name(*street),
            amount,
            to,
            bool_str(*all_in)
        ),
        Event::Raise {
            seat,
            street,
            amount,
            to,
            all_in,
        } => format!(
            "raise|seat={}|street={}|amount={}|to={}|all_in={}",
            seat.index(),
            street_name(*street),
            amount,
            to,
            bool_str(*all_in)
        ),
        Event::NextHand {
            hand_number,
            button,
            seed,
        } => format!(
            "next_hand|hand={}|button={}|seed={}",
            hand_number,
            button.index(),
            seed
        ),
    }
}

fn hex_u64(n: u64) -> String {
    format!("0x{:016x}", n)
}

fn state_line(label: &str, g: &Game) -> String {
    let bet = g.betting_state();
    let holes = format!(
        "{}/{}",
        cards_string(&g.hole_cards(Seat::Zero)),
        cards_string(&g.hole_cards(Seat::One))
    );
    let player = match g.current_player() {
        Some(s) => s.index().to_string(),
        None => "-".to_string(),
    };
    format!(
        "state|{}|hand={}|seed={}|rng={}|button={}|street={}|phase={}|player={}|stacks={},{}|committed={},{}|street_committed={},{}|pot={}|current_bet={}|bet_size={}|bet_units={}|needs={},{}|to_call={}|legal={}|board={}|holes={}|deck={}|complete={}|match_over={}|match_winner={}|hash={}",
        label,
        g.hand_number(),
        g.hand_seed(),
        hex_u64(g.rng_state()),
        g.button().index(),
        street_name(g.street()),
        phase_str(g.phase()),
        player,
        g.stack(Seat::Zero),
        g.stack(Seat::One),
        g.committed(Seat::Zero),
        g.committed(Seat::One),
        bet.street_committed[0],
        bet.street_committed[1],
        g.pot(),
        g.current_bet(),
        g.bet_size(),
        g.bet_units(),
        bool_str(bet.needs_to_act[0]),
        bool_str(bet.needs_to_act[1]),
        g.to_call(),
        actions_str(&g.legal_actions()),
        cards_string(g.board()),
        holes,
        g.remaining_deck().len(),
        bool_str(g.is_hand_complete()),
        bool_str(g.is_match_over()),
        opt_seat_str(g.match_winner()),
        hex_u64(g.state_hash())
    )
}

fn showdown_lines(label: &str, r: &HandResult) -> Vec<String> {
    match r.showdown {
        None => Vec::new(),
        Some(Showdown { board, hands }) => {
            let h0 = hands[0];
            let h1 = hands[1];
            vec![format!(
                "showdown|{}|board={}|seat0_hole={}|seat0_value={}|seat0_best={}|seat1_hole={}|seat1_value={}|seat1_best={}",
                label,
                cards_string(&board),
                cards_string(&h0.hole_cards),
                value_str(h0.value),
                cards_string(&h0.best_five),
                cards_string(&h1.hole_cards),
                value_str(h1.value),
                cards_string(&h1.best_five)
            )]
        }
    }
}

fn outcome_lines(label: &str, g: &Game) -> Vec<String> {
    match g.hand_result() {
        None => Vec::new(),
        Some(r) => {
            let mut v = vec![format!("result|{}|{}", label, result_string(&r))];
            v.extend(showdown_lines(label, &r));
            v
        }
    }
}

fn apply_step(
    label: &str,
    mut lines: Vec<String>,
    mut g: Game,
    action: Action,
) -> (Vec<String>, Game) {
    let res = g.apply(action);
    let body = match &res {
        Ok(e) => format!("event={}", event_string(e)),
        Err(r) => format!("error={}", reject_str(*r)),
    };
    lines.push(format!("step|{}|action={}|{}", label, action.name(), body));
    lines.push(state_line(label, &g));
    lines.extend(outcome_lines(label, &g));
    (lines, g)
}

fn run_actions(
    label_prefix: &str,
    mut lines: Vec<String>,
    mut g: Game,
    actions: &[Action],
) -> (Vec<String>, Game) {
    for (i, action) in actions.iter().enumerate() {
        let label = format!("{}-{}", label_prefix, i);
        let (ls, g2) = apply_step(&label, lines, g, *action);
        lines = ls;
        g = g2;
    }
    (lines, g)
}

fn reject_result(
    label: &str,
    before: &Game,
    after: &Game,
    res: &Result<Event, Reject>,
) -> Vec<String> {
    match res {
        Err(r) => {
            let unchanged = (before == after) && (before.state_hash() == after.state_hash());
            vec![format!(
                "reject|{}|error={}|unchanged={}|hash={}",
                label,
                reject_str(*r),
                bool_str(unchanged),
                hex_u64(after.state_hash())
            )]
        }
        Ok(e) => vec![format!(
            "reject|{}|unexpected_ok={}",
            label,
            event_string(e)
        )],
    }
}

fn reject_apply(label: &str, g: &Game, action: Action) -> Vec<String> {
    let mut after = g.clone();
    let res = after.apply(action);
    reject_result(label, g, &after, &res)
}

fn reject_apply_as(label: &str, g: &Game, seat: Seat, action: Action) -> Vec<String> {
    let mut after = g.clone();
    let res = after.apply_as(seat, action);
    reject_result(label, g, &after, &res)
}

fn reject_start(label: &str, g: &Game, seed: u64) -> Vec<String> {
    let mut after = g.clone();
    let res = after.start_next_hand(seed);
    reject_result(label, g, &after, &res)
}

fn config_error_check(label: &str, res: Result<Game, ConfigError>) -> Vec<String> {
    match res {
        Ok(g) => vec![format!(
            "setup|{}|ok|hash={}",
            label,
            hex_u64(g.state_hash())
        )],
        Err(e) => vec![format!("setup|{}|error={}", label, config_error_str(e))],
    }
}

fn setup_error_check(label: &str, res: Result<Game, SetupError>) -> Vec<String> {
    match res {
        Ok(g) => vec![format!(
            "setup|{}|ok|hash={}",
            label,
            hex_u64(g.state_hash())
        )],
        Err(e) => vec![format!("setup|{}|error={}", label, setup_error_str(e))],
    }
}

fn card_of(code: &str) -> Card {
    let b = code.as_bytes();
    let rank = match b[0] {
        b'2' => Rank::Two,
        b'3' => Rank::Three,
        b'4' => Rank::Four,
        b'5' => Rank::Five,
        b'6' => Rank::Six,
        b'7' => Rank::Seven,
        b'8' => Rank::Eight,
        b'9' => Rank::Nine,
        b'T' => Rank::Ten,
        b'J' => Rank::Jack,
        b'Q' => Rank::Queen,
        b'K' => Rank::King,
        b'A' => Rank::Ace,
        other => panic!("bad rank {other}"),
    };
    let suit = match b[1] {
        b'C' => Suit::Clubs,
        b'D' => Suit::Diamonds,
        b'H' => Suit::Hearts,
        b'S' => Suit::Spades,
        other => panic!("bad suit {other}"),
    };
    Card::new(rank, suit)
}

fn cards_of_codes(codes: &[&str]) -> Vec<Card> {
    codes.iter().map(|c| card_of(c)).collect()
}

fn codes_str(codes: &[&str]) -> String {
    codes.join(",")
}

fn deck_with_top(top: &[Card]) -> Deck {
    let mut bottom = Vec::with_capacity(52);
    for i in 0..52u8 {
        let c = Card::from_index(i).unwrap();
        if !top.contains(&c) {
            bottom.push(c);
        }
    }
    for c in top.iter().rev() {
        bottom.push(*c);
    }
    Deck::from_cards(&bottom).unwrap()
}

fn game_with_top(config: Config, top_codes: &[&str]) -> Game {
    let top = cards_of_codes(top_codes);
    let deck = deck_with_top(&top);
    Game::from_permutation(config, deck.cards()).unwrap()
}

fn cfg_stack(c: Config, n: u32) -> Config {
    c.with_starting_stack(n)
}
fn cfg_blinds(c: Config, sb: u32, bb: u32) -> Config {
    c.with_blinds(sb, bb)
}
fn cfg_bets(c: Config, sb: u32, bb: u32) -> Config {
    c.with_bets(sb, bb)
}
fn cfg_cap(c: Config, n: u8) -> Config {
    c.with_max_raises(n)
}

fn eval_line(codes: &[&str]) -> String {
    let cards = cards_of_codes(codes);
    let arr: [Card; 5] = cards.try_into().unwrap();
    let v = evaluate_five(&arr);
    format!(
        "eval|five|cards={}|value={}",
        codes_str(codes),
        value_str(v)
    )
}

fn eval_cmp_line(a: &[&str], b: &[&str]) -> String {
    let ca = cards_of_codes(a);
    let cb = cards_of_codes(b);
    let aa: [Card; 5] = ca.try_into().unwrap();
    let bb: [Card; 5] = cb.try_into().unwrap();
    let va = evaluate_five(&aa);
    let vb = evaluate_five(&bb);
    let c = match va.cmp(&vb) {
        Ordering::Less => "-1",
        Ordering::Equal => "0",
        Ordering::Greater => "1",
    };
    format!(
        "eval|compare|a={}|b={}|cmp={}",
        codes_str(a),
        codes_str(b),
        c
    )
}

fn best_line(codes: &[&str]) -> String {
    let cards = cards_of_codes(codes);
    match best_five(&cards) {
        None => format!("eval|best|cards={}|value=-|best=-", codes_str(codes)),
        Some(b) => format!(
            "eval|best|cards={}|value={}|best={}",
            codes_str(codes),
            value_str(b.value),
            cards_string(&b.cards)
        ),
    }
}

fn config_lines() -> Vec<String> {
    let d = Config::new(7);
    let custom = cfg_cap(
        cfg_bets(cfg_blinds(cfg_stack(Config::new(99), 300), 2, 4), 4, 8),
        3,
    );
    let mut out = vec![
        format!(
            "config|default|seed={}|stack={}|sb={}|bb={}|sbet={}|bbet={}|cap={}",
            d.seed(),
            d.starting_stack(),
            d.small_blind(),
            d.big_blind(),
            d.small_bet(),
            d.big_bet(),
            d.max_raises()
        ),
        format!(
            "config|custom|seed={}|stack={}|sb={}|bb={}|sbet={}|bbet={}|cap={}|valid={}",
            custom.seed(),
            custom.starting_stack(),
            custom.small_blind(),
            custom.big_blind(),
            custom.small_bet(),
            custom.big_bet(),
            custom.max_raises(),
            bool_str(custom.validate().is_ok())
        ),
    ];
    let cases: Vec<(&str, Config)> = vec![
        ("sb0", cfg_blinds(Config::new(0), 0, 2)),
        ("bb0", cfg_blinds(Config::new(0), 1, 0)),
        ("sb_gt_bb", cfg_blinds(Config::new(0), 3, 2)),
        ("sbet0", cfg_bets(Config::new(0), 0, 2)),
        ("bbet0", cfg_bets(Config::new(0), 1, 0)),
        ("sbet_gt_bbet", cfg_bets(Config::new(0), 3, 2)),
        ("stack_lt_bb", cfg_stack(Config::new(0), 1)),
        ("cap0", cfg_cap(Config::new(0), 0)),
        ("ok", Config::new(0)),
    ];
    for (name, c) in cases {
        let result = match c.validate() {
            Ok(()) => "ok".to_string(),
            Err(e) => config_error_str(e),
        };
        out.push(format!("config|validate|case={}|result={}", name, result));
    }
    out
}

fn eval_lines() -> Vec<String> {
    vec![
        "eval|category_order|high_card=0,one_pair=1,two_pair=2,three_of_a_kind=3,straight=4,flush=5,full_house=6,four_of_a_kind=7,straight_flush=8".to_string(),
        eval_line(&["AS","KD","9H","6S","3C"]),
        eval_line(&["QS","QD","AH","9S","4C"]),
        eval_line(&["6S","6D","3H","3S","KC"]),
        eval_line(&["KS","KD","KH","AS","QS"]),
        eval_line(&["6S","7D","8H","9S","TC"]),
        eval_line(&["AS","JS","9S","6S","4S"]),
        eval_line(&["5S","5D","5H","2S","2D"]),
        eval_line(&["7S","7D","7H","7C","AS"]),
        eval_line(&["AS","KS","QS","JS","TS"]),
        eval_line(&["AS","2D","3H","4S","5C"]),
        eval_line(&["AS","2S","3S","4S","5S"]),
        eval_line(&["QS","KD","AH","2S","3C"]),
        eval_cmp_line(&["AS","KD","9H","6S","3C"], &["QS","QD","AH","9S","4C"]),
        eval_cmp_line(&["AS","KD","9H","6S","3C"], &["AC","KH","9S","6D","3H"]),
        eval_cmp_line(&["QS","QD","AH","9S","4C"], &["QH","QC","AH","9D","3S"]),
        eval_cmp_line(&["AS","2D","3H","4S","5C"], &["2S","3D","4H","5S","6C"]),
        eval_cmp_line(&["AS","2D","3H","4S","5C"], &["2S","3S","4S","5S","6S"]),
        eval_cmp_line(&["7S","7D","7H","7C","AS"], &["AS","KS","QS","JS","TS"]),
        best_line(&["AS","KS","QS","JS","9S","3S","2D"]),
        best_line(&["KS","KD","KH","7S","7D","7H","2C"]),
        best_line(&["4S","4D","4H","4C","AS","KD","2C"]),
        best_line(&["AS","2D","3H","4S","5C","KS","QH"]),
        best_line(&["AS","KS","QS","JS","TS","9S","AC"]),
        best_line(&["AS","KS","QS","JS","TS","2C"]),
        best_line(&["AS","2D","3H","4S","5C"]),
        best_line(&["AS","KS","QS","JS"]),
        best_line(&["AS","KS","QS","JS","TS","9S","8S","7S"]),
    ]
}

fn shuffle_line(seed: u64) -> String {
    let deck = shuffled_deck(seed);
    let top: Vec<Card> = deck.cards().iter().rev().take(12).copied().collect();
    let rng = Game::new(Config::new(seed)).unwrap().rng_state();
    format!(
        "shuffle|seed={}|top12={}|rng={}",
        seed,
        cards_string(&top),
        hex_u64(rng)
    )
}

fn hash_deal_lines() -> Vec<String> {
    let g0 = Game::new(Config::new(0)).unwrap();
    let g42 = Game::new(Config::new(42)).unwrap();
    let mut out = vec![shuffle_line(0), shuffle_line(42)];
    out.push(format!(
        "deal|seed=0|hole0={}|hole1={}|board={}|deck={}|rng={}|hash={}",
        cards_string(&g0.hole_cards(Seat::Zero)),
        cards_string(&g0.hole_cards(Seat::One)),
        cards_string(g0.board()),
        g0.remaining_deck().len(),
        hex_u64(g0.rng_state()),
        hex_u64(g0.state_hash())
    ));
    out.push(format!(
        "deal|seed=42|hole0={}|hole1={}|board={}|deck={}|rng={}|hash={}",
        cards_string(&g42.hole_cards(Seat::Zero)),
        cards_string(&g42.hole_cards(Seat::One)),
        cards_string(g42.board()),
        g42.remaining_deck().len(),
        hex_u64(g42.rng_state()),
        hex_u64(g42.state_hash())
    ));
    for i in 0..4 {
        let hand = i + 1;
        out.push(format!(
            "handseed|base=0|hand={}|seed={}",
            hand,
            hand_seed_for(0, hand)
        ));
    }
    for i in 0..3 {
        let hand = i + 1;
        out.push(format!(
            "handseed|base=42|hand={}|seed={}",
            hand,
            hand_seed_for(42, hand)
        ));
    }
    let actions = [
        Action::Call,
        Action::Check,
        Action::Check,
        Action::Check,
        Action::Check,
        Action::Check,
        Action::Check,
        Action::Check,
    ];
    let (ls1, _) = run_actions("deal0", Vec::new(), g0, &actions);
    out.extend(ls1);
    let deck42 = shuffled_deck(42);
    let g_perm = Game::from_permutation(Config::new(42), deck42.cards()).unwrap();
    out.push(format!(
        "replay|seed=42|from_permutation_equal={}|hash={}",
        bool_str(g_perm == g42),
        hex_u64(g_perm.state_hash())
    ));
    out
}

const SAMPLE_TOP: &[&str] = &[
    "2C", "3D", "4H", "5S", "6C", "7D", "8H", "9S", "TC", "JD", "QH", "KS",
];
const ROYAL_TOP: &[&str] = &[
    "AS", "2C", "KS", "3D", "4H", "QS", "JS", "TS", "5H", "7H", "6H", "8D",
];
const ALLIN_TOP: &[&str] = &[
    "AS", "KD", "AC", "KC", "2C", "2H", "3D", "4S", "5C", "7C", "6C", "9H",
];
const SPLIT_TOP: &[&str] = &[
    "2C", "4C", "3D", "5D", "6H", "TC", "JD", "QH", "7S", "KS", "8C", "AC",
];

fn scenario_betting_lines() -> Vec<String> {
    let mut all = Vec::new();

    // Pure checking and betting to a split pot (sample deck).
    let g_a = game_with_top(Config::new(5), SAMPLE_TOP);
    let (mut ls_a, g_af) = run_actions(
        "bet-sample",
        Vec::new(),
        g_a,
        &[
            Action::Call,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Bet,
            Action::Call,
            Action::Bet,
            Action::Call,
        ],
    );
    ls_a.push(state_line("bet-sample-final", &g_af));
    all.extend(ls_a);

    // Raise cap preflop and flop with capped rejects.
    let g_b = game_with_top(Config::new(3), SAMPLE_TOP);
    let (mut ls_b, g_b1) = run_actions(
        "cap",
        Vec::new(),
        g_b,
        &[Action::Raise, Action::Raise, Action::Raise],
    );
    ls_b.extend(reject_apply("cap-reject-raise", &g_b1, Action::Raise));
    let (mut ls_b2, g_b2) = run_actions(
        "cap",
        ls_b,
        g_b1,
        &[
            Action::Call,
            Action::Bet,
            Action::Raise,
            Action::Raise,
            Action::Raise,
        ],
    );
    ls_b2.extend(reject_apply("cap-reject-raise2", &g_b2, Action::Raise));
    let (ls_b3, _) = run_actions("cap", ls_b2, g_b2, &[Action::Call]);
    all.extend(ls_b3);

    // Preflop fold and rotation with explicit and derived seeds.
    let g_c = Game::new(Config::new(0)).unwrap();
    let (ls_c, g_c1) = run_actions("fold-pre", Vec::new(), g_c, &[Action::Fold]);
    let (ls_c, g_c2) = run_actions("fold-pre", ls_c, g_c1, &[Action::NextHand, Action::Fold]);
    let (ls_c, _) = run_actions("fold-pre", ls_c, g_c2, &[Action::NextHand]);
    all.extend(ls_c);

    // Postflop bet-fold refund.
    let g_d = game_with_top(Config::new(5), SAMPLE_TOP);
    let (ls_d, _) = run_actions(
        "fold-flop",
        Vec::new(),
        g_d,
        &[Action::Call, Action::Check, Action::Bet, Action::Fold],
    );
    all.extend(ls_d);

    // Equal blinds preflop option.
    let g_e = game_with_top(cfg_stack(cfg_blinds(Config::new(4), 1, 1), 20), SAMPLE_TOP);
    let (ls_e, _) = run_actions(
        "equal-blinds",
        Vec::new(),
        g_e,
        &[Action::Check, Action::Raise, Action::Call],
    );
    all.extend(ls_e);

    // Cap = 1 scenario.
    let g_f = game_with_top(cfg_cap(Config::new(2), 1), SAMPLE_TOP);
    let mut ls_f = vec![state_line("cap1-0", &g_f)];
    ls_f.extend(reject_apply("cap1-reject-open-raise", &g_f, Action::Raise));
    let (ls_f, g_f1) = run_actions(
        "cap1",
        ls_f,
        g_f,
        &[Action::Call, Action::Check, Action::Bet],
    );
    let mut ls_f = ls_f;
    ls_f.extend(reject_apply("cap1-reject-raise", &g_f1, Action::Raise));
    let (ls_f, _) = run_actions(
        "cap1",
        ls_f,
        g_f1,
        &[
            Action::Call,
            Action::Check,
            Action::Check,
            Action::Bet,
            Action::Call,
        ],
    );
    all.extend(ls_f);

    // All-in full raises, runout, showdown, and match-over rejects.
    let config_all_in = cfg_bets(cfg_blinds(cfg_stack(Config::new(1), 6), 1, 2), 2, 4);
    let g_g = game_with_top(config_all_in, ALLIN_TOP);
    let (mut ls_g, g_g1) = run_actions(
        "allin",
        Vec::new(),
        g_g,
        &[Action::Raise, Action::Raise, Action::Call],
    );
    ls_g.extend(reject_apply("allin-reject-next", &g_g1, Action::NextHand));
    ls_g.extend(reject_apply("allin-reject-fold", &g_g1, Action::Fold));
    ls_g.extend(reject_start("allin-reject-start", &g_g1, 99));
    ls_g.extend(reject_apply_as(
        "allin-reject-next-as",
        &g_g1,
        Seat::One,
        Action::NextHand,
    ));
    all.extend(ls_g);

    // Short all-in call refund across two hands.
    let config_short = cfg_bets(cfg_blinds(cfg_stack(Config::new(8), 5), 1, 2), 2, 4);
    let g_h = game_with_top(config_short, SAMPLE_TOP);
    let (mut ls_h, g_h1) = run_actions("short", Vec::new(), g_h, &[Action::Fold]);
    let mut g_h3 = g_h1.clone();
    let _ = g_h3.start_next_hand(9).unwrap();
    ls_h.push("step|short-start2|action=start_next_hand|event=start_next_hand".to_string());
    ls_h.push(state_line("short-2", &g_h3));
    let (mut ls_h, g_h4) = run_actions(
        "short2",
        ls_h,
        g_h3,
        &[
            Action::Call,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Bet,
            Action::Call,
        ],
    );
    ls_h.push(state_line("short-final", &g_h4));
    all.extend(ls_h);

    // Tie split pot.
    let g_i = game_with_top(Config::new(13), SPLIT_TOP);
    let (mut ls_i, g_if) = run_actions(
        "split",
        Vec::new(),
        g_i,
        &[
            Action::Call,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Check,
        ],
    );
    ls_i.push(state_line("split-final", &g_if));
    all.extend(ls_i);

    all
}

fn reject_scenario_lines() -> Vec<String> {
    let config = Config::new(17);
    let g0 = Game::new(config).unwrap();
    let mut ls = vec![state_line("reject-initial", &g0)];
    ls.extend(reject_apply_as(
        "wrong-player-call",
        &g0,
        Seat::One,
        Action::Call,
    ));
    ls.extend(reject_apply("illegal-bet", &g0, Action::Bet));
    ls.extend(reject_apply("illegal-check", &g0, Action::Check));
    ls.extend(reject_apply("next-in-progress", &g0, Action::NextHand));
    ls.extend(reject_start("start-in-progress", &g0, 55));
    ls.extend(reject_apply_as(
        "as-next-in-progress",
        &g0,
        Seat::One,
        Action::NextHand,
    ));
    let mut g1 = g0.clone();
    g1.apply(Action::Call).unwrap();
    ls.push(state_line("reject-after-call", &g1));
    ls.extend(reject_apply_as(
        "wrong-player-check",
        &g1,
        Seat::Zero,
        Action::Check,
    ));
    ls.extend(reject_apply("illegal-bet-preflop", &g1, Action::Bet));
    let mut g2 = g1.clone();
    g2.apply(Action::Check).unwrap();
    ls.push(state_line("reject-flop", &g2));
    ls.extend(reject_apply("illegal-call-postflop", &g2, Action::Call));
    ls.extend(reject_apply("illegal-raise-postflop", &g2, Action::Raise));
    let mut g3 = g2.clone();
    g3.apply(Action::Bet).unwrap();
    ls.extend(reject_apply("illegal-check-facing-bet", &g3, Action::Check));
    ls.extend(reject_apply("illegal-bet-facing-bet", &g3, Action::Bet));
    let mut g4 = g3.clone();
    g4.apply(Action::Fold).unwrap();
    ls.push(state_line("reject-complete", &g4));
    ls.extend(reject_apply("complete-check", &g4, Action::Check));
    ls.extend(reject_apply_as(
        "complete-as-fold",
        &g4,
        Seat::One,
        Action::Fold,
    ));

    ls.extend(config_error_check(
        "new-cap0",
        Game::new(cfg_cap(Config::new(0), 0)),
    ));
    let short_deck: Vec<Card> = (0..24u8).map(|i| Card::from_index(i).unwrap()).collect();
    ls.extend(setup_error_check(
        "short-deck",
        Game::from_permutation(Config::new(0), &short_deck),
    ));
    let dup_deck = vec![card_of("AS"); 52];
    ls.extend(setup_error_check(
        "duplicate-deck",
        Game::from_permutation(Config::new(0), &dup_deck),
    ));
    let len_two = cards_of_codes(&["AS", "KS"]);
    ls.extend(setup_error_check(
        "length-two",
        Game::from_permutation(Config::new(0), &len_two),
    ));
    let full_deck: Vec<Card> = (0..52u8).map(|i| Card::from_index(i).unwrap()).collect();
    ls.extend(setup_error_check(
        "invalid-config-deck",
        Game::from_permutation(cfg_blinds(Config::new(0), 3, 2), &full_deck),
    ));
    ls
}

fn hole_view_str(views: &[HoleCardView; 2]) -> String {
    match views {
        [HoleCardView::Visible(c0), HoleCardView::Visible(c1)] => format!("visible:{},{}", c0, c1),
        _ => "hidden,hidden".to_string(),
    }
}

fn opt_card_str(c: Option<Card>) -> String {
    match c {
        None => "-".to_string(),
        Some(x) => x.to_string(),
    }
}

fn masked_result_str(r: &Option<MaskedResult>) -> String {
    match r {
        None => "-".to_string(),
        Some(mr) => {
            let vv = match mr.viewer_hand_value {
                None => "-".to_string(),
                Some(v) => value_str(v),
            };
            let winner = if mr.awards[0] > 0 && mr.awards[1] == 0 {
                "0"
            } else if mr.awards[1] > 0 && mr.awards[0] == 0 {
                "1"
            } else {
                "-"
            };
            let split = mr.awards[0] > 0 && mr.awards[1] > 0;
            format!(
                "hand={},pot={},awards={}:{},folded={},showdown={},winners={}:{},odd={},winner={},split={},viewer_value={}",
                mr.hand_number,
                mr.pot,
                mr.awards[0],
                mr.awards[1],
                opt_seat_str(mr.folded),
                bool_str(mr.is_showdown),
                bool_str(mr.winners[0]),
                bool_str(mr.winners[1]),
                opt_seat_str(mr.odd_chip),
                winner,
                bool_str(split),
                vv
            )
        }
    }
}

fn view_line(label: &str, v: &MaskedView) -> String {
    let slots = v
        .board
        .iter()
        .map(|c| opt_card_str(*c))
        .collect::<Vec<_>>()
        .join(",");
    let opp = v.opponent_hole_cards();
    let s0 = v.seat_hole_cards(Seat::Zero);
    let s1 = v.seat_hole_cards(Seat::One);
    format!(
        "view|{}|viewer={}|hand={}|street={}|phase={}|button={}|blinds={}/{}|bets={}/{}|cap={}|board_len={}|slots={}|viewer_hole={},{}|opp_count={}|opp_cards={}|seat0_cards={}|seat1_cards={}|stacks={},{}|committed={},{}|street_committed={},{}|pot={}|current_bet={}|to_call={}|bet_units={}|player={}|legal={}|viewer_legal={}|complete={}|match_over={}|match_winner={}|result={}",
        label,
        v.viewer.index(),
        v.hand_number,
        street_name(v.street),
        phase_str(v.phase),
        v.button.index(),
        v.small_blind,
        v.big_blind,
        v.small_bet,
        v.big_bet,
        v.max_raises,
        v.board_len,
        slots,
        v.viewer_hole_cards[0],
        v.viewer_hole_cards[1],
        v.opponent_hole_count,
        hole_view_str(&opp),
        hole_view_str(&s0),
        hole_view_str(&s1),
        v.stacks[0],
        v.stacks[1],
        v.committed[0],
        v.committed[1],
        v.street_committed[0],
        v.street_committed[1],
        v.pot,
        v.current_bet,
        v.to_call,
        v.bet_units,
        opt_seat_str(v.current_player),
        actions_str(&v.legal_actions),
        actions_str(&v.viewer_legal_actions()),
        bool_str(v.is_hand_complete),
        bool_str(v.is_match_over),
        opt_seat_str(v.match_winner),
        masked_result_str(&v.hand_result)
    )
}

fn masked_lines() -> Vec<String> {
    let config = Config::new(0xDEAD_BEEF_CAFE_BABE);
    let g0 = game_with_top(config, ROYAL_TOP);
    let v0 = g0.masked_view(Seat::Zero);
    let v1 = g0.masked_view(Seat::One);
    let mut ls = vec![
        view_line("preflop-view0", &v0),
        view_line("preflop-view1", &v1),
    ];
    let mut g1 = g0.clone();
    g1.apply(Action::Call).unwrap();
    g1.apply(Action::Check).unwrap();
    let vf0 = g1.masked_view(Seat::Zero);
    let vf1 = g1.masked_view(Seat::One);
    ls.push(view_line("flop-view0", &vf0));
    ls.push(view_line("flop-view1", &vf1));
    let (_, g_done) = run_actions(
        "masked",
        Vec::new(),
        g1,
        &[
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Check,
            Action::Check,
        ],
    );
    let vd0 = g_done.masked_view(Seat::Zero);
    let vd1 = g_done.masked_view(Seat::One);
    ls.push(view_line("done-view0", &vd0));
    ls.push(view_line("done-view1", &vd1));
    ls.extend(outcome_lines("masked-done", &g_done));
    ls
}

fn priority_actions() -> [Action; 5] {
    [
        Action::Raise,
        Action::Bet,
        Action::Call,
        Action::Check,
        Action::Fold,
    ]
}

fn pick_policy(g: &Game) -> Option<Action> {
    if g.is_hand_complete() {
        if g.is_match_over() {
            None
        } else {
            Some(Action::NextHand)
        }
    } else {
        let legal = g.legal_actions();
        priority_actions().into_iter().find(|a| legal.contains(*a))
    }
}

fn run_session(
    mut fuel: u32,
    mut g: Game,
    mut i: u32,
    mut lines: Vec<String>,
) -> (Vec<String>, Game) {
    loop {
        if fuel == 0 {
            lines.push(state_line(&format!("session-cap-{}", i), &g));
            return (lines, g);
        }
        match pick_policy(&g) {
            None => {
                lines.push(format!(
                    "session|end|step={}|hand={}|match_over={}|winner={}|stacks={},{}|hash={}",
                    i,
                    g.hand_number(),
                    bool_str(g.is_match_over()),
                    opt_seat_str(g.match_winner()),
                    g.stack(Seat::Zero),
                    g.stack(Seat::One),
                    hex_u64(g.state_hash())
                ));
                return (lines, g);
            }
            Some(action) => {
                let res = g.apply(action);
                match res {
                    Err(r) => {
                        lines.push(format!(
                            "session|step={}|hand={}|action={}|error={}|hash={}",
                            i,
                            g.hand_number(),
                            action.name(),
                            reject_str(r),
                            hex_u64(g.state_hash())
                        ));
                        return (lines, g);
                    }
                    Ok(e) => {
                        lines.push(format!(
                            "session|step={}|hand={}|action={}|event={}|stacks={},{}|pot={}|complete={}|match_over={}|hash={}",
                            i,
                            g.hand_number(),
                            action.name(),
                            event_string(&e),
                            g.stack(Seat::Zero),
                            g.stack(Seat::One),
                            g.pot(),
                            bool_str(g.is_hand_complete()),
                            bool_str(g.is_match_over()),
                            hex_u64(g.state_hash())
                        ));
                        if g.is_hand_complete() {
                            lines.extend(outcome_lines(
                                &format!("session-hand-{}", g.hand_number()),
                                &g,
                            ));
                        }
                    }
                }
            }
        }
        fuel -= 1;
        i += 1;
    }
}

fn session_lines() -> Vec<String> {
    let config = cfg_bets(cfg_blinds(cfg_stack(Config::new(123), 20), 1, 2), 2, 4);
    let g0 = Game::new(config).unwrap();
    let (mut ls, gf) = run_session(120, g0.clone(), 0, vec![state_line("session-start", &g0)]);
    ls.push(state_line("session-final", &gf));
    ls
}

fn build_report() -> Vec<String> {
    let mut out = vec![
        "# ldlt-poker conformance report".to_string(),
        "meta|state_hash_version=1".to_string(),
        "meta|defaults|stack=200|sb=1|bb=2|sbet=1|bbet=2|cap=4".to_string(),
        "# config".to_string(),
    ];
    out.extend(config_lines());
    out.push("# evaluator".to_string());
    out.extend(eval_lines());
    out.push("# shuffle and hash".to_string());
    out.extend(hash_deal_lines());
    out.push("# betting".to_string());
    out.extend(scenario_betting_lines());
    out.push("# rejects".to_string());
    out.extend(reject_scenario_lines());
    out.push("# masked views".to_string());
    out.extend(masked_lines());
    out.push("# session".to_string());
    out.extend(session_lines());
    out
}

fn main() {
    println!("{}", build_report().join("\n"));
}
