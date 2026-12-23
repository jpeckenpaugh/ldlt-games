//! Rust/Lean differential conformance oracle for `ldlt-blackjack`.
//!
//! Emits the canonical report compared byte-for-byte with `Main.lean`.
//! Covers RNG/shuffle golden vectors, card/hand values, config validation,
//! golden deals/hashes, scripted hit/stand/double/next-hand sequences,
//! naturals, busts, S17/H17, cut-card and mid-hand reshuffles, rejects,
//! masked views, determinism/sensitivity, multi-deck fixtures, and bounded
//! seeded sweeps.

use ldlt_blackjack::{
    card_value, hand_value, Action, ConfigError, DealerRule, Event, Game, GameConfig, Hand,
    HandValue, Outcome, Reject, Shoe, Status,
};
use ldlt_rng::SplitMix64;

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn hex_u64(v: u64) -> String {
    format!("0x{v:016x}")
}

fn status_str(s: Status) -> &'static str {
    match s {
        Status::PlayerTurn => "player_turn",
        Status::Settled => "settled",
    }
}

fn outcome_str(o: Outcome) -> &'static str {
    match o {
        Outcome::PlayerBlackjack => "player_blackjack",
        Outcome::PlayerWin => "player_win",
        Outcome::Push => "push",
        Outcome::DealerWin => "dealer_win",
        Outcome::DealerBlackjack => "dealer_blackjack",
    }
}

fn outcome_opt(o: Option<Outcome>) -> String {
    match o {
        None => "none".to_string(),
        Some(x) => outcome_str(x).to_string(),
    }
}

fn action_str(a: Action) -> &'static str {
    match a {
        Action::Hit => "hit",
        Action::Stand => "stand",
        Action::DoubleDown => "double_down",
        Action::NextHand => "next_hand",
    }
}

fn reject_str(r: Reject) -> &'static str {
    match r {
        Reject::HandInProgress => "hand_in_progress",
        Reject::HandOver => "hand_over",
        Reject::DoubleDownNotAllowed => "double_down_not_allowed",
        Reject::CannotDouble => "cannot_double",
    }
}

fn dealer_rule_str(r: DealerRule) -> &'static str {
    match r {
        DealerRule::StandsOnSoft17 => "S17",
        DealerRule::HitsSoft17 => "H17",
    }
}

fn config_error_str(e: ConfigError) -> String {
    match e {
        ConfigError::DecksOutOfRange(d) => format!("decks_out_of_range({d})"),
        ConfigError::CutCardExceedsShoe {
            cut_card,
            shoe_cards,
        } => format!("cut_card_exceeds_shoe({cut_card},{shoe_cards})"),
    }
}

fn action_list(actions: &[Action]) -> String {
    if actions.is_empty() {
        "-".to_string()
    } else {
        actions
            .iter()
            .map(|a| action_str(*a))
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn cards_str(cards: &[ldlt_cards::Card]) -> String {
    if cards.is_empty() {
        "-".to_string()
    } else {
        cards
            .iter()
            .map(|c| c.index().to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn hv_str(v: HandValue) -> String {
    format!("{}/{}", v.total, if v.soft { "soft" } else { "hard" })
}

fn event_str(e: Event) -> String {
    match e {
        Event::Hit {
            card,
            hand_value,
            outcome,
        } => format!(
            "hit card={} value={} outcome={}",
            card.index(),
            hv_str(hand_value),
            outcome_opt(outcome)
        ),
        Event::Stand { outcome } => format!("stand outcome={}", outcome_str(outcome)),
        Event::Double {
            card,
            hand_value,
            outcome,
        } => format!(
            "double card={} value={} outcome={}",
            card.index(),
            hv_str(hand_value),
            outcome_str(outcome)
        ),
        Event::NextHand {
            hand_number,
            reshuffled,
            shoe_remaining,
            outcome,
        } => format!(
            "next_hand number={hand_number} reshuffled={} remaining={shoe_remaining} outcome={}",
            bool_str(reshuffled),
            outcome_opt(outcome)
        ),
    }
}

fn state_key(g: &Game) -> String {
    format!(
        "hn={}|st={}|oc={}|p={}|pd={}|d={}|dd={}|shoe={}|rs={}|legal={}|rng={}|hash={}",
        g.hand_number(),
        status_str(g.status()),
        outcome_opt(g.outcome()),
        cards_str(g.player_hand().cards()),
        bool_str(g.player_hand().is_doubled()),
        cards_str(g.dealer_hand().cards()),
        bool_str(g.dealer_hand().is_doubled()),
        g.shoe_remaining(),
        g.shoe_reshuffles(),
        action_list(g.legal_actions().as_slice()),
        hex_u64(g.rng_state()),
        hex_u64(g.state_hash()),
    )
}

fn view_debug_visible(v: &ldlt_blackjack::PlayerView) -> String {
    format!(
        "PlayerView {{ status: {:?}, player_hand: Hand {{ cards: {:?}, doubled: {} }}, dealer_upcard: Card({}), dealer_card_count: {}, shoe_remaining: {}, outcome: {:?}, legal_actions: {:?} }}",
        v.status(),
        v.player_hand().cards(),
        v.player_hand().is_doubled(),
        v.dealer_upcard().index(),
        v.dealer_card_count(),
        v.shoe_remaining(),
        v.outcome(),
        v.legal_actions()
    )
}

fn view_key(v: &ldlt_blackjack::PlayerView) -> String {
    format!(
        "st={}|p={}|pd={}|up={}|dc={}|hidden={}|shoe={}|oc={}|legal={}",
        status_str(v.status()),
        cards_str(v.player_hand().cards()),
        bool_str(v.player_hand().is_doubled()),
        v.dealer_upcard().index(),
        v.dealer_card_count(),
        v.dealer_hidden_count(),
        v.shoe_remaining(),
        outcome_opt(v.outcome()),
        action_list(v.legal_actions().as_slice()),
    )
}

fn perform(g: &Game, a: Action) -> (Game, Result<Event, Reject>, bool) {
    let before = g.clone();
    let mut next = g.clone();
    let res = next.apply(a);
    let unchanged = next == before;
    (next, res, unchanged)
}

fn step_info(g: &Game, a: Action) -> (Game, String) {
    let (next, res, unchanged) = perform(g, a);
    let text = match res {
        Ok(ev) => format!(
            "action={} result=ok event={} unchanged={} state={}",
            action_str(a),
            event_str(ev),
            bool_str(unchanged),
            state_key(&next)
        ),
        Err(r) => format!(
            "action={} result=err reject={} unchanged={} state={}",
            action_str(a),
            reject_str(r),
            bool_str(unchanged),
            state_key(&next)
        ),
    };
    (next, text)
}

fn fnv_step(h: u64, byte: u8) -> u64 {
    let mut x = h ^ u64::from(byte);
    x = x.wrapping_mul(0x100000001b3);
    x
}

fn fnv_line(h: u64, line: &str) -> u64 {
    let mut acc = h;
    for b in line.as_bytes() {
        acc = fnv_step(acc, *b);
    }
    fnv_step(acc, b'\n')
}

fn fnv_offset() -> u64 {
    0xcbf29ce484222325
}

fn push_section(lines: &mut Vec<String>, title: &str) {
    lines.push(format!("section {title}"));
}

fn rng_section(lines: &mut Vec<String>) {
    push_section(lines, "rng");
    for &seed in &[0u64, 42u64] {
        let mut rng = SplitMix64::new(seed);
        let vals: Vec<String> = (0..5).map(|_| hex_u64(rng.next_u64())).collect();
        lines.push(format!(
            "rng next_u64 seed={seed} values={} state={}",
            vals.join(","),
            hex_u64(rng.state())
        ));
    }
    for &(seed, bound) in &[(0u64, 6u64), (42, 52), (7, 2)] {
        let mut rng = SplitMix64::new(seed);
        let vals: Vec<String> = (0..10)
            .map(|_| rng.next_bounded(bound).to_string())
            .collect();
        lines.push(format!(
            "rng next_bounded seed={seed} bound={bound} values={} state={}",
            vals.join(","),
            hex_u64(rng.state())
        ));
    }
    let mut rng = SplitMix64::new(1);
    let v = rng.next_bounded(1);
    let s = rng.next_u64();
    lines.push(format!(
        "rng bound_one seed=1 value={v} next={} state={}",
        hex_u64(s),
        hex_u64(rng.state())
    ));
}

fn shoe_section(lines: &mut Vec<String>) {
    push_section(lines, "shoe");
    for decks in 1u8..=8 {
        for &seed in &[0u64, 42u64] {
            let mut rng = SplitMix64::new(seed);
            let shoe = Shoe::new(decks, &mut rng).unwrap();
            let cards = shoe.cards();
            let len = cards.len();
            let head = cards_str(&cards[..8.min(len)]);
            let tail = cards_str(&cards[len.saturating_sub(8)..]);
            let mut counts = [0u32; 52];
            for c in cards {
                counts[c.index() as usize] += 1;
            }
            let counts_ok = counts.iter().all(|&c| c == u32::from(decks));
            let mut drawn_copy = shoe.clone();
            let drawn: Vec<u8> = (0..5).map(|_| drawn_copy.draw().unwrap().index()).collect();
            let drawn_s = drawn
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(",");
            lines.push(format!(
                "shoe decks={decks} seed={seed} len={len} rng={} head={head} tail={tail} drawn={drawn_s} remaining={} counts_ok={}",
                hex_u64(rng.state()),
                drawn_copy.len(),
                bool_str(counts_ok)
            ));
        }
    }
}

fn hand_section(lines: &mut Vec<String>) {
    push_section(lines, "hands");
    let values: Vec<String> = (0..52u8)
        .map(|i| card_value(ldlt_cards::Card::from_index(i).unwrap()).to_string())
        .collect();
    lines.push(format!("card_values values={}", values.join(",")));

    let examples: &[(&str, &[u8])] = &[
        ("empty", &[]),
        ("ten_seven", &[8, 5]),
        ("ace_six", &[12, 4]),
        ("ace_six_ten", &[12, 4, 8]),
        ("ace_king", &[12, 11]),
        ("ace_ace", &[12, 25]),
        ("ace_ace_nine", &[12, 25, 7]),
        ("ace_ace_nine_five", &[12, 25, 7, 3]),
        ("ace_ace_ace_eight", &[12, 25, 38, 6]),
        ("ace_ace_ace_ace_ten", &[12, 25, 38, 51, 8]),
        ("ace_ace_ace_ace_seven", &[12, 25, 38, 51, 5]),
        ("ace_ace_ace_ace_eight", &[12, 25, 38, 51, 6]),
        ("ten_ten_two", &[8, 21, 0]),
        ("three_card_21", &[8, 4, 3]),
    ];
    for &(name, idxs) in examples {
        let cards: Vec<ldlt_cards::Card> = idxs
            .iter()
            .map(|&i| ldlt_cards::Card::from_index(i).unwrap())
            .collect();
        let hand = Hand::from_cards(&cards).unwrap();
        let v = hand.value();
        let hv_direct = hand_value(&cards);
        lines.push(format!(
            "hand name={name} cards={} total={} soft={} direct_total={} direct_soft={} is21={} bust={} blackjack={}",
            cards_str(&cards),
            v.total,
            bool_str(v.is_soft()),
            hv_direct.total,
            bool_str(hv_direct.is_soft()),
            bool_str(v.is_21()),
            bool_str(hand.is_bust()),
            bool_str(hand.is_blackjack())
        ));
    }
}

fn config_section(lines: &mut Vec<String>) {
    push_section(lines, "config");
    let cases: &[(&str, u8, u16)] = &[
        ("decks0", 0, 26),
        ("decks1", 1, 26),
        ("decks2", 2, 26),
        ("decks8", 8, 416),
        ("decks9", 9, 26),
        ("cut_1_53", 1, 53),
        ("cut_8_417", 8, 417),
        ("cut_8_416", 8, 416),
    ];
    for &(name, decks, cut) in cases {
        let cfg = GameConfig::new(0).with_decks(decks).with_cut_card(cut);
        let res = match cfg.validate() {
            Ok(()) => "ok".to_string(),
            Err(e) => format!("err:{}", config_error_str(e)),
        };
        lines.push(format!(
            "config validate name={name} decks={decks} cut={cut} result={res}"
        ));
        let new_res = match Game::new(cfg) {
            Ok(g) => format!("ok hash={}", hex_u64(g.state_hash())),
            Err(e) => format!("err:{}", config_error_str(e)),
        };
        lines.push(format!(
            "config new name={name} decks={decks} cut={cut} result={new_res}"
        ));
    }
    let rule_cfg = GameConfig::new(0).with_dealer_rule(DealerRule::HitsSoft17);
    lines.push(format!(
        "config meta default_rule={} h17_rule={} default_double={} default_cut={}",
        dealer_rule_str(GameConfig::new(0).dealer_rule()),
        dealer_rule_str(rule_cfg.dealer_rule()),
        bool_str(GameConfig::new(0).allow_double_down()),
        GameConfig::new(0).cut_card()
    ));
}

fn goldens_section(lines: &mut Vec<String>) {
    push_section(lines, "goldens");
    let g0 = Game::new(GameConfig::new(0)).unwrap();
    lines.push(format!("game label=seed0_default {}", state_key(&g0)));
    let (g1, info) = step_info(&g0, Action::Hit);
    lines.push(format!("step label=seed0_hit {info}"));
    lines.push(format!("game label=seed0_after_hit {}", state_key(&g1)));

    let g42 = Game::new(GameConfig::new(42).with_decks(2).with_cut_card(26)).unwrap();
    lines.push(format!(
        "game label=seed42_decks2_cut26 {}",
        state_key(&g42)
    ));

    for decks in 1u8..=8 {
        let g = Game::new(GameConfig::new(42).with_decks(decks).with_cut_card(26)).unwrap();
        lines.push(format!(
            "game label=multi_decks_{decks} decks={decks} seed=42 cut=26 {}",
            state_key(&g)
        ));
    }
}

fn fixtures_section(lines: &mut Vec<String>) {
    push_section(lines, "fixtures");

    // Seed 20 player natural.
    let g20 = Game::new(GameConfig::new(20)).unwrap();
    lines.push(format!(
        "fixture name=player_natural seed=20 {}",
        state_key(&g20)
    ));
    // Seed 30 dealer natural.
    let g30 = Game::new(GameConfig::new(30)).unwrap();
    lines.push(format!(
        "fixture name=dealer_natural seed=30 {}",
        state_key(&g30)
    ));
    // Seed 235 both natural push.
    let g235 = Game::new(GameConfig::new(235)).unwrap();
    lines.push(format!(
        "fixture name=both_natural_push seed=235 {}",
        state_key(&g235)
    ));

    // Stand win/loss/push fixtures.
    for &(name, seed) in &[
        ("stand_win", 1u64),
        ("stand_loss", 0u64),
        ("stand_push", 25u64),
    ] {
        let g = Game::new(GameConfig::new(seed)).unwrap();
        let (_next, info) = step_info(&g, Action::Stand);
        lines.push(format!("fixture name={name} seed={seed} {info}"));
    }

    // Seed 9 soft player hand.
    let g9 = Game::new(GameConfig::new(9)).unwrap();
    lines.push(format!(
        "fixture name=player_soft seed=9 value={} {}",
        hv_str(g9.player_hand().value()),
        state_key(&g9)
    ));

    // Double win on seed 0, double bust on seed 3.
    let gd = Game::new(GameConfig::new(0)).unwrap();
    let (_g, info) = step_info(&gd, Action::DoubleDown);
    lines.push(format!("fixture name=double_win seed=0 {info}"));
    let gb = Game::new(GameConfig::new(3)).unwrap();
    let (_g, info) = step_info(&gb, Action::DoubleDown);
    lines.push(format!("fixture name=double_bust seed=3 {info}"));

    // Hit-to-bust sequence on seed 2.
    let mut g = Game::new(GameConfig::new(2)).unwrap();
    let mut step = 0usize;
    while g.status() == Status::PlayerTurn {
        let (ng, info) = step_info(&g, Action::Hit);
        lines.push(format!("fixture name=hit_bust seed=2 step={step} {info}"));
        g = ng;
        step += 1;
        if step > 16 {
            break;
        }
    }
    lines.push(format!(
        "fixture name=hit_bust_final seed=2 steps={step} dealer_len={} {}",
        g.dealer_hand().len(),
        state_key(&g)
    ));

    // S17 / H17 on seed 239 (dealer initial soft 17).
    for &(name, rule) in &[
        ("s17_soft17", DealerRule::StandsOnSoft17),
        ("h17_soft17", DealerRule::HitsSoft17),
    ] {
        let cfg = GameConfig::new(239).with_dealer_rule(rule);
        let g = Game::new(cfg).unwrap();
        let (_ng, info) = step_info(&g, Action::Stand);
        let mut ng = g.clone();
        ng.apply(Action::Stand).unwrap();
        lines.push(format!(
            "fixture name={name} seed=239 rule={} {} dealer_len={} dealer_value={} final={}",
            dealer_rule_str(rule),
            info,
            ng.dealer_hand().len(),
            hv_str(ng.dealer_hand().value()),
            state_key(&ng)
        ));
    }
    // H17 stops after soft 17 becomes hard 17 (seed 13).
    let cfg13 = GameConfig::new(13).with_dealer_rule(DealerRule::HitsSoft17);
    let g13 = Game::new(cfg13).unwrap();
    let mut ng13 = g13.clone();
    ng13.apply(Action::Stand).unwrap();
    lines.push(format!(
        "fixture name=h17_hard17 seed=13 rule=H17 dealer_len={} dealer_value={} final={}",
        ng13.dealer_hand().len(),
        hv_str(ng13.dealer_hand().value()),
        state_key(&ng13)
    ));
}

fn rejections_section(lines: &mut Vec<String>) {
    push_section(lines, "rejections");

    // NextHand / start_next_hand / new_hand before settlement.
    let g0 = Game::new(GameConfig::new(0)).unwrap();
    let before = g0.clone();
    let mut r1 = g0.clone();
    let e1 = r1.apply(Action::NextHand);
    lines.push(format!(
        "reject name=next_hand_early result={} unchanged={} {}",
        match e1 {
            Ok(ev) => format!("ok event={}", event_str(ev)),
            Err(r) => format!("err reject={}", reject_str(r)),
        },
        bool_str(r1 == before),
        state_key(&r1)
    ));
    let mut r2 = g0.clone();
    let e2 = r2.start_next_hand();
    lines.push(format!(
        "reject name=start_next_hand_early result={} unchanged={} {}",
        match e2 {
            Ok(ev) => format!("ok event={}", event_str(ev)),
            Err(r) => format!("err reject={}", reject_str(r)),
        },
        bool_str(r2 == before),
        state_key(&r2)
    ));
    let mut r3 = g0.clone();
    let e3 = r3.new_hand();
    lines.push(format!(
        "reject name=new_hand_early result={} unchanged={} {}",
        match e3 {
            Ok(ev) => format!("ok event={}", event_str(ev)),
            Err(r) => format!("err reject={}", reject_str(r)),
        },
        bool_str(r3 == before),
        state_key(&r3)
    ));

    // Seed 0 sequence: Hit settles, then player actions reject HandOver,
    // NextHand deals the second hand.
    let mut g = g0.clone();
    for a in [
        Action::Hit,
        Action::Hit,
        Action::Stand,
        Action::DoubleDown,
        Action::NextHand,
    ] {
        let (ng, info) = step_info(&g, a);
        lines.push(format!("step label=seed0_settle {info}"));
        g = ng;
    }

    // Double disabled: legal actions omit DoubleDown, reject disallowed, and
    // settled rejection order reports HandOver before DoubleDownNotAllowed.
    let gdis = Game::new(GameConfig::new(0).with_double_down(false)).unwrap();
    lines.push(format!(
        "reject name=double_disabled_legal seed=0 legal={} {}",
        action_list(gdis.legal_actions().as_slice()),
        state_key(&gdis)
    ));
    let (gdis1, info) = step_info(&gdis, Action::DoubleDown);
    lines.push(format!("reject name=double_disabled {info}"));
    let (gdis2, info) = step_info(&gdis1, Action::Hit);
    lines.push(format!("reject name=double_disabled_hit {info}"));
    let (_gdis3, info) = step_info(&gdis2, Action::DoubleDown);
    lines.push(format!("reject name=double_disabled_after_settled {info}"));

    // Double after a non-settling hit on seed 2 rejects CannotDouble.
    let g2 = Game::new(GameConfig::new(2)).unwrap();
    let (g2a, info) = step_info(&g2, Action::Hit);
    lines.push(format!("reject name=after_hit_setup {info}"));
    let (_g2b, info) = step_info(&g2a, Action::DoubleDown);
    lines.push(format!("reject name=double_after_hit {info}"));
}

fn cut_trace(
    lines: &mut Vec<String>,
    name: &str,
    seed: u64,
    decks: u8,
    cut: u16,
    max_hands: u32,
    emit_full: bool,
) {
    let cfg = GameConfig::new(seed).with_decks(decks).with_cut_card(cut);
    let mut g = Game::new(cfg).unwrap();
    let mut digest = fnv_offset();
    let mut actions = 0usize;
    let mut saw_reshuffle_event = false;
    let mut first_reshuffle: Option<(u32, u16)> = None;

    while g.hand_number() <= max_hands {
        let mut guard = 0usize;
        while g.status() == Status::PlayerTurn {
            let total = g.player_hand().value().total;
            let a = if total < 17 {
                Action::Hit
            } else {
                Action::Stand
            };
            let (ng, info) = step_info(&g, a);
            let line = format!("trace {name} hand={} {info}", g.hand_number());
            if emit_full {
                lines.push(line.clone());
            }
            digest = fnv_line(digest, &line);
            actions += 1;
            g = ng;
            guard += 1;
            if guard > 64 {
                break;
            }
        }
        if g.hand_number() >= max_hands {
            break;
        }
        let hand_before = g.hand_number();
        let (ng, res, _unchanged) = perform(&g, Action::NextHand);
        let info = match res {
            Ok(ev) => format!(
                "action=next_hand result=ok event={} unchanged={} state={}",
                event_str(ev),
                bool_str(ng == g),
                state_key(&ng)
            ),
            Err(r) => format!(
                "action=next_hand result=err reject={} unchanged={} state={}",
                reject_str(r),
                bool_str(ng == g),
                state_key(&ng)
            ),
        };
        if let Ok(Event::NextHand {
            reshuffled,
            shoe_remaining,
            hand_number,
            ..
        }) = res
        {
            if reshuffled {
                saw_reshuffle_event = true;
                if first_reshuffle.is_none() {
                    first_reshuffle = Some((hand_number, shoe_remaining));
                }
            }
        }
        let line = format!("trace {name} hand={hand_before} {info}");
        if emit_full {
            lines.push(line.clone());
        }
        digest = fnv_line(digest, &line);
        actions += 1;
        g = ng;
    }
    lines.push(format!(
        "trace_summary name={name} seed={seed} decks={decks} cut={cut} max_hands={max_hands} actions={actions} reshuffles={} saw_reshuffle={} digest={} final={}",
        g.shoe_reshuffles(),
        bool_str(saw_reshuffle_event),
        hex_u64(digest),
        state_key(&g)
    ));
    if let Some((hand, remaining)) = first_reshuffle {
        lines.push(format!(
            "trace_reshuffle name={name} hand={hand} remaining={remaining}"
        ));
    }
}

fn cut_card_section(lines: &mut Vec<String>) {
    push_section(lines, "cut_card");
    cut_trace(lines, "cut_full", 0, 1, 52, 3, true);
    cut_trace(lines, "cut_multi", 7, 2, 12, 40, false);
    cut_trace(lines, "cut_high", 7, 2, 40, 40, false);
    cut_trace(lines, "mid_hand", 3, 1, 0, 60, false);
    cut_trace(lines, "multi_deck_8", 11, 8, 26, 20, false);
}

fn views_section(lines: &mut Vec<String>) {
    push_section(lines, "views");
    for seed in 0..128u64 {
        let mut g = Game::new(GameConfig::new(seed)).unwrap();
        let mut step = 0usize;
        loop {
            let hole = g.dealer_hole_card();
            let hole_tok = format!("Card({})", hole.index());
            let view = g.masked_view();
            let alias_view = g.player_view();
            let view_eq_alias = view == alias_view;
            let debug = format!("{view:?}");
            let leak_free = !debug.contains(&hole_tok)
                && !debug.contains("seed")
                && !debug.contains("rng")
                && !debug.contains("hole");
            let visible_debug = view_debug_visible(&view);
            let visible_leak_free = !visible_debug.contains(&hole_tok)
                && !visible_debug.contains("seed")
                && !visible_debug.contains("rng")
                && !visible_debug.contains("hole");
            let fields_ok = view.status() == g.status()
                && view.player_hand() == g.player_hand()
                && view.player_value() == g.player_hand().value()
                && view.dealer_upcard() == g.dealer_upcard()
                && view.dealer_upcard_value() == hand_value(&[g.dealer_upcard()])
                && usize::from(view.dealer_card_count()) == g.dealer_hand().len()
                && usize::from(view.dealer_hidden_count()) == g.dealer_hand().len() - 1
                && usize::from(view.shoe_remaining()) == g.shoe_remaining()
                && view.outcome() == g.outcome()
                && view.legal_actions() == g.legal_actions();
            let ok = view_eq_alias && leak_free && visible_leak_free && fields_ok;
            lines.push(format!(
                "view seed={seed} step={step} ok={} hidden={} hole_card={} {} hash={}",
                bool_str(ok),
                bool_str(leak_free && visible_leak_free),
                hole.index(),
                view_key(&view),
                hex_u64(g.state_hash())
            ));
            if g.status() == Status::Settled {
                break;
            }
            let total = g.player_hand().value().total;
            let a = if total < 17 {
                Action::Hit
            } else {
                Action::Stand
            };
            let (ng, _info) = step_info(&g, a);
            g = ng;
            step += 1;
            if step > 64 {
                break;
            }
        }
    }
}

fn determinism_section(lines: &mut Vec<String>) {
    push_section(lines, "determinism");
    let mut a = Game::new(GameConfig::new(1234)).unwrap();
    let b = a.clone();
    let initial_hash = a.state_hash();
    let clone_equal = a == b && a.state_hash() == b.state_hash();
    let ev_a = a.apply(Action::Hit).unwrap();
    let mut replay = b.clone();
    let ev_b = replay.apply(Action::Hit).unwrap();
    let replay_equal = ev_a == ev_b && a == replay && a.state_hash() == replay.state_hash();
    lines.push(format!(
        "determinism seed=1234 clone_equal={} replay_equal={} hash_before={} hash_after={} replay_hash={}",
        bool_str(clone_equal),
        bool_str(replay_equal),
        hex_u64(initial_hash),
        hex_u64(a.state_hash()),
        hex_u64(replay.state_hash())
    ));
    lines.push(format!(
        "determinism replay_view_equal={}",
        bool_str(a.masked_view() == replay.masked_view())
    ));

    let base = Game::new(GameConfig::new(1234)).unwrap().state_hash();
    let cases: &[(&str, Game)] = &[
        ("seed1235", Game::new(GameConfig::new(1235)).unwrap()),
        (
            "rule_h17",
            Game::new(GameConfig::new(1234).with_dealer_rule(DealerRule::HitsSoft17)).unwrap(),
        ),
        (
            "double_off",
            Game::new(GameConfig::new(1234).with_double_down(false)).unwrap(),
        ),
        (
            "cut20",
            Game::new(GameConfig::new(1234).with_cut_card(20)).unwrap(),
        ),
        (
            "decks2",
            Game::new(GameConfig::new(1234).with_decks(2).with_cut_card(26)).unwrap(),
        ),
    ];
    for &(name, ref g) in cases {
        lines.push(format!(
            "sensitivity field={name} different={} hash={} base={}",
            bool_str(g.state_hash() != base),
            hex_u64(g.state_hash()),
            hex_u64(base)
        ));
    }
}

fn sweep(lines: &mut Vec<String>, policy: &str, from: u64, to: u64) {
    let mut digest = fnv_offset();
    let mut wins = 0u64;
    let mut losses = 0u64;
    let mut pushes = 0u64;
    let mut player_bj = 0u64;
    let mut dealer_bj = 0u64;
    let mut busts = 0u64;
    let mut reshuffles = 0u64;
    let mut games = 0u64;
    for seed in from..to {
        let mut g = Game::new(GameConfig::new(seed)).unwrap();
        let mut step = 0usize;
        while g.status() == Status::PlayerTurn {
            let total = g.player_hand().value().total;
            let a = if policy == "always_hit" || total < 17 {
                Action::Hit
            } else {
                Action::Stand
            };
            let (ng, info) = step_info(&g, a);
            let line = format!("sweep {policy} seed={seed} step={step} {info}");
            digest = fnv_line(digest, &line);
            g = ng;
            if g.player_hand().is_bust() {
                busts += 1;
            }
            step += 1;
            if step > 64 {
                break;
            }
        }
        match g.outcome() {
            Some(Outcome::PlayerWin) => wins += 1,
            Some(Outcome::PlayerBlackjack) => {
                wins += 1;
                player_bj += 1;
            }
            Some(Outcome::DealerWin) => losses += 1,
            Some(Outcome::DealerBlackjack) => {
                losses += 1;
                dealer_bj += 1;
            }
            Some(Outcome::Push) => pushes += 1,
            None => {}
        }
        reshuffles += u64::from(g.shoe_reshuffles());
        let final_line = format!("sweep_final {policy} seed={seed} {}", state_key(&g));
        digest = fnv_line(digest, &final_line);
        games += 1;
    }
    lines.push(format!(
        "sweep policy={policy} from={from} to={to} games={games} wins={wins} losses={losses} pushes={pushes} player_bj={player_bj} dealer_bj={dealer_bj} busts={busts} reshuffles={reshuffles} digest={}",
        hex_u64(digest)
    ));
}

fn sweep_section(lines: &mut Vec<String>) {
    push_section(lines, "sweeps");
    sweep(lines, "stand_hit17", 0, 1000);
    sweep(lines, "always_hit", 0, 256);
}

fn main() {
    let mut lines: Vec<String> = Vec::new();
    lines.push("ldlt-blackjack conformance report v1".to_string());
    rng_section(&mut lines);
    shoe_section(&mut lines);
    hand_section(&mut lines);
    config_section(&mut lines);
    goldens_section(&mut lines);
    fixtures_section(&mut lines);
    rejections_section(&mut lines);
    cut_card_section(&mut lines);
    views_section(&mut lines);
    determinism_section(&mut lines);
    sweep_section(&mut lines);
    for line in lines {
        println!("{line}");
    }
}
