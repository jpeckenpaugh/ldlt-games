//! Rust/Lean differential conformance oracle for `ldlt-spades`.
//!
//! Emits the canonical report compared byte-for-byte with `Main.lean`.

use ldlt_cards::{Card, Deck};
use ldlt_spades::{
    shuffled_permutation, trick_winner, Action, Config, DealError, Game, HandResult, IllegalMove,
    MaskedView, MatchResult, NilResult, Phase, Seat, Team, TeamHandScore, TrickPlay, TrickRecord,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn hex_u64(x: u64) -> String {
    format!("0x{x:016x}")
}

fn phase_str(p: Phase) -> &'static str {
    match p {
        Phase::Bidding => "bidding",
        Phase::Playing => "playing",
        Phase::HandComplete => "hand_complete",
    }
}

fn match_str(m: MatchResult) -> String {
    match m {
        MatchResult::Ongoing => "ongoing".to_string(),
        MatchResult::Win(Team::Zero) => "win(0)".to_string(),
        MatchResult::Win(Team::One) => "win(1)".to_string(),
        MatchResult::Tie => "tie".to_string(),
    }
}

fn opt_nat_str<T: ToString>(v: Option<T>) -> String {
    match v {
        None => "-".to_string(),
        Some(n) => n.to_string(),
    }
}

fn opt_seat_str(v: Option<Seat>) -> String {
    match v {
        None => "-".to_string(),
        Some(s) => s.index().to_string(),
    }
}

fn opt_team_str(v: Option<Team>) -> String {
    match v {
        None => "-".to_string(),
        Some(t) => t.index().to_string(),
    }
}

fn nil_opt_str(v: Option<NilResult>) -> String {
    match v {
        None => "-".to_string(),
        Some(NilResult::Success) => "S".to_string(),
        Some(NilResult::Failed) => "F".to_string(),
    }
}

fn list_str(items: &[String]) -> String {
    if items.is_empty() {
        "-".to_string()
    } else {
        items.join(",")
    }
}

fn nat_list_str(xs: &[usize]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    list_str(&items)
}

fn cards_str(cards: &[Card]) -> String {
    let items: Vec<String> = cards.iter().map(|c| c.index().to_string()).collect();
    list_str(&items)
}

fn pair_nat_str(p: [u16; 2]) -> String {
    format!("{},{}", p[0], p[1])
}

fn pair_u8_str(p: [u8; 2]) -> String {
    format!("{},{}", p[0], p[1])
}

fn pair_int_str(p: [i32; 2]) -> String {
    format!("{},{}", p[0], p[1])
}

fn quad_u8_str(q: [u8; 4]) -> String {
    format!("{},{},{},{}", q[0], q[1], q[2], q[3])
}

fn quad_opt_u8_str(q: [Option<u8>; 4]) -> String {
    list_str(&[
        opt_nat_str(q[0]),
        opt_nat_str(q[1]),
        opt_nat_str(q[2]),
        opt_nat_str(q[3]),
    ])
}

fn action_str(a: Action) -> String {
    match a {
        Action::Bid(n) => format!("b{n}"),
        Action::PlayCard(c) => format!("p{}", c.index()),
    }
}

fn actions_str(xs: &[Action]) -> String {
    let items: Vec<String> = xs.iter().map(|a| action_str(*a)).collect();
    list_str(&items)
}

fn reject_str(e: IllegalMove) -> String {
    match e {
        IllegalMove::MatchOver => "match_over".to_string(),
        IllegalMove::HandComplete => "hand_complete".to_string(),
        IllegalMove::HandNotComplete { phase } => {
            format!("hand_not_complete({})", phase_str(phase))
        }
        IllegalMove::NoCurrentPlayer { phase } => {
            format!("no_current_player({})", phase_str(phase))
        }
        IllegalMove::NotYourTurn { expected, actual } => {
            format!("not_your_turn({},{})", expected.index(), actual.index())
        }
        IllegalMove::ActionNotAllowed { phase, action } => {
            format!(
                "action_not_allowed({},{})",
                phase_str(phase),
                action_str(action)
            )
        }
        IllegalMove::InvalidBid { bid } => format!("invalid_bid({bid})"),
        IllegalMove::NilBidsDisabled => "nil_bids_disabled".to_string(),
        IllegalMove::CardNotInHand { seat, card } => {
            format!("card_not_in_hand({},{})", seat.index(), card.index())
        }
        IllegalMove::MustFollowSuit { card, led_suit } => {
            format!("must_follow_suit({},{})", card.index(), led_suit.index())
        }
        IllegalMove::MustNotLeadSpades { card } => {
            format!("must_not_lead_spades({})", card.index())
        }
    }
}

fn deal_err_str(e: DealError) -> String {
    match e {
        DealError::WrongCardCount { expected, actual } => {
            format!("wrong_card_count({expected},{actual})")
        }
        DealError::DuplicateCard(card) => format!("duplicate_card({})", card.index()),
        DealError::MatchOver => "match_over".to_string(),
        DealError::HandNotComplete { phase } => {
            format!("hand_not_complete({})", phase_str(phase))
        }
    }
}

fn trick_play_str(p: &TrickPlay) -> String {
    format!("{}/{}", p.player.index(), p.card.index())
}

fn plays_str(ps: &[TrickPlay]) -> String {
    if ps.is_empty() {
        "-".to_string()
    } else {
        ps.iter().map(trick_play_str).collect::<Vec<_>>().join(";")
    }
}

fn trick_record_str(r: &TrickRecord) -> String {
    format!(
        "L{}W{}S{}P[{}]",
        r.leader.index(),
        r.winner.index(),
        r.led_suit.index(),
        plays_str(&r.plays)
    )
}

fn history_str(hs: &[TrickRecord]) -> String {
    if hs.is_empty() {
        "-".to_string()
    } else {
        hs.iter()
            .map(trick_record_str)
            .collect::<Vec<_>>()
            .join("|")
    }
}

fn bid_records_str(records: &[ldlt_spades::BidRecord]) -> String {
    if records.is_empty() {
        "-".to_string()
    } else {
        records
            .iter()
            .map(|r| format!("{}:{}", r.player.index(), r.bid))
            .collect::<Vec<_>>()
            .join(";")
    }
}

fn team_score_str(s: &TeamHandScore) -> String {
    format!(
        "B{}T{}X{}M{}C{}O{}N{}P{}D{}I{}A{}",
        s.bid,
        s.tricks,
        s.total_tricks,
        bool_str(s.made),
        s.contract_points,
        s.overtricks,
        s.nil_points,
        s.bag_penalty,
        s.score_delta,
        s.bags_before,
        s.bags_after
    )
}

fn hand_result_str(r: &HandResult) -> String {
    format!(
        "bids={};tricks={};ct={};cb={};nil={};teams={}|{};scores={};match={}",
        quad_u8_str(r.bids),
        quad_u8_str(r.tricks),
        r.contract_team.index(),
        r.contract_bid,
        list_str(
            &r.nil_results
                .iter()
                .map(|n| nil_opt_str(*n))
                .collect::<Vec<_>>()
        ),
        team_score_str(&r.teams[0]),
        team_score_str(&r.teams[1]),
        pair_int_str(r.scores),
        match_str(r.match_result)
    )
}

fn hr_opt_str(r: Option<HandResult>) -> String {
    match r {
        None => "-".to_string(),
        Some(h) => hand_result_str(&h),
    }
}

fn config_str(c: &Config) -> String {
    format!(
        "w={},nil={},seed={},dealer={}",
        c.winning_score,
        bool_str(c.nil_bids_enabled),
        c.seed,
        c.dealer.index()
    )
}

fn state_key(g: &Game) -> String {
    let hand_lens = [
        g.hand(Seat::Zero).len() as u8,
        g.hand(Seat::One).len() as u8,
        g.hand(Seat::Two).len() as u8,
        g.hand(Seat::Three).len() as u8,
    ];
    format!(
        "phase={};dealer={};leader={};cur={};bids={};contract={}/{};scores={};bags={};tricks={};broken={};handLens={};trick={};thist={};hr={};match={};hash={}",
        phase_str(g.phase()),
        g.dealer().index(),
        opt_seat_str(g.leader()),
        opt_seat_str(g.current_player()),
        quad_opt_u8_str(*g.bids()),
        opt_team_str(g.contract_team()),
        opt_nat_str(g.contract_bid()),
        pair_int_str(g.scores()),
        pair_nat_str(g.bags()),
        quad_u8_str(g.tricks_by_seat()),
        bool_str(g.spades_broken()),
        quad_u8_str(hand_lens),
        plays_str(g.current_trick().as_slice()),
        history_str(g.trick_history().as_slice()),
        hr_opt_str(g.hand_result()),
        match_str(g.match_result()),
        hex_u64(g.state_hash())
    )
}

fn hands_str(g: &Game) -> String {
    Seat::ALL
        .iter()
        .map(|s| cards_str(g.hand(*s).as_slice()))
        .collect::<Vec<_>>()
        .join("|")
}

fn view_key(v: &MaskedView) -> String {
    format!(
        "viewer={};team={};partner={};phase={};dealer={};leader={};cur={};hand_no={};win={};nil={};bids={};teamBids={};contract={}/{};scores={};bags={};tricks={};tricksBySeat={};broken={};counts={};hand={};legal={};bhist={};trick={};thist={};hr={};match={};over={};has_seed={}",
        v.viewer.index(),
        v.viewer_team.index(),
        v.partner.index(),
        phase_str(v.phase),
        v.dealer.index(),
        opt_seat_str(v.leader),
        opt_seat_str(v.current_player),
        v.hand_number,
        v.winning_score,
        bool_str(v.nil_bids_enabled),
        quad_opt_u8_str(v.bids),
        pair_u8_str(v.team_bids),
        opt_team_str(v.contract_team),
        opt_nat_str(v.contract_bid),
        pair_int_str(v.scores),
        pair_nat_str(v.bags),
        pair_u8_str(v.tricks_won),
        quad_u8_str(v.tricks_by_seat),
        bool_str(v.spades_broken),
        quad_u8_str(v.hand_counts),
        cards_str(v.viewer_hand.as_slice()),
        actions_str(v.legal_moves.as_slice()),
        bid_records_str(v.bidding_history.as_slice()),
        plays_str(v.current_trick.as_slice()),
        history_str(v.trick_history.as_slice()),
        hr_opt_str(v.hand_result),
        match_str(v.match_result),
        bool_str(v.is_match_over),
        bool_str(format!("{v:?}").contains("seed"))
    )
}

fn visible_str(v: &MaskedView) -> String {
    (0..4u8)
        .map(|i| {
            let seat = Seat::from_index(i).expect("seat index");
            if v.hand_is_visible(seat) {
                '1'
            } else {
                '0'
            }
        })
        .collect()
}

fn card_at(n: usize) -> Card {
    Card::from_index(n as u8).expect("card index")
}

fn suit_permutation(bases: &[usize; 4]) -> Vec<Card> {
    let hands: Vec<Vec<usize>> = bases
        .iter()
        .map(|base| (0..13).map(|r| base + r).collect())
        .collect();
    let mut out = Vec::with_capacity(52);
    for r in 0..13 {
        for hand in &hands {
            out.push(card_at(hand[r]));
        }
    }
    out
}

fn spades_holder_permutation(holder: Seat) -> Vec<Card> {
    let bases = Seat::ALL.map(|s| {
        if s == holder {
            39
        } else if s == holder.next() {
            0
        } else if s == holder.next().next() {
            13
        } else {
            26
        }
    });
    suit_permutation(&bases)
}

fn permutation_with(specs: &[Vec<usize>]) -> Vec<Card> {
    let used: Vec<usize> = specs.iter().flatten().copied().collect();
    let mut remaining: Vec<usize> = (0..52).filter(|i| !used.contains(i)).collect();
    let mut hands: Vec<Vec<usize>> = Vec::new();
    for spec in specs {
        let need = 13 - spec.len();
        let fill: Vec<usize> = remaining.drain(..need).collect();
        let mut hand = spec.clone();
        hand.extend(fill);
        hands.push(hand);
    }
    let mut out = Vec::with_capacity(52);
    for r in 0..13 {
        for hand in &hands {
            out.push(card_at(hand[r]));
        }
    }
    out
}

fn to_perm(v: Vec<Card>) -> [Card; 52] {
    v.try_into().expect("52-card permutation")
}

fn mk_config(seed: u64, winning: i32, nil_enabled: bool, dealer: Seat) -> Config {
    Config::new(seed)
        .with_winning_score(winning)
        .with_nil_bids_enabled(nil_enabled)
        .with_dealer(dealer)
}

fn game_from_perm(config: Config, perm: &[Card]) -> Game {
    Game::from_permutation(config, to_perm(perm.to_vec())).expect("valid permutation")
}

fn bid_all(mut g: Game, bids: [u8; 4]) -> Game {
    for _ in 0..4 {
        let Some(seat) = g.current_player() else {
            break;
        };
        let bid = bids[seat.index() as usize];
        if g.apply(Action::Bid(bid)).is_err() {
            break;
        }
    }
    g
}

fn play_to_complete(mut g: Game) -> Game {
    for _ in 0..60 {
        if g.phase() == Phase::HandComplete {
            break;
        }
        let legal = g.legal_moves();
        let Some(&action) = legal.as_slice().first() else {
            break;
        };
        if g.apply(action).is_err() {
            break;
        }
    }
    g
}

fn play_spades_hand(holder: Seat, winning: i32, bids: [u8; 4]) -> Game {
    let config = mk_config(0, winning, true, Seat::Zero);
    let g = game_from_perm(config, &spades_holder_permutation(holder));
    play_to_complete(bid_all(g, bids))
}

fn state_after(game: &Game, action: Action) -> Game {
    let mut g = game.clone();
    match g.apply(action) {
        Ok(_) => g,
        Err(_) => game.clone(),
    }
}

fn probe_apply(name: &str, game: &Game, action: Action) -> String {
    let before = game.clone();
    let before_hash = before.state_hash();
    let mut g = game.clone();
    match g.apply(action) {
        Ok(_) => format!("reject case={name} outcome=ok state={}", state_key(&g)),
        Err(e) => format!(
            "reject case={name} error={} unchanged={} hash_same={} hash={}",
            reject_str(e),
            bool_str(before == g),
            bool_str(before_hash == g.state_hash()),
            hex_u64(before_hash)
        ),
    }
}

fn probe_apply_as(name: &str, game: &Game, seat: Seat, action: Action) -> String {
    let before = game.clone();
    let before_hash = before.state_hash();
    let mut g = game.clone();
    match g.apply_as(seat, action) {
        Ok(_) => format!("reject case={name} outcome=ok state={}", state_key(&g)),
        Err(e) => format!(
            "reject case={name} error={} unchanged={} hash_same={} hash={}",
            reject_str(e),
            bool_str(before == g),
            bool_str(before_hash == g.state_hash()),
            hex_u64(before_hash)
        ),
    }
}

fn collect_script(mut g: Game) -> (Vec<Action>, Vec<u64>, Game) {
    let mut acts = Vec::new();
    let mut hashes = Vec::new();
    for _ in 0..60 {
        if g.phase() == Phase::HandComplete {
            break;
        }
        let legal = g.legal_moves();
        let Some(&action) = legal.as_slice().first() else {
            break;
        };
        match g.apply(action) {
            Ok(_) => {
                acts.push(action);
                hashes.push(g.state_hash());
            }
            Err(_) => break,
        }
    }
    (acts, hashes, g)
}

fn replay_script_hashes(mut g: Game, acts: &[Action]) -> Vec<u64> {
    let mut out = Vec::new();
    for action in acts {
        match g.apply(*action) {
            Ok(_) => out.push(g.state_hash()),
            Err(_) => break,
        }
    }
    out
}

fn adjacent_distinct(hashes: &[u64]) -> bool {
    hashes.windows(2).all(|w| w[0] != w[1])
}

fn script_line(seed: u64) -> String {
    let config = Config::new(seed);
    let (acts, hashes, final_g) = collect_script(Game::new(config));
    let replay = replay_script_hashes(Game::new(config), &acts);
    format!(
        "script seed={} steps={} final_hash={} final_phase={} replay_ok={} hashes_advance={} matches={}",
        seed,
        acts.len(),
        hex_u64(final_g.state_hash()),
        phase_str(final_g.phase()),
        bool_str(replay == hashes),
        bool_str(adjacent_distinct(&hashes)),
        match_str(final_g.match_result())
    )
}

fn trick_vector(name: &str, plays: &[TrickPlay]) -> String {
    let result = match trick_winner(plays) {
        None => "-".to_string(),
        Some(s) => s.index().to_string(),
    };
    format!("trick_winner case={name} result={result}")
}

fn bid_steps(game: &Game, bids: [u8; 4]) -> Vec<String> {
    let mut g = game.clone();
    let mut lines = Vec::new();
    for step in 1..=4 {
        let Some(seat) = g.current_player() else {
            break;
        };
        let bid = bids[seat.index() as usize];
        match g.apply(Action::Bid(bid)) {
            Ok(_) => {
                lines.push(format!(
                    "bid path=normal step={} seat={} bid={} legal_after={} current={} teamBids={} contract={}/{} phase={} hash={}",
                    step,
                    seat.index(),
                    bid,
                    g.legal_moves().len(),
                    opt_seat_str(g.current_player()),
                    pair_u8_str(g.team_bids()),
                    opt_team_str(g.contract_team()),
                    opt_nat_str(g.contract_bid()),
                    phase_str(g.phase()),
                    hex_u64(g.state_hash())
                ));
            }
            Err(e) => {
                lines.push(format!("bid path=normal err={}", reject_str(e)));
                break;
            }
        }
    }
    lines
}

fn score_line(name: &str, g: &Game) -> String {
    format!(
        "score case={name} scores={} bags={} match={} winner={} over={} hr={} state={}",
        pair_int_str(g.scores()),
        pair_nat_str(g.bags()),
        match_str(g.match_result()),
        opt_team_str(g.match_result().winner()),
        bool_str(g.is_match_over()),
        hr_opt_str(g.hand_result()),
        state_key(g)
    )
}

fn match_end_line(name: &str, winning: i32, bids: [u8; 4]) -> String {
    let g = play_spades_hand(Seat::Zero, winning, bids);
    let mut next = g.clone();
    let next_err = match next.start_next_hand(99) {
        Ok(()) => "ok".to_string(),
        Err(e) => reject_str(e),
    };
    format!(
        "match_end case={name} winning={winning} scores={} result={} winner={} over={} start_next={next_err} hash={}",
        pair_int_str(g.scores()),
        match_str(g.match_result()),
        opt_team_str(g.match_result().winner()),
        bool_str(g.is_match_over()),
        hex_u64(g.state_hash())
    )
}

fn build_report() -> Vec<String> {
    let lead_specs: Vec<Vec<usize>> = vec![
        vec![10, 11, 12],
        vec![39, 0, 1, 2, 3, 4, 5],
        vec![6, 7, 8, 9],
        vec![],
    ];
    let lead_perm = permutation_with(&lead_specs);
    let spades0 = spades_holder_permutation(Seat::Zero);
    let header = vec!["ldlt-spades conformance report v1".to_string()];

    let seed_list: [u64; 4] = [0, 1, 7, 42];
    let mut deal_lines = Vec::new();
    for &seed in &seed_list {
        let g = Game::new(Config::new(seed));
        let perm = shuffled_permutation(seed);
        let indices: Vec<usize> = perm.iter().map(|c| c.index() as usize).collect();
        deal_lines.push(format!(
            "deal seed={} perm={}",
            seed,
            nat_list_str(&indices)
        ));
        deal_lines.push(format!(
            "new seed={} config={} state={} hands={}",
            seed,
            config_str(&g.config()),
            state_key(&g),
            hands_str(&g)
        ));
    }

    let g42 = Game::new(Config::new(42));
    let g42b = Game::new(Config::new(42));
    let mut g42_bid = Game::new(Config::new(42));
    let _ = g42_bid.apply(Action::Bid(3));
    let seed42_prefix: Vec<usize> = shuffled_permutation(42)[..8]
        .iter()
        .map(|c| c.index() as usize)
        .collect();
    let seed42_suffix: Vec<usize> = shuffled_permutation(42)[44..]
        .iter()
        .map(|c| c.index() as usize)
        .collect();
    let golden_union = vec![
        format!(
            "deal_same seed=42 equal={} hash_equal={}",
            bool_str(g42 == g42b),
            bool_str(g42.state_hash() == g42b.state_hash())
        ),
        format!(
            "hash_golden seed=42 initial={} after_bid3={} differ={}",
            hex_u64(g42.state_hash()),
            hex_u64(g42_bid.state_hash()),
            bool_str(g42.state_hash() != g42_bid.state_hash())
        ),
        format!(
            "hash_sensitivity seed=42_vs_43 differ={}",
            bool_str(
                Game::new(Config::new(42)).state_hash() != Game::new(Config::new(43)).state_hash()
            )
        ),
        format!(
            "shuffle_golden seed=42 prefix={} suffix={}",
            nat_list_str(&seed42_prefix),
            nat_list_str(&seed42_suffix)
        ),
    ];

    let canonical: Vec<Card> = (0..52).map(card_at).collect();
    let from_perm_g = game_from_perm(mk_config(7, 500, true, Seat::Zero), &canonical);
    let deck = Deck::from_cards(&canonical).expect("canonical deck");
    let from_deck_line = match Game::from_deck(mk_config(7, 500, true, Seat::Zero), &deck) {
        Ok(gd) => format!(
            "from_deck seed=7 equals_from_perm={} hash={} hands={}",
            bool_str(gd == from_perm_g),
            hex_u64(gd.state_hash()),
            hands_str(&gd)
        ),
        Err(e) => format!("from_deck seed=7 error={}", deal_err_str(e)),
    };
    let short_deck = Deck::from_cards(&canonical[..51]).expect("short deck");
    let short_err = match Game::from_deck(mk_config(7, 500, true, Seat::Zero), &short_deck) {
        Ok(_) => "ok".to_string(),
        Err(e) => deal_err_str(e),
    };
    let mut dup_perm = vec![card_at(0), card_at(0)];
    dup_perm.extend_from_slice(&canonical[2..]);
    let dup_err = match Game::from_permutation(
        mk_config(7, 500, true, Seat::Zero),
        to_perm(dup_perm.clone()),
    ) {
        Ok(_) => "ok".to_string(),
        Err(e) => deal_err_str(e),
    };
    let constructor_lines = vec![
        from_deck_line,
        format!("deal_error short_count=51 error={short_err}"),
        format!("deal_error duplicate_card=0 error={dup_err}"),
    ];

    let bid_config = mk_config(0, 500, true, Seat::Zero);
    let bid_g0 = game_from_perm(bid_config, &spades0);
    let bid_legal = bid_g0.legal_moves();
    let bid_init = format!(
        "bidding initial legal={} legal_count={} current={} leader={} teamBids={} currentBid={} state={}",
        actions_str(bid_legal.as_slice()),
        bid_legal.len(),
        opt_seat_str(bid_g0.current_player()),
        opt_seat_str(bid_g0.leader()),
        pair_u8_str(bid_g0.team_bids()),
        opt_nat_str(bid_g0.current_bid()),
        state_key(&bid_g0)
    );
    let wrong_turn = probe_apply_as("wrong_turn", &bid_g0, Seat::Two, Action::Bid(3));
    let invalid_bid = probe_apply("invalid_bid", &bid_g0, Action::Bid(14));
    let play_in_bid = probe_apply("play_in_bidding", &bid_g0, Action::PlayCard(card_at(0)));
    let start_in_bid = {
        let before = bid_g0.clone();
        let mut g = bid_g0.clone();
        match g.start_next_hand(123) {
            Ok(()) => format!(
                "reject case=start_next_during_bidding outcome=ok state={}",
                state_key(&g)
            ),
            Err(e) => format!(
                "reject case=start_next_during_bidding error={} unchanged={} hash_same={} hash={}",
                reject_str(e),
                bool_str(before == g),
                bool_str(before.state_hash() == g.state_hash()),
                hex_u64(before.state_hash())
            ),
        }
    };
    let next_perm_in_bid = {
        let before = bid_g0.clone();
        let mut g = bid_g0.clone();
        match g.start_next_hand_with_permutation(to_perm(spades0.clone())) {
            Ok(()) => format!(
                "deal_probe case=next_hand_perm_during_bidding outcome=ok state={}",
                state_key(&g)
            ),
            Err(e) => format!(
                "deal_probe case=next_hand_perm_during_bidding error={} unchanged={} hash={}",
                deal_err_str(e),
                bool_str(before == g),
                hex_u64(before.state_hash())
            ),
        }
    };
    let dup_err_redeal = {
        let before = bid_g0.clone();
        let mut g = bid_g0.clone();
        match g.deal_with_permutation(to_perm(dup_perm)) {
            Ok(()) => format!(
                "deal_probe case=redeal_duplicate outcome=ok state={}",
                state_key(&g)
            ),
            Err(e) => format!(
                "deal_probe case=redeal_duplicate error={} unchanged={} hash={}",
                deal_err_str(e),
                bool_str(before == g),
                hex_u64(before.state_hash())
            ),
        }
    };
    let normal_bids = [3u8, 4, 2, 1];
    let bid_step_lines = bid_steps(&bid_g0, normal_bids);
    let normal_g = bid_all(bid_g0.clone(), normal_bids);
    let tie_zero_g = bid_all(bid_g0.clone(), [0, 4, 7, 3]);
    let all_zero_g = bid_all(bid_g0.clone(), [0, 0, 0, 0]);
    let nil_disabled_config = mk_config(0, 500, false, Seat::Zero);
    let nil_disabled_g = game_from_perm(nil_disabled_config, &spades0);
    let nil_disabled_legal = nil_disabled_g.legal_moves();
    let nil_disabled_reject = probe_apply("nil_disabled", &nil_disabled_g, Action::Bid(0));
    let nil_disabled_final = bid_all(nil_disabled_g.clone(), [1, 2, 1, 2]);
    let mut bidding_lines = vec![
        bid_init,
        wrong_turn.clone(),
        invalid_bid.clone(),
        play_in_bid.clone(),
        start_in_bid.clone(),
        next_perm_in_bid.clone(),
        dup_err_redeal.clone(),
    ];
    bidding_lines.extend(bid_step_lines);
    bidding_lines.extend(vec![
        format!(
            "bid path=normal final state={} bhist={}",
            state_key(&normal_g),
            bid_records_str(normal_g.bidding_history().as_slice())
        ),
        format!(
            "bid path=tie_zero final teamBids={} contract={}/{} state={}",
            pair_u8_str(tie_zero_g.team_bids()),
            opt_team_str(tie_zero_g.contract_team()),
            opt_nat_str(tie_zero_g.contract_bid()),
            state_key(&tie_zero_g)
        ),
        format!(
            "bid path=all_zero final teamBids={} contract={}/{} state={}",
            pair_u8_str(all_zero_g.team_bids()),
            opt_team_str(all_zero_g.contract_team()),
            opt_nat_str(all_zero_g.contract_bid()),
            state_key(&all_zero_g)
        ),
        format!(
            "bidding nil_disabled legal={} legal_count={}",
            actions_str(nil_disabled_legal.as_slice()),
            nil_disabled_legal.len()
        ),
        nil_disabled_reject.clone(),
        format!(
            "bid path=nil_disabled final teamBids={} contract={}/{} state={}",
            pair_u8_str(nil_disabled_final.team_bids()),
            opt_team_str(nil_disabled_final.contract_team()),
            opt_nat_str(nil_disabled_final.contract_bid()),
            state_key(&nil_disabled_final)
        ),
    ]);

    let lead_g0 = game_from_perm(bid_config, &lead_perm);
    let lead_play = bid_all(lead_g0, [0, 0, 0, 0]);
    let lead_legal0 = lead_play.legal_moves();
    let lead_spade_reject = {
        let before = lead_play.clone();
        let mut g = lead_play.clone();
        match g.apply(Action::PlayCard(card_at(39))) {
            Ok(_) => "reject case=must_not_lead_spades outcome=ok".to_string(),
            Err(e) => format!(
                "reject case=must_not_lead_spades error={} unchanged={} hash={}",
                reject_str(e),
                bool_str(before == g),
                hex_u64(before.state_hash())
            ),
        }
    };
    let p1 = state_after(&lead_play, Action::PlayCard(card_at(0)));
    let follow_legal = p1.legal_moves();
    let follow_reject = {
        let before = p1.clone();
        let mut g = p1.clone();
        match g.apply(Action::PlayCard(card_at(29))) {
            Ok(_) => "reject case=must_follow_suit outcome=ok".to_string(),
            Err(e) => format!(
                "reject case=must_follow_suit error={} unchanged={} hash={}",
                reject_str(e),
                bool_str(before == g),
                hex_u64(before.state_hash())
            ),
        }
    };
    let p2 = state_after(&p1, Action::PlayCard(card_at(6)));
    let void_legal = p2.legal_moves();
    let p3 = state_after(&p2, Action::PlayCard(card_at(38)));
    let last_legal = p3.legal_moves();
    let p4 = state_after(&p3, Action::PlayCard(card_at(12)));
    let trick1_hist = history_str(p4.trick_history().as_slice());

    let trump_g0 = bid_all(game_from_perm(bid_config, &lead_perm), [0, 0, 0, 0]);
    let t1 = state_after(&trump_g0, Action::PlayCard(card_at(0)));
    let t2 = state_after(&t1, Action::PlayCard(card_at(6)));
    let t3 = state_after(&t2, Action::PlayCard(card_at(40)));
    let t4 = state_after(&t3, Action::PlayCard(card_at(12)));
    let broken_lead_legal = t4.legal_moves();
    let t5 = state_after(&t4, Action::PlayCard(card_at(41)));
    let t6 = state_after(&t5, Action::PlayCard(card_at(13)));
    let must_follow_spade_legal = t6.legal_moves();

    let only_spades_config = mk_config(0, 500, true, Seat::Three);
    let only_spades_g = bid_all(game_from_perm(only_spades_config, &spades0), [0, 0, 0, 0]);
    let only_spades_legal = only_spades_g.legal_moves();
    let only_spades_after = state_after(&only_spades_g, Action::PlayCard(card_at(39)));

    let mut play_lines = vec![
        format!(
            "play case=lead_start legal={} legal_count={} current={} broken={}",
            actions_str(lead_legal0.as_slice()),
            lead_legal0.len(),
            opt_seat_str(lead_play.current_player()),
            bool_str(lead_play.spades_broken())
        ),
        lead_spade_reject,
        format!("play case=lead card=0 state={}", state_key(&p1)),
        format!(
            "legal path=follow current={} count={} moves={}",
            opt_seat_str(p1.current_player()),
            follow_legal.len(),
            actions_str(follow_legal.as_slice())
        ),
        follow_reject,
        format!("play case=follow card=6 state={}", state_key(&p2)),
        format!(
            "legal path=void current={} count={} moves={}",
            opt_seat_str(p2.current_player()),
            void_legal.len(),
            actions_str(void_legal.as_slice())
        ),
        format!("play case=void card=38 state={}", state_key(&p3)),
        format!(
            "legal path=last_follow current={} count={} moves={}",
            opt_seat_str(p3.current_player()),
            last_legal.len(),
            actions_str(last_legal.as_slice())
        ),
        format!(
            "trick case=clubs_follow winner_leader_event=0 state={} history={}",
            state_key(&p4),
            trick1_hist
        ),
        format!(
            "play case=trump_break card=40 broken={} state={}",
            bool_str(t3.spades_broken()),
            state_key(&t3)
        ),
        format!(
            "trick case=spade_trump state={} history={}",
            state_key(&t4),
            history_str(t4.trick_history().as_slice())
        ),
        format!(
            "legal path=broken_lead current={} count={} moves={}",
            opt_seat_str(t4.current_player()),
            broken_lead_legal.len(),
            actions_str(broken_lead_legal.as_slice())
        ),
        format!("play case=broken_lead card=41 state={}", state_key(&t5)),
        format!("play case=discard card=13 state={}", state_key(&t6)),
        format!(
            "legal path=must_follow_spade current={} count={} moves={}",
            opt_seat_str(t6.current_player()),
            must_follow_spade_legal.len(),
            actions_str(must_follow_spade_legal.as_slice())
        ),
        format!(
            "legal path=only_spades current={} count={} moves={}",
            opt_seat_str(only_spades_g.current_player()),
            only_spades_legal.len(),
            actions_str(only_spades_legal.as_slice())
        ),
        format!(
            "play case=only_spades_lead card=39 broken={} state={}",
            bool_str(only_spades_after.spades_broken()),
            state_key(&only_spades_after)
        ),
    ];
    play_lines.push(trick_vector("empty", &[]));
    play_lines.push(trick_vector(
        "clubs",
        &[
            TrickPlay {
                player: Seat::Zero,
                card: card_at(0),
            },
            TrickPlay {
                player: Seat::One,
                card: card_at(1),
            },
            TrickPlay {
                player: Seat::Two,
                card: card_at(12),
            },
            TrickPlay {
                player: Seat::Three,
                card: card_at(13),
            },
        ],
    ));
    play_lines.push(trick_vector(
        "spades",
        &[
            TrickPlay {
                player: Seat::Zero,
                card: card_at(38),
            },
            TrickPlay {
                player: Seat::One,
                card: card_at(39),
            },
            TrickPlay {
                player: Seat::Two,
                card: card_at(50),
            },
            TrickPlay {
                player: Seat::Three,
                card: card_at(51),
            },
        ],
    ));
    play_lines.push(trick_vector(
        "spade_lead",
        &[
            TrickPlay {
                player: Seat::Zero,
                card: card_at(51),
            },
            TrickPlay {
                player: Seat::One,
                card: card_at(50),
            },
            TrickPlay {
                player: Seat::Two,
                card: card_at(27),
            },
            TrickPlay {
                player: Seat::Three,
                card: card_at(11),
            },
        ],
    ));
    play_lines.push(trick_vector(
        "off_suit",
        &[
            TrickPlay {
                player: Seat::Zero,
                card: card_at(20),
            },
            TrickPlay {
                player: Seat::One,
                card: card_at(27),
            },
            TrickPlay {
                player: Seat::Two,
                card: card_at(25),
            },
            TrickPlay {
                player: Seat::Three,
                card: card_at(37),
            },
        ],
    ));

    let made_g = play_spades_hand(Seat::Zero, 500, [5, 0, 0, 0]);
    let set_g = play_spades_hand(Seat::Zero, 1000, [13, 0, 13, 0]);
    let nil_fail_g = play_spades_hand(Seat::One, 500, [0, 0, 0, 1]);
    let bags_g1 = play_spades_hand(Seat::Zero, 1000, [5, 0, 0, 0]);
    let mut bags_next = bags_g1.clone();
    if bags_next
        .start_next_hand_with_permutation(to_perm(spades0.clone()))
        .is_err()
    {
        bags_next = bags_g1.clone();
    }
    let bags_next_line = format!(
        "bags hand=1 next_dealer={} next_hand_no={} next_seed={} next_phase={} next_current={} next_scores={} next_bags={} next_hash={}",
        bags_next.dealer().index(),
        bags_next.hand_number(),
        bags_next.seed(),
        phase_str(bags_next.phase()),
        opt_seat_str(bags_next.current_player()),
        pair_int_str(bags_next.scores()),
        pair_nat_str(bags_next.bags()),
        hex_u64(bags_next.state_hash())
    );
    let bags_g2 = play_to_complete(bid_all(bags_next, [10, 0, 0, 0]));
    let score_lines = vec![
        score_line("made_nil_success", &made_g),
        score_line("set_contract", &set_g),
        score_line("nil_failure_partner_scored", &nil_fail_g),
        score_line("bags_hand1", &bags_g1),
        bags_next_line,
        score_line("bags_hand2", &bags_g2),
    ];

    let match_lines = vec![
        match_end_line("single_reach", 205, [11, 0, 0, 0]),
        match_end_line("both_reach_higher", 200, [11, 0, 0, 0]),
        match_end_line("both_reach_tie", 200, [10, 0, 0, 0]),
        match_end_line("other_reaches", 180, [5, 0, 0, 0]),
    ];

    let reject_play_base = bid_all(game_from_perm(bid_config, &lead_perm), [0, 1, 0, 0]);
    let bid_in_play = probe_apply("bid_during_playing", &reject_play_base, Action::Bid(0));
    let card_not_in_hand = probe_apply(
        "card_not_in_hand",
        &reject_play_base,
        Action::PlayCard(card_at(10)),
    );
    let lead_reject = {
        let before = reject_play_base.clone();
        let mut g = reject_play_base.clone();
        match g.apply(Action::PlayCard(card_at(39))) {
            Ok(_) => "err_probe case=lead_spade outcome=ok".to_string(),
            Err(e) => format!(
                "reject case=lead_spade error={} unchanged={} hash_same={} hash={}",
                reject_str(e),
                bool_str(before == g),
                bool_str(before.state_hash() == g.state_hash()),
                hex_u64(before.state_hash())
            ),
        }
    };
    let follow_base = state_after(&reject_play_base, Action::PlayCard(card_at(0)));
    let follow_rej = {
        let before = follow_base.clone();
        let mut g = follow_base.clone();
        match g.apply(Action::PlayCard(card_at(29))) {
            Ok(_) => "reject case=follow_suit outcome=ok".to_string(),
            Err(e) => format!(
                "reject case=follow_suit error={} unchanged={} hash_same={} hash={}",
                reject_str(e),
                bool_str(before == g),
                bool_str(before.state_hash() == g.state_hash()),
                hex_u64(before.state_hash())
            ),
        }
    };
    let complete_base = play_spades_hand(Seat::Zero, 1000, [5, 0, 0, 0]);
    let complete_reject = {
        let before = complete_base.clone();
        let mut g = complete_base.clone();
        match g.apply(Action::Bid(0)) {
            Ok(_) => "reject case=hand_complete_apply outcome=ok".to_string(),
            Err(e) => format!(
                "reject case=hand_complete_apply error={} unchanged={} hash_same={} hash={}",
                reject_str(e),
                bool_str(before == g),
                bool_str(before.state_hash() == g.state_hash()),
                hex_u64(before.state_hash())
            ),
        }
    };
    let over_base = play_spades_hand(Seat::Zero, 180, [5, 0, 0, 0]);
    let over_apply = {
        let before = over_base.clone();
        let mut g = over_base.clone();
        match g.apply(Action::Bid(0)) {
            Ok(_) => "reject case=match_over_apply outcome=ok".to_string(),
            Err(e) => format!(
                "reject case=match_over_apply error={} unchanged={} hash_same={} hash={}",
                reject_str(e),
                bool_str(before == g),
                bool_str(before.state_hash() == g.state_hash()),
                hex_u64(before.state_hash())
            ),
        }
    };
    let over_start = {
        let before = over_base.clone();
        let mut g = over_base.clone();
        match g.start_next_hand(99) {
            Ok(()) => "reject case=match_over_next_hand outcome=ok".to_string(),
            Err(e) => format!(
                "reject case=match_over_next_hand error={} unchanged={} hash_same={} hash={}",
                reject_str(e),
                bool_str(before == g),
                bool_str(before.state_hash() == g.state_hash()),
                hex_u64(before.state_hash())
            ),
        }
    };
    let over_next_perm = {
        let before = over_base.clone();
        let mut g = over_base.clone();
        match g.start_next_hand_with_permutation(to_perm(spades0.clone())) {
            Ok(()) => "deal_probe case=match_over_next_perm outcome=ok".to_string(),
            Err(e) => format!(
                "deal_probe case=match_over_next_perm error={} unchanged={} hash={}",
                deal_err_str(e),
                bool_str(before == g),
                hex_u64(before.state_hash())
            ),
        }
    };
    let over_redeal = {
        let before = over_base.clone();
        let mut g = over_base.clone();
        match g.deal_with_permutation(to_perm(spades0.clone())) {
            Ok(()) => "deal_probe case=match_over_redeal outcome=ok".to_string(),
            Err(e) => format!(
                "deal_probe case=match_over_redeal error={} unchanged={} hash={}",
                deal_err_str(e),
                bool_str(before == g),
                hex_u64(before.state_hash())
            ),
        }
    };
    let reject_lines = vec![
        wrong_turn,
        invalid_bid,
        nil_disabled_reject,
        play_in_bid,
        start_in_bid,
        next_perm_in_bid,
        dup_err_redeal,
        bid_in_play,
        card_not_in_hand,
        lead_reject,
        follow_rej,
        complete_reject,
        over_apply,
        over_start,
        over_next_perm,
        over_redeal,
    ];

    let script_lines: Vec<String> = seed_list.iter().map(|&seed| script_line(seed)).collect();

    let view_case = |case_name: &str, g: &Game| -> Vec<String> {
        Seat::ALL
            .iter()
            .map(|viewer| {
                let v = g.masked_view(*viewer);
                format!(
                    "view case={} {} visible={}",
                    case_name,
                    view_key(&v),
                    visible_str(&v)
                )
            })
            .collect()
    };
    let view_bidding_g = game_from_perm(bid_config, &lead_perm);
    let view_playing_g = bid_all(view_bidding_g.clone(), normal_bids);
    let view_after_play_g = state_after(&view_playing_g, Action::PlayCard(card_at(0)));
    let view_complete_g = play_to_complete(view_after_play_g.clone());
    let mut view_lines = Vec::new();
    view_lines.extend(view_case("bidding", &view_bidding_g));
    view_lines.extend(view_case("playing", &view_playing_g));
    view_lines.extend(view_case("after_play", &view_after_play_g));
    view_lines.extend(view_case("complete", &view_complete_g));

    let alt_perm = suit_permutation(&[39, 13, 0, 26]);
    let hidden_a = game_from_perm(bid_config, &spades0);
    let hidden_b = game_from_perm(bid_config, &alt_perm);
    let view_a0 = hidden_a.masked_view(Seat::Zero);
    let view_b0 = hidden_b.masked_view(Seat::Zero);
    let seed_alt_a = game_from_perm(mk_config(0, 500, true, Seat::Zero), &lead_perm);
    let seed_alt_b = game_from_perm(mk_config(987654321, 500, true, Seat::Zero), &lead_perm);
    let seed_view_a = seed_alt_a.masked_view(Seat::Zero);
    let seed_view_b = seed_alt_b.masked_view(Seat::Zero);
    let redaction_lines = vec![
        format!(
            "redaction case=hidden_hands viewer=0 equal={} counts_equal={} games_differ={} maybe_hash_equal={}",
            bool_str(view_key(&view_a0) == view_key(&view_b0)),
            bool_str(view_a0.hand_counts == view_b0.hand_counts),
            bool_str(hidden_a.state_hash() != hidden_b.state_hash()),
            bool_str(
                hidden_a.masked_view(Seat::One).viewer_hand
                    == hidden_b.masked_view(Seat::One).viewer_hand
            )
        ),
        format!(
            "redaction case=seed_ignored viewer=0 equal={} game_hashes_differ={}",
            bool_str(view_key(&seed_view_a) == view_key(&seed_view_b)),
            bool_str(seed_alt_a.state_hash() != seed_alt_b.state_hash())
        ),
    ];

    let mut report = Vec::new();
    report.extend(header);
    report.extend(deal_lines);
    report.extend(golden_union);
    report.extend(constructor_lines);
    report.extend(bidding_lines);
    report.extend(play_lines);
    report.extend(score_lines);
    report.extend(match_lines);
    report.extend(reject_lines);
    report.extend(script_lines);
    report.extend(view_lines);
    report.extend(redaction_lines);
    report
}

fn main() {
    for line in build_report() {
        println!("{line}");
    }
}
