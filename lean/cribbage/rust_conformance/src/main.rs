//! Rust side of the Lean/Rust conformance oracle for `ldlt-cribbage`.
//!
//! The output format is kept byte-for-byte identical to `lean/cribbage/Main.lean`.

use ldlt_cards::{Card, Deck};
use ldlt_cribbage::{
    shuffled_permutation, Action, Config, DealError, Event, Game, Hand, HandResult, HandScore,
    IllegalMove, MaskedView, PegPlay, Phase, Seat, ShowStage,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn bool_bit(b: bool) -> &'static str {
    if b {
        "1"
    } else {
        "0"
    }
}

fn hex_u64(x: u64) -> String {
    format!("0x{x:016x}")
}

fn fmt_nat_list(xs: &[u32]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn fmt_card_list(xs: &[Card]) -> String {
    let ns: Vec<u32> = xs.iter().map(|c| u32::from(c.index())).collect();
    fmt_nat_list(&ns)
}

fn action_string(a: &Action) -> String {
    match a {
        Action::Discard(first, second) => {
            format!("discard({},{})", first.index(), second.index())
        }
        Action::PlayCard(card) => format!("play_card({})", card.index()),
        Action::Go => "go".to_string(),
        Action::CountNext => "count_next".to_string(),
    }
}

fn fmt_action_list(xs: &[Action]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(action_string).collect::<Vec<_>>().join(";")
    }
}

fn fmt_pair(p: (u32, u32)) -> String {
    format!("{}:{}", p.0, p.1)
}

fn fmt_opt_seat(s: Option<Seat>) -> String {
    match s {
        None => "-".to_string(),
        Some(seat) => seat.index().to_string(),
    }
}

fn fmt_opt_card(c: Option<Card>) -> String {
    match c {
        None => "-".to_string(),
        Some(card) => card.index().to_string(),
    }
}

fn fmt_opt_stage(s: Option<ShowStage>) -> String {
    match s {
        None => "-".to_string(),
        Some(stage) => stage.as_str().to_string(),
    }
}

fn fmt_hand_score(s: &HandScore) -> String {
    format!(
        "{},{},{},{},{},{}",
        s.fifteens, s.pairs, s.runs, s.flush, s.nobs, s.total
    )
}

fn fmt_peg_play(p: &PegPlay) -> String {
    format!(
        "({},{},{},{},{},{},{},{},{})",
        p.player.index(),
        p.card.index(),
        p.count,
        bool_bit(p.fifteen),
        bool_bit(p.thirty_one),
        p.pairs,
        p.runs,
        p.last_card,
        p.points
    )
}

fn fmt_pegging(plays: &[PegPlay]) -> String {
    if plays.is_empty() {
        "-".to_string()
    } else {
        plays.iter().map(fmt_peg_play).collect::<Vec<_>>().join(";")
    }
}

fn fmt_result(r: &HandResult) -> String {
    let hand0 = r.hand_scores[0];
    let hand1 = r.hand_scores[1];
    format!(
        "R(dealer={},starter={},heels={},peg={},peg15={},peg31={},pegPairs={},pegRuns={},pegLast={},hand0={},hand1={},crib={},crib_owner={},this={},final={},winner={},over={},stages={})",
        r.dealer.index(),
        r.starter.index(),
        r.heels,
        fmt_pair((r.pegging_points[0] as u32, r.pegging_points[1] as u32)),
        fmt_pair((r.pegging_fifteens[0] as u32, r.pegging_fifteens[1] as u32)),
        fmt_pair((
            r.pegging_thirty_ones[0] as u32,
            r.pegging_thirty_ones[1] as u32
        )),
        fmt_pair((r.pegging_pairs[0] as u32, r.pegging_pairs[1] as u32)),
        fmt_pair((r.pegging_runs[0] as u32, r.pegging_runs[1] as u32)),
        fmt_pair((
            r.pegging_last_card[0] as u32,
            r.pegging_last_card[1] as u32
        )),
        fmt_hand_score(&hand0),
        fmt_hand_score(&hand1),
        fmt_hand_score(&r.crib_score),
        r.crib_owner.index(),
        fmt_pair((
            r.points_this_hand[0] as u32,
            r.points_this_hand[1] as u32
        )),
        fmt_pair((r.final_scores[0] as u32, r.final_scores[1] as u32)),
        fmt_opt_seat(r.winner),
        bool_str(r.game_over),
        r.stages_counted
    )
}

fn fmt_opt_result(r: Option<HandResult>) -> String {
    match r {
        None => "-".to_string(),
        Some(r) => fmt_result(&r),
    }
}

fn game_key(g: &Game) -> String {
    let scores = g.scores();
    format!(
        "phase={} stage={} dealer={} current={} hand_number={} scores={} count={} round_last={} go={},{} hands=[{};{}] kept=[{};{}] crib=[{}] starter={} result={} winner={} over={} pegging={} hash={}",
        g.phase().as_str(),
        fmt_opt_stage(g.show_stage()),
        g.dealer().index(),
        fmt_opt_seat(g.current_player()),
        g.hand_number(),
        fmt_pair((scores[0] as u32, scores[1] as u32)),
        g.running_count(),
        fmt_opt_seat(g.round_last_player()),
        bool_str(g.has_said_go(Seat::Zero)),
        bool_str(g.has_said_go(Seat::One)),
        fmt_card_list(g.hand(Seat::Zero).as_slice()),
        fmt_card_list(g.hand(Seat::One).as_slice()),
        fmt_card_list(g.kept_hand(Seat::Zero).as_slice()),
        fmt_card_list(g.kept_hand(Seat::One).as_slice()),
        fmt_card_list(g.crib().as_slice()),
        fmt_opt_card(g.starter()),
        fmt_opt_result(g.hand_result()),
        fmt_opt_seat(g.winner()),
        bool_str(g.is_match_over()),
        fmt_pegging(g.pegging_sequence()),
        hex_u64(g.state_hash())
    )
}

fn masked_key(v: &MaskedView) -> String {
    let opp_hand = match v.opponent_hand {
        None => "hidden".to_string(),
        Some(h) => format!("visible[{}]", fmt_card_list(h.as_slice())),
    };
    let crib = match v.crib {
        None => "hidden".to_string(),
        Some(h) => format!("visible[{}]", fmt_card_list(h.as_slice())),
    };
    let scores = v.scores;
    format!(
        "viewer={} phase={} stage={} dealer={} current={} hand_number={} winning_score={} scores={} count={} starter={} viewer_hand=[{}] viewer_kept=[{}] opp_count={} opp_hand={} crib_count={} crib={} pegging={} result={} winner={} over={} legal=[{}]",
        v.viewer.index(),
        v.phase.as_str(),
        fmt_opt_stage(v.show_stage),
        v.dealer.index(),
        fmt_opt_seat(v.current_player),
        v.hand_number,
        v.winning_score,
        fmt_pair((scores[0] as u32, scores[1] as u32)),
        v.running_count,
        fmt_opt_card(v.starter),
        fmt_card_list(v.viewer_hand.as_slice()),
        fmt_card_list(v.viewer_kept_hand.as_slice()),
        v.opponent_hand_count,
        opp_hand,
        v.crib_count,
        crib,
        fmt_pegging(v.pegging_sequence()),
        bool_str(v.hand_result.is_some()),
        fmt_opt_seat(v.winner),
        bool_str(v.is_match_over),
        fmt_action_list(v.legal_moves.as_slice())
    )
}

fn card_of_index(n: usize) -> Card {
    Card::from_index(n as u8).unwrap()
}

fn all_cards() -> Vec<Card> {
    (0..52).map(card_of_index).collect()
}

fn permutation(non_dealer: &[Card], dealer: &[Card], starter: Card) -> [Card; 52] {
    let mut perm = [Card::from_index(0).unwrap(); 52];
    for i in 0..6 {
        perm[2 * i] = non_dealer[i];
        perm[2 * i + 1] = dealer[i];
    }
    perm[12] = starter;
    let mut used: Vec<Card> = Vec::new();
    used.extend_from_slice(non_dealer);
    used.extend_from_slice(dealer);
    used.push(starter);
    let mut slot = 13;
    for card in all_cards() {
        if !used.contains(&card) {
            perm[slot] = card;
            slot += 1;
        }
    }
    assert_eq!(slot, 52);
    perm
}

fn rig_game(non_dealer: &[Card], dealer: &[Card], starter: Card, config: Config) -> Game {
    Game::from_permutation(config, permutation(non_dealer, dealer, starter)).unwrap()
}

fn rig_pegging(
    dealer_kept: &[Card],
    non_dealer_kept: &[Card],
    starter: Card,
    config: Config,
) -> Game {
    let mut used: Vec<Card> = Vec::new();
    used.extend_from_slice(dealer_kept);
    used.extend_from_slice(non_dealer_kept);
    used.push(starter);
    let rem: Vec<Card> = all_cards()
        .into_iter()
        .filter(|c| !used.contains(c))
        .collect();
    let mut nd = non_dealer_kept[..4].to_vec();
    nd.push(rem[0]);
    nd.push(rem[1]);
    let mut dealer = dealer_kept[..4].to_vec();
    dealer.push(rem[2]);
    dealer.push(rem[3]);
    let mut game = rig_game(&nd, &dealer, starter, config);
    game.apply_as(Seat::One, Action::Discard(rem[0], rem[1]))
        .unwrap();
    game.apply_as(Seat::Zero, Action::Discard(rem[2], rem[3]))
        .unwrap();
    game
}

fn illegal_string(e: &IllegalMove) -> String {
    match e {
        IllegalMove::MatchOver => "match_over".to_string(),
        IllegalMove::HandComplete => "hand_complete".to_string(),
        IllegalMove::HandInProgress { phase } => {
            format!("hand_in_progress:{}", phase.as_str())
        }
        IllegalMove::NoCurrentPlayer { phase } => {
            format!("no_current_player:{}", phase.as_str())
        }
        IllegalMove::NotYourTurn { expected, actual } => {
            format!("not_your_turn:{}:{}", expected.index(), actual.index())
        }
        IllegalMove::ActionNotAllowed { phase, action } => format!(
            "action_not_allowed:{}:{}",
            phase.as_str(),
            action_string(action)
        ),
        IllegalMove::CardNotInHand { seat, card } => {
            format!("card_not_in_hand:{}:{}", seat.index(), card.index())
        }
        IllegalMove::CannotDiscardSameCard { seat, card } => {
            format!("cannot_discard_same_card:{}:{}", seat.index(), card.index())
        }
        IllegalMove::ExceedsThirtyOne { card, count } => {
            format!("exceeds_thirty_one:{}:{}", card.index(), count)
        }
        IllegalMove::MustPlay { seat } => format!("must_play:{}", seat.index()),
    }
}

fn deal_error_string(e: &DealError) -> String {
    match e {
        DealError::WrongDeckSize { count } => format!("wrong_deck_size:{count}"),
        DealError::DuplicateCard(card) => format!("duplicate_card:{}", card.index()),
        DealError::MatchOver => "match_over".to_string(),
        DealError::HandInProgress { phase } => {
            format!("hand_in_progress:{}", phase.as_str())
        }
    }
}

fn apply_seq(game: &Game, actions: &[(Option<Seat>, Action)]) -> Game {
    let mut g = game.clone();
    for (seat, action) in actions {
        match seat {
            None => if g.apply(*action).is_ok() {},
            Some(s) => if g.apply_as(*s, *action).is_ok() {},
        }
    }
    g
}

fn run_actions(
    label: &str,
    initial: &Game,
    actions: &[(Option<Seat>, Action)],
) -> (Game, Vec<String>) {
    let mut game = initial.clone();
    let mut lines = Vec::new();
    for (idx, (seat, action)) in actions.iter().enumerate() {
        let before = game.clone();
        let res: Result<Event, IllegalMove> = match seat {
            None => game.apply(*action),
            Some(s) => game.apply_as(*s, *action),
        };
        match res {
            Ok(e) => {
                let line = format!(
                    "{} step={} seat={} action={} -> ok actor={} points={} phase={}->{} revealed={} stage={} match_over={} {}",
                    label,
                    idx,
                    fmt_opt_seat(*seat),
                    action_string(action),
                    e.actor.index(),
                    fmt_pair((e.points[0] as u32, e.points[1] as u32)),
                    e.phase_before.as_str(),
                    e.phase_after.as_str(),
                    fmt_opt_card(e.revealed_starter),
                    fmt_opt_stage(e.counted_stage),
                    bool_str(e.match_over),
                    game_key(&game)
                );
                lines.push(line);
            }
            Err(er) => {
                let unchanged = before == game && before.state_hash() == game.state_hash();
                let line = format!(
                    "{} step={} seat={} action={} -> err {} unchanged={} hash={}",
                    label,
                    idx,
                    fmt_opt_seat(*seat),
                    action_string(action),
                    illegal_string(&er),
                    bool_str(unchanged),
                    hex_u64(game.state_hash())
                );
                lines.push(line);
            }
        }
    }
    (game, lines)
}

fn play_first_legal_loop(game: &mut Game, mut fuel: u32) -> usize {
    let mut steps = 0;
    while fuel > 0 {
        if game.phase() == Phase::HandComplete {
            break;
        }
        let moves = game.legal_moves();
        let Some(&action) = moves.as_slice().first() else {
            break;
        };
        if game.apply(action).is_ok() {
            steps += 1;
            fuel -= 1;
        } else {
            break;
        }
    }
    steps
}

fn play_while_pegging(game: &mut Game, mut fuel: u32) -> usize {
    let mut steps = 0;
    while fuel > 0 && game.phase() == Phase::Pegging {
        let moves = game.legal_moves();
        let Some(&action) = moves.as_slice().first() else {
            break;
        };
        if game.apply(action).is_ok() {
            steps += 1;
            fuel -= 1;
        } else {
            break;
        }
    }
    steps
}

fn default_match_loop(game: &mut Game, base_seed: u64, mut hands: u32, mut fuel: u32) -> u32 {
    while fuel > 0 {
        if game.is_match_over() {
            break;
        }
        if game.phase() == Phase::HandComplete {
            let next_seed = base_seed + u64::from(hands);
            game.start_next_hand(next_seed).unwrap();
            hands += 1;
            fuel -= 1;
        } else {
            let moves = game.legal_moves();
            let Some(&action) = moves.as_slice().first() else {
                break;
            };
            if game.apply(action).is_ok() {
                fuel -= 1;
            } else {
                break;
            }
        }
    }
    hands
}

fn find_missing_card(game: &Game) -> Card {
    for c in all_cards() {
        if !game.hand(Seat::Zero).contains(c) && !game.hand(Seat::One).contains(c) {
            return c;
        }
    }
    card_of_index(0)
}

fn autoplay(game: &Game) -> MaskedView {
    game.masked_view(Seat::Zero)
}

fn main() {
    let mut lines: Vec<String> = Vec::new();

    lines.push("ldlt-cribbage conformance report v1".to_string());
    lines.push(
        "constants hand_size=6 kept=4 crib=4 max_legal=15 default_win=121 deck=52 starter_index=12"
            .to_string(),
    );

    // Golden deals.
    for seed in [0u64, 1, 2, 7, 42, 99] {
        let perm = shuffled_permutation(seed);
        let g = Game::new(Config::new(seed));
        lines.push(format!(
            "deal seed={} perm13={} hand0={} hand1={} starter_perm={} dealer={} current={} hand_number={} hash={}",
            seed,
            fmt_card_list(&perm[..13]),
            fmt_card_list(g.hand(Seat::Zero).as_slice()),
            fmt_card_list(g.hand(Seat::One).as_slice()),
            perm[12].index(),
            g.dealer().index(),
            fmt_opt_seat(g.current_player()),
            g.hand_number(),
            hex_u64(g.state_hash())
        ));
    }
    let perm0 = shuffled_permutation(0);
    let g_swap = Game::new(Config::new(0).with_first_dealer(Seat::One));
    lines.push(format!(
        "deal_first_dealer seed=0 first_dealer=1 perm13={} hand0={} hand1={} starter_perm={} dealer={} current={} hand_number={} hash={}",
        fmt_card_list(&perm0[..13]),
        fmt_card_list(g_swap.hand(Seat::Zero).as_slice()),
        fmt_card_list(g_swap.hand(Seat::One).as_slice()),
        perm0[12].index(),
        g_swap.dealer().index(),
        fmt_opt_seat(g_swap.current_player()),
        g_swap.hand_number(),
        hex_u64(g_swap.state_hash())
    ));
    let g_zero_score = Game::new(Config::new(1).with_winning_score(0));
    lines.push(format!(
        "config_normalize zero_score_to={} default_seed={}",
        g_zero_score.config().winning_score,
        Config::new(0).seed
    ));

    // Scoring vectors.
    let vectors: Vec<(&str, [Card; 5])> = vec![
        (
            "hand29",
            [
                card_of_index(3),
                card_of_index(16),
                card_of_index(29),
                card_of_index(48),
                card_of_index(42),
            ],
        ),
        (
            "hand28_jack_starter",
            [
                card_of_index(3),
                card_of_index(16),
                card_of_index(29),
                card_of_index(42),
                card_of_index(35),
            ],
        ),
        (
            "hand28_ten_starter",
            [
                card_of_index(3),
                card_of_index(16),
                card_of_index(29),
                card_of_index(42),
                card_of_index(21),
            ],
        ),
        (
            "hand24",
            [
                card_of_index(2),
                card_of_index(15),
                card_of_index(29),
                card_of_index(42),
                card_of_index(4),
            ],
        ),
        (
            "hand20_double_double",
            [
                card_of_index(1),
                card_of_index(14),
                card_of_index(28),
                card_of_index(41),
                card_of_index(3),
            ],
        ),
        (
            "double_run14",
            [
                card_of_index(2),
                card_of_index(16),
                card_of_index(29),
                card_of_index(43),
                card_of_index(5),
            ],
        ),
        (
            "run_five7",
            [
                card_of_index(12),
                card_of_index(13),
                card_of_index(27),
                card_of_index(41),
                card_of_index(3),
            ],
        ),
        (
            "no_wrap7",
            [
                card_of_index(10),
                card_of_index(24),
                card_of_index(38),
                card_of_index(39),
                card_of_index(1),
            ],
        ),
        (
            "run_three5",
            [
                card_of_index(1),
                card_of_index(15),
                card_of_index(29),
                card_of_index(46),
                card_of_index(11),
            ],
        ),
        (
            "pair_royal6",
            [
                card_of_index(5),
                card_of_index(18),
                card_of_index(31),
                card_of_index(0),
                card_of_index(50),
            ],
        ),
        (
            "four_kind12",
            [
                card_of_index(5),
                card_of_index(18),
                card_of_index(31),
                card_of_index(44),
                card_of_index(0),
            ],
        ),
        (
            "flush_five10",
            [
                card_of_index(0),
                card_of_index(2),
                card_of_index(5),
                card_of_index(7),
                card_of_index(1),
            ],
        ),
        (
            "flush_four_hand6",
            [
                card_of_index(0),
                card_of_index(2),
                card_of_index(5),
                card_of_index(7),
                card_of_index(21),
            ],
        ),
        (
            "flush_five_k",
            [
                card_of_index(0),
                card_of_index(2),
                card_of_index(5),
                card_of_index(7),
                card_of_index(11),
            ],
        ),
        (
            "nobs3",
            [
                card_of_index(9),
                card_of_index(16),
                card_of_index(31),
                card_of_index(46),
                card_of_index(0),
            ],
        ),
        (
            "no_nobs",
            [
                card_of_index(22),
                card_of_index(16),
                card_of_index(31),
                card_of_index(46),
                card_of_index(0),
            ],
        ),
        (
            "zero",
            [
                card_of_index(0),
                card_of_index(15),
                card_of_index(30),
                card_of_index(45),
                card_of_index(50),
            ],
        ),
        (
            "go_dealer_hand8",
            [
                card_of_index(6),
                card_of_index(20),
                card_of_index(33),
                card_of_index(47),
                card_of_index(0),
            ],
        ),
        (
            "go_non_dealer_hand7",
            [
                card_of_index(8),
                card_of_index(17),
                card_of_index(31),
                card_of_index(45),
                card_of_index(0),
            ],
        ),
        (
            "go_crib14",
            [
                card_of_index(0),
                card_of_index(1),
                card_of_index(2),
                card_of_index(3),
                card_of_index(4),
            ],
        ),
    ];
    for (name, cards) in &vectors {
        let h = ldlt_cribbage::score_hand(cards);
        let c = ldlt_cribbage::score_crib(cards);
        lines.push(format!(
            "score name={} cards={} hand={} crib={}",
            name,
            fmt_card_list(cards),
            fmt_hand_score(&h),
            fmt_hand_score(&c)
        ));
    }

    // Pegging: fifteens / 31 / pairs / runs / reset.
    let peg_fifteen = rig_pegging(
        &[
            card_of_index(8),
            card_of_index(17),
            card_of_index(28),
            card_of_index(16),
        ],
        &[
            card_of_index(3),
            card_of_index(30),
            card_of_index(21),
            card_of_index(42),
        ],
        card_of_index(7),
        Config::new(0),
    );
    lines.push(format!(
        "setup name=pegging_fifteens_reset {}",
        game_key(&peg_fifteen)
    ));
    let peg_fifteen_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::One), Action::PlayCard(card_of_index(3))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(8))),
        (Some(Seat::One), Action::PlayCard(card_of_index(21))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(17))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(16))),
        (Some(Seat::One), Action::PlayCard(card_of_index(42))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(28))),
        (Some(Seat::One), Action::PlayCard(card_of_index(30))),
    ];
    lines.extend(run_actions("pegging_fifteens_reset", &peg_fifteen, &peg_fifteen_actions).1);

    let pair_royal = rig_pegging(
        &[
            card_of_index(29),
            card_of_index(42),
            card_of_index(26),
            card_of_index(39),
        ],
        &[
            card_of_index(3),
            card_of_index(16),
            card_of_index(0),
            card_of_index(13),
        ],
        card_of_index(33),
        Config::new(0),
    );
    lines.push(format!(
        "setup name=pegging_pair_royal_runs {}",
        game_key(&pair_royal)
    ));
    let pair_royal_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::One), Action::PlayCard(card_of_index(3))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(29))),
        (Some(Seat::One), Action::PlayCard(card_of_index(16))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(42))),
        (Some(Seat::One), Action::PlayCard(card_of_index(0))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(26))),
        (Some(Seat::One), Action::PlayCard(card_of_index(13))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(39))),
    ];
    lines.extend(run_actions("pegging_pair_royal_runs", &pair_royal, &pair_royal_actions).1);

    let runs = rig_pegging(
        &[
            card_of_index(15),
            card_of_index(43),
            card_of_index(32),
            card_of_index(8),
        ],
        &[
            card_of_index(1),
            card_of_index(29),
            card_of_index(18),
            card_of_index(46),
        ],
        card_of_index(39),
        Config::new(0),
    );
    lines.push(format!(
        "setup name=pegging_consecutive_runs {}",
        game_key(&runs)
    ));
    let runs_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::One), Action::PlayCard(card_of_index(1))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(15))),
        (Some(Seat::One), Action::PlayCard(card_of_index(29))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(43))),
        (Some(Seat::One), Action::PlayCard(card_of_index(18))),
        (Some(Seat::Zero), Action::Go),
        (Some(Seat::One), Action::Go),
    ];
    lines.extend(run_actions("pegging_consecutive_runs", &runs, &runs_actions).1);

    // Go scenario with rejections, full show, and hand-complete rejects.
    let go_rig = || {
        rig_pegging(
            &[
                card_of_index(47),
                card_of_index(20),
                card_of_index(33),
                card_of_index(6),
            ],
            &[
                card_of_index(8),
                card_of_index(17),
                card_of_index(31),
                card_of_index(45),
            ],
            card_of_index(0),
            Config::new(0),
        )
    };
    let go_g = go_rig();
    lines.push(format!("setup name=go_scenario {}", game_key(&go_g)));
    let go_reject_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::Zero), Action::PlayCard(card_of_index(8))),
        (None, Action::PlayCard(card_of_index(47))),
        (None, Action::Discard(card_of_index(8), card_of_index(17))),
        (None, Action::Go),
        (Some(Seat::One), Action::PlayCard(card_of_index(8))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(47))),
        (Some(Seat::One), Action::PlayCard(card_of_index(17))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(6))),
        (Some(Seat::Zero), Action::Go),
        (Some(Seat::One), Action::Go),
        (Some(Seat::One), Action::PlayCard(card_of_index(45))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(6))),
        (Some(Seat::One), Action::PlayCard(card_of_index(31))),
        (Some(Seat::Zero), Action::Go),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(20))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(33))),
        (Some(Seat::Zero), Action::CountNext),
        (None, Action::PlayCard(card_of_index(20))),
        (Some(Seat::One), Action::CountNext),
        (Some(Seat::Zero), Action::CountNext),
        (Some(Seat::Zero), Action::CountNext),
        (None, Action::CountNext),
        (None, Action::Go),
    ];
    lines.extend(run_actions("go_scenario", &go_g, &go_reject_actions).1);

    // 29 hand show via first-legal pegging.
    let mut show29 = rig_pegging(
        &[
            card_of_index(12),
            card_of_index(14),
            card_of_index(31),
            card_of_index(46),
        ],
        &[
            card_of_index(3),
            card_of_index(16),
            card_of_index(29),
            card_of_index(48),
        ],
        card_of_index(42),
        Config::new(0),
    );
    let show29_steps = play_while_pegging(&mut show29, 200);
    lines.push(format!(
        "show29 setup steps={} {}",
        show29_steps,
        game_key(&show29)
    ));
    let show29_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::One), Action::CountNext),
        (Some(Seat::Zero), Action::CountNext),
        (Some(Seat::Zero), Action::CountNext),
    ];
    lines.extend(run_actions("show29", &show29, &show29_actions).1);

    // Normal heels and match-end scenarios.
    let heels_nd = [
        card_of_index(0),
        card_of_index(14),
        card_of_index(28),
        card_of_index(42),
        card_of_index(4),
        card_of_index(18),
    ];
    let heels_d = [
        card_of_index(32),
        card_of_index(46),
        card_of_index(8),
        card_of_index(22),
        card_of_index(36),
        card_of_index(50),
    ];
    let heels_normal = rig_game(&heels_nd, &heels_d, card_of_index(9), Config::new(0));
    lines.push(format!(
        "setup name=heels_normal {}",
        game_key(&heels_normal)
    ));
    let heels_actions: Vec<(Option<Seat>, Action)> = vec![
        (
            Some(Seat::One),
            Action::Discard(card_of_index(0), card_of_index(14)),
        ),
        (
            Some(Seat::Zero),
            Action::Discard(card_of_index(32), card_of_index(46)),
        ),
    ];
    lines.extend(run_actions("heels_normal", &heels_normal, &heels_actions).1);

    let heels_end = rig_game(
        &heels_nd,
        &heels_d,
        card_of_index(9),
        Config::new(0).with_winning_score(2),
    );
    lines.push(format!(
        "setup name=match_end_heels {}",
        game_key(&heels_end)
    ));
    let heels_end_actions: Vec<(Option<Seat>, Action)> = vec![
        (
            Some(Seat::One),
            Action::Discard(card_of_index(0), card_of_index(14)),
        ),
        (
            Some(Seat::Zero),
            Action::Discard(card_of_index(32), card_of_index(46)),
        ),
        (Some(Seat::Zero), Action::Go),
    ];
    let (heels_end_after, heels_end_lines) =
        run_actions("match_end_heels", &heels_end, &heels_end_actions);
    lines.extend(heels_end_lines);

    let perm1 = shuffled_permutation(1);
    let mut tmp = heels_end_after.clone();
    let res = tmp.start_next_hand(1);
    lines.push(match res {
        Ok(()) => "api start_next_hand_match_over result=ok".to_string(),
        Err(e) => {
            let unchanged =
                tmp == heels_end_after && tmp.state_hash() == heels_end_after.state_hash();
            format!(
                "api start_next_hand_match_over result=err:{} unchanged={} hash={}",
                illegal_string(&e),
                bool_str(unchanged),
                hex_u64(tmp.state_hash())
            )
        }
    });
    let mut tmp = heels_end_after.clone();
    let res = tmp.deal_with_permutation(perm1);
    lines.push(match res {
        Ok(()) => "api deal_with_permutation_match_over result=ok".to_string(),
        Err(e) => {
            let unchanged =
                tmp == heels_end_after && tmp.state_hash() == heels_end_after.state_hash();
            format!(
                "api deal_with_permutation_match_over result=err:{} unchanged={} hash={}",
                deal_error_string(&e),
                bool_str(unchanged),
                hex_u64(tmp.state_hash())
            )
        }
    });
    let mut tmp = heels_end_after.clone();
    let res = tmp.start_next_hand_with_permutation(perm1);
    lines.push(match res {
        Ok(()) => "api start_next_hand_with_permutation_match_over result=ok".to_string(),
        Err(e) => {
            let unchanged =
                tmp == heels_end_after && tmp.state_hash() == heels_end_after.state_hash();
            format!(
                "api start_next_hand_with_permutation_match_over result=err:{} unchanged={} hash={}",
                deal_error_string(&e),
                bool_str(unchanged),
                hex_u64(tmp.state_hash())
            )
        }
    });

    let peg_end = rig_pegging(
        &[
            card_of_index(28),
            card_of_index(0),
            card_of_index(44),
            card_of_index(19),
        ],
        &[
            card_of_index(3),
            card_of_index(17),
            card_of_index(33),
            card_of_index(50),
        ],
        card_of_index(1),
        Config::new(0).with_winning_score(2),
    );
    lines.push(format!(
        "setup name=match_end_pegging {}",
        game_key(&peg_end)
    ));
    let peg_end_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::One), Action::PlayCard(card_of_index(3))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(28))),
        (Some(Seat::One), Action::PlayCard(card_of_index(17))),
        (Some(Seat::Zero), Action::Go),
    ];
    lines.extend(run_actions("match_end_pegging", &peg_end, &peg_end_actions).1);

    let show_end = rig_pegging(
        &[
            card_of_index(47),
            card_of_index(20),
            card_of_index(33),
            card_of_index(6),
        ],
        &[
            card_of_index(8),
            card_of_index(17),
            card_of_index(31),
            card_of_index(45),
        ],
        card_of_index(0),
        Config::new(0).with_winning_score(9),
    );
    lines.push(format!("setup name=match_end_show {}", game_key(&show_end)));
    let go_valid_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::One), Action::PlayCard(card_of_index(8))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(47))),
        (Some(Seat::One), Action::PlayCard(card_of_index(17))),
        (Some(Seat::Zero), Action::Go),
        (Some(Seat::One), Action::Go),
        (Some(Seat::One), Action::PlayCard(card_of_index(45))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(6))),
        (Some(Seat::One), Action::PlayCard(card_of_index(31))),
        (Some(Seat::Zero), Action::Go),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(20))),
        (Some(Seat::Zero), Action::PlayCard(card_of_index(33))),
    ];
    let mut show_end_actions = go_valid_actions.clone();
    show_end_actions.push((Some(Seat::One), Action::CountNext));
    show_end_actions.push((None, Action::CountNext));
    lines.extend(run_actions("match_end_show", &show_end, &show_end_actions).1);

    let mut default_game = Game::new(Config::new(7));
    let default_hands = default_match_loop(&mut default_game, 7, 1, 10000);
    lines.push(format!(
        "match_default hands={} hand_number={} scores={} winner={} phase={} hash={}",
        default_hands,
        default_game.hand_number(),
        fmt_pair((
            default_game.scores()[0] as u32,
            default_game.scores()[1] as u32
        )),
        fmt_opt_seat(default_game.winner()),
        default_game.phase().as_str(),
        hex_u64(default_game.state_hash())
    ));

    // Scripted first-legal hands.
    for seed in [0u64, 11, 123, 1234] {
        let mut g = Game::new(Config::new(seed));
        let steps = play_first_legal_loop(&mut g, 200);
        lines.push(format!(
            "scripted_hand seed={} steps={} {}",
            seed,
            steps,
            game_key(&g)
        ));
    }

    // Discard-phase rejects and API probes.
    let discard_g = Game::new(Config::new(11));
    lines.push(format!(
        "setup name=discard_phase_reject {}",
        game_key(&discard_g)
    ));
    let dh = discard_g.hand(Seat::One);
    let d0 = *dh.as_slice().first().unwrap();
    let d1 = *dh.as_slice().get(1).unwrap();
    let missing = find_missing_card(&discard_g);
    let discard_reject_actions: Vec<(Option<Seat>, Action)> = vec![
        (Some(Seat::Zero), Action::Discard(d0, d1)),
        (None, Action::Go),
        (None, Action::PlayCard(d0)),
        (None, Action::CountNext),
        (None, Action::Discard(d0, d0)),
        (None, Action::Discard(d0, missing)),
        (Some(Seat::Zero), Action::CountNext),
    ];
    let (discard_after_rejects, discard_reject_lines) =
        run_actions("discard_phase_reject", &discard_g, &discard_reject_actions);
    lines.extend(discard_reject_lines);

    let mut tmp = discard_after_rejects.clone();
    let res = tmp.start_next_hand(12);
    lines.push(match res {
        Ok(()) => "api start_next_hand_in_progress result=ok".to_string(),
        Err(e) => {
            let unchanged = tmp == discard_after_rejects
                && tmp.state_hash() == discard_after_rejects.state_hash();
            format!(
                "api start_next_hand_in_progress result=err:{} unchanged={} hash={}",
                illegal_string(&e),
                bool_str(unchanged),
                hex_u64(tmp.state_hash())
            )
        }
    });
    let perm12 = shuffled_permutation(12);
    let mut tmp = discard_after_rejects.clone();
    let res = tmp.start_next_hand_with_permutation(perm12);
    lines.push(match res {
        Ok(()) => "api start_next_hand_with_permutation_in_progress result=ok".to_string(),
        Err(e) => {
            let unchanged = tmp == discard_after_rejects
                && tmp.state_hash() == discard_after_rejects.state_hash();
            format!(
                "api start_next_hand_with_permutation_in_progress result=err:{} unchanged={} hash={}",
                deal_error_string(&e),
                bool_str(unchanged),
                hex_u64(tmp.state_hash())
            )
        }
    });

    // Invalid permutation probes.
    let p5 = shuffled_permutation(5);
    let mut dup_perm = p5;
    dup_perm[51] = dup_perm[0];
    let dup_card = p5[0];
    let dup_result = match Game::from_permutation(Config::new(5), dup_perm) {
        Ok(_) => "ok".to_string(),
        Err(e) => format!("err:{}", deal_error_string(&e)),
    };
    let short_deck = Deck::from_cards(&p5[..51]).unwrap();
    let short_result = match Game::from_deck(Config::new(5), &short_deck) {
        Ok(_) => "ok".to_string(),
        Err(e) => format!("err:{}", deal_error_string(&e)),
    };
    lines.push(format!(
        "deal_error duplicate card={} result={}",
        dup_card.index(),
        dup_result
    ));
    lines.push(format!("deal_error short count=51 result={}", short_result));

    // Masked views.
    let masked_init = Game::new(Config::new(0));
    lines.push(format!(
        "masked label=initial seat=0 {}",
        masked_key(&masked_init.masked_view(Seat::Zero))
    ));
    lines.push(format!(
        "masked label=initial seat=1 {}",
        masked_key(&masked_init.masked_view(Seat::One))
    ));
    let discard_one_action = *masked_init
        .legal_moves()
        .as_slice()
        .first()
        .expect("legal discard");
    let mut masked_after_one = masked_init.clone();
    masked_after_one.apply(discard_one_action).unwrap();
    lines.push(format!(
        "masked label=after_one_discard seat=0 {}",
        masked_key(&masked_after_one.masked_view(Seat::Zero))
    ));
    lines.push(format!(
        "masked label=after_one_discard seat=1 {}",
        masked_key(&masked_after_one.masked_view(Seat::One))
    ));
    let discard_two_action = *masked_after_one
        .legal_moves()
        .as_slice()
        .first()
        .expect("legal discard");
    let mut masked_after_two = masked_after_one.clone();
    masked_after_two.apply(discard_two_action).unwrap();
    lines.push(format!(
        "masked label=after_two_discards seat=0 {}",
        masked_key(&masked_after_two.masked_view(Seat::Zero))
    ));
    lines.push(format!(
        "masked label=after_two_discards seat=1 {}",
        masked_key(&masked_after_two.masked_view(Seat::One))
    ));

    let go_mask_start = go_rig();
    let go_prefix1 = apply_seq(&go_mask_start, &go_valid_actions[..1]);
    let go_prefix3 = apply_seq(&go_mask_start, &go_valid_actions[..3]);
    let go_at_show = apply_seq(&go_mask_start, &go_valid_actions);
    let mut go_at_dealer_show = go_at_show.clone();
    go_at_dealer_show
        .apply_as(Seat::One, Action::CountNext)
        .unwrap();
    let mut go_at_crib = go_at_dealer_show.clone();
    go_at_crib.apply_as(Seat::Zero, Action::CountNext).unwrap();
    let mut go_complete = go_at_crib.clone();
    go_complete.apply_as(Seat::Zero, Action::CountNext).unwrap();

    let push_both = |lines: &mut Vec<String>, label: &str, g: &Game| {
        lines.push(format!(
            "masked label={} seat=0 {}",
            label,
            masked_key(&g.masked_view(Seat::Zero))
        ));
        lines.push(format!(
            "masked label={} seat=1 {}",
            label,
            masked_key(&g.masked_view(Seat::One))
        ));
    };
    push_both(&mut lines, "pegging_after_1_play", &go_prefix1);
    push_both(&mut lines, "pegging_count_26", &go_prefix3);
    push_both(&mut lines, "show_non_dealer_hand", &go_at_show);
    push_both(&mut lines, "show_dealer_hand", &go_at_dealer_show);
    push_both(&mut lines, "show_crib", &go_at_crib);
    push_both(&mut lines, "hand_complete", &go_complete);

    println!("{}", lines.join("\n"));
}

// Keep unused helper imports explicit for clarity in future probes.
#[allow(dead_code)]
fn _type_checks(_: &Hand, _: &MaskedView) {
    let _ = autoplay;
}
