//! Rust side of the Lean/Rust conformance oracle for `ldlt-ttt`.
//!
//! The output format is kept byte-for-byte identical to `lean/Main.lean`.
//! Run `lean/ttt/check_conformance.sh` from the repository root to compare them.

use std::collections::{HashSet, VecDeque};

use ldlt_ttt::{
    contract_fingerprint, Action, Game, Mark, MatchStatus, Reject, Round, RoundReject, RoundStatus,
};

fn hash_hex(value: u64) -> String {
    format!("0x{value:016x}")
}

fn mark_char(m: Mark) -> char {
    match m {
        Mark::X => 'X',
        Mark::O => 'O',
    }
}

fn round_status_char(s: RoundStatus) -> char {
    match s {
        RoundStatus::InProgress => '?',
        RoundStatus::XWins => 'X',
        RoundStatus::OWins => 'O',
        RoundStatus::Draw => 'D',
    }
}

fn match_status_string(s: MatchStatus) -> &'static str {
    match s {
        MatchStatus::InProgress => "in_progress",
        MatchStatus::XWins => "x_wins",
        MatchStatus::OWins => "o_wins",
        MatchStatus::Draw => "draw",
    }
}

fn round_reject_string(e: RoundReject) -> &'static str {
    match e {
        RoundReject::RoundOver => "round_over",
        RoundReject::OutOfRange => "out_of_range",
        RoundReject::Occupied => "occupied",
    }
}

fn reject_string(e: Reject) -> &'static str {
    match e {
        Reject::MatchOver => "match_over",
        Reject::RoundOver => "round_over",
        Reject::RoundInProgress => "round_in_progress",
        Reject::OutOfRange => "out_of_range",
        Reject::Occupied => "occupied",
    }
}

fn board_string(r: &Round) -> String {
    let mut s = String::new();
    for sq in 0..9u8 {
        s.push(match r.cell(sq) {
            None => '.',
            Some(m) => mark_char(m),
        });
    }
    s
}

fn win_line_string(line: Option<[u8; 3]>) -> String {
    match line {
        None => "-".to_string(),
        Some([a, b, c]) => format!("{a},{b},{c}"),
    }
}

fn round_key(r: &Round) -> String {
    format!(
        "{}|turn|{}|status|{}|ply|{}|win|{}|legal|{}|hash|{}",
        board_string(r),
        mark_char(r.turn()),
        r.status().as_str(),
        r.ply(),
        win_line_string(r.winning_line()),
        r.legal_mask() as u32,
        hash_hex(r.state_hash())
    )
}

fn result_char(r: Option<RoundStatus>) -> String {
    match r {
        None => "-".to_string(),
        Some(s) => round_status_char(s).to_string(),
    }
}

fn game_key(g: &Game) -> String {
    let s = g.score();
    let results: String = g.results().iter().copied().map(result_char).collect();
    format!(
        "rounds={}|status={}|completed={}|score={}:{}:{}|results={}|round_number={}|remaining={}|win_target={}|round={}|hash|{}",
        g.rounds(),
        match_status_string(g.status()),
        g.completed_rounds(),
        s.x,
        s.o,
        s.draws,
        results,
        g.round_number(),
        g.remaining_rounds(),
        g.win_target(),
        round_key(g.round()),
        hash_hex(g.state_hash())
    )
}

fn action_string(a: &Action) -> String {
    match a {
        Action::Place(sq) => format!("place {sq}"),
        Action::NextRound => "next_round".to_string(),
        Action::Reset => "reset".to_string(),
    }
}

fn action_outcome(g: &Game, a: Action) -> String {
    let mut copy = *g;
    match copy.apply(a) {
        Ok(()) => format!("ok {}", game_key(&copy)),
        Err(e) => format!("err {}", reject_string(e)),
    }
}

fn round_transition(r: &Round, sq: u8) -> String {
    let mut next = *r;
    match next.place(sq) {
        Ok(()) => format!("ok {}", round_key(&next)),
        Err(e) => format!("err {}", round_reject_string(e)),
    }
}

fn round_line(r: &Round) -> String {
    let outcomes: Vec<String> = (0..9u8)
        .map(|sq| format!("{sq}:{}", round_transition(r, sq)))
        .collect();
    format!("{}||{}", round_key(r), outcomes.join(";"))
}

fn successors(r: &Round) -> Vec<Round> {
    let mut out = Vec::new();
    for sq in 0..9u8 {
        let mut next = *r;
        if next.place(sq).is_ok() {
            out.push(next);
        }
    }
    out
}

fn collect_round_lines(start: Round) -> Vec<String> {
    collect_round_lines_with_start(start)
}

fn collect_all_round_lines() -> Vec<String> {
    let mut lines = collect_round_lines(Round::new());
    lines.extend(collect_round_lines_with_start(Round::new_with_first(
        Mark::O,
    )));
    lines.sort();
    lines
}

fn collect_round_lines_with_start(start: Round) -> Vec<String> {
    let mut queue = VecDeque::new();
    let mut seen = HashSet::new();
    let key = round_key(&start);
    if seen.insert(key) {
        queue.push_back(start);
    }
    let mut lines = Vec::new();
    while let Some(r) = queue.pop_front() {
        lines.push(round_line(&r));
        for next in successors(&r) {
            let key = round_key(&next);
            if seen.insert(key) {
                queue.push_back(next);
            }
        }
    }
    lines
}

fn fnv1a_line(mut hash: u64, line: &str) -> u64 {
    for &b in line.as_bytes().iter().chain(b"\n".iter()) {
        hash ^= b as u64;
        hash = hash.wrapping_mul(0x100_0000_01b3);
    }
    hash
}

fn fnv_lines(lines: &[String]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for line in lines {
        hash = fnv1a_line(hash, line);
    }
    hash
}

fn draw_round_actions() -> Vec<Action> {
    [0, 1, 2, 4, 3, 5, 7, 6, 8]
        .into_iter()
        .map(Action::Place)
        .collect()
}

fn x_round_actions(opener: Mark) -> Vec<Action> {
    let moves: &[u8] = match opener {
        Mark::X => &[0, 3, 1, 4, 2],
        Mark::O => &[3, 0, 4, 1, 8, 2],
    };
    moves.iter().copied().map(Action::Place).collect()
}

fn run_trace(name: &str, initial: Game, actions: &[Action]) -> Vec<String> {
    let mut out = vec![format!("trace {name} start {}", game_key(&initial))];
    let mut g = initial;
    for action in actions {
        let outcome = action_outcome(&g, *action);
        out.push(format!(
            "trace {name} {} -> {outcome}",
            action_string(action)
        ));
        if g.apply(*action).is_ok() {
            // `g` was mutated in place by the successful action.
        }
    }
    out
}

fn trace(name: &str, rounds: u8, actions: Vec<Action>) -> Vec<String> {
    match Game::new(rounds) {
        Ok(initial) => run_trace(name, initial, &actions),
        Err(_) => vec![format!("trace {name}: new_error")],
    }
}

fn scripted_traces() -> Vec<String> {
    let mut out = Vec::new();

    let mut a = x_round_actions(Mark::X);
    a.push(Action::NextRound);
    a.extend(x_round_actions(Mark::O));
    out.extend(trace("best_of_3_x_clinch", 3, a));

    let mut a = draw_round_actions();
    a.push(Action::NextRound);
    a.extend(draw_round_actions());
    a.push(Action::NextRound);
    a.extend(draw_round_actions());
    out.extend(trace("best_of_3_draw", 3, a));

    let mut a = x_round_actions(Mark::X);
    a.push(Action::NextRound);
    a.extend(draw_round_actions());
    a.push(Action::NextRound);
    a.extend(draw_round_actions());
    out.extend(trace("best_of_3_win_and_draws", 3, a));

    let mut a = vec![
        Action::Place(4),
        Action::Place(4),
        Action::Place(9),
        Action::NextRound,
    ];
    a.extend(x_round_actions(Mark::X));
    a.extend([
        Action::Place(8),
        Action::NextRound,
        Action::Reset,
        Action::Place(0),
    ]);
    out.extend(trace("rejections_and_reset", 1, a));

    let mut a = Vec::new();
    let sequence = [Mark::X, Mark::O, Mark::X, Mark::O, Mark::X, Mark::O];
    for (i, opener) in sequence.into_iter().enumerate() {
        a.extend(x_round_actions(opener));
        if i + 1 < sequence.len() {
            a.push(Action::NextRound);
        }
    }
    out.extend(trace("best_of_10_clinch", 10, a));

    out
}

fn api_report() -> Vec<String> {
    let mut out = Vec::new();
    for rounds in [0u8, 1, 3, 10, 11] {
        match Game::new(rounds) {
            Ok(g) => out.push(format!("new {rounds} ok {}", game_key(&g))),
            Err(_) => out.push(format!("new {rounds} err rounds_out_of_range")),
        }
    }
    let base = Game::new(3).expect("default");
    for rounds in [0u8, 1, 3, 10, 11] {
        let mut g = base;
        match g.reset_with_rounds(rounds) {
            Ok(()) => out.push(format!("reset_with_rounds {rounds} ok {}", game_key(&g))),
            Err(_) => out.push(format!(
                "reset_with_rounds {rounds} err rounds_out_of_range"
            )),
        }
    }
    out
}

fn main() {
    let lines = collect_all_round_lines();
    let digest = fnv_lines(&lines);
    println!("contract_fingerprint {}", hash_hex(contract_fingerprint()));
    println!("single_round_states {}", lines.len());
    println!("single_round_fnv {digest}");
    let verbose = std::env::var("TTT_CONFORMANCE_VERBOSE").is_ok();
    if verbose {
        for line in &lines {
            println!("{line}");
        }
    }
    for line in scripted_traces() {
        println!("{line}");
    }
    for line in api_report() {
        println!("{line}");
    }
    println!();
}
