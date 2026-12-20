//! Rust side of the Lean/Rust conformance oracle for `ldlt-checkers`.
//!
//! Produces byte-for-byte the same report as `lean/checkers/Main.lean`.
//! Run `lean/checkers/check_conformance.sh` to compare both reports.

use ldlt_checkers::{
    check_game_over, coord_to_index, evaluate_board, get_piece_jumps, get_piece_steps,
    index_to_coord, index_to_notation, is_center_square, is_dark_square, is_edge_square,
    notation_to_index, ApplyResult, CheckersMove, CheckersState, Difficulty, MoveList, BLACK_KING,
    BLACK_MAN, BONUS_ADVANCED_RANK, BONUS_BACK_RANK, BONUS_CENTER, DRAW_RULE_HALF_MOVES, EMPTY,
    MAX_LEGAL_MOVES, PENALTY_EDGE, PLAYER_BLACK, PLAYER_RED, RED_KING, RED_MAN, WEIGHT_KING,
    WEIGHT_MAN,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn board_str(board: &[i8; 32]) -> String {
    board
        .iter()
        .map(|&p| match p {
            EMPTY => '.',
            RED_MAN => 'r',
            RED_KING => 'R',
            BLACK_MAN => 'b',
            BLACK_KING => 'B',
            _ => '?',
        })
        .collect()
}

fn winner_symbol(w: i8) -> &'static str {
    match w {
        0 => "ongoing",
        1 => "red",
        2 => "black",
        3 => "draw",
        _ => "?",
    }
}

fn turn_symbol(t: i8) -> &'static str {
    if t == PLAYER_RED {
        "R"
    } else {
        "B"
    }
}

fn state_key(s: &CheckersState) -> String {
    let cont = match s.must_continue_from {
        Some(sq) => sq.to_string(),
        None => "-".to_string(),
    };
    format!(
        "board={}|turn={}|cont={}|hm={}|mc={}|winner={}",
        board_str(&s.board),
        turn_symbol(s.turn),
        cont,
        s.half_moves_no_progress,
        s.move_count,
        winner_symbol(s.winner)
    )
}

fn hash_hex(s: &CheckersState) -> String {
    format!("0x{:08x}", s.state_hash())
}

fn result_str(r: &ApplyResult) -> String {
    format!(
        "valid={}|jump={}|crowned={}|cont={}|complete={}",
        bool_str(r.valid),
        bool_str(r.is_jump),
        bool_str(r.crowned),
        bool_str(r.can_continue_jump),
        bool_str(r.turn_complete)
    )
}

fn move_label(m: &CheckersMove) -> String {
    if m.is_jump {
        format!("{}x{}>{}", m.from, m.captured, m.to)
    } else {
        format!("{}>{}", m.from, m.to)
    }
}

fn moves_token(ms: &[CheckersMove]) -> String {
    if ms.is_empty() {
        "-".to_string()
    } else {
        ms.iter().map(move_label).collect::<Vec<_>>().join(",")
    }
}

fn legal_token(ml: &MoveList) -> String {
    moves_token(ml.as_slice())
}

fn counts_str(s: &CheckersState) -> String {
    let (r, b) = s.piece_counts();
    format!("{},{}", r, b)
}

fn kings_str(s: &CheckersState) -> String {
    let (r, b) = s.king_counts();
    format!("{},{}", r, b)
}

const FNV64_INIT: u64 = 0xcbf29ce484222325;

fn fnv64_step(h: u64, byte: u8) -> u64 {
    (h ^ (byte as u64)).wrapping_mul(0x100000001b3)
}

fn fnv64_str(mut h: u64, s: &str) -> u64 {
    for &b in s.as_bytes() {
        h = fnv64_step(h, b);
    }
    h
}

fn fnv64_line(h: u64, s: &str) -> u64 {
    fnv64_str(fnv64_str(h, s), "\n")
}

fn board_with(entries: &[(usize, i8)]) -> [i8; 32] {
    let mut b = [EMPTY; 32];
    for &(i, p) in entries {
        b[i] = p;
    }
    b
}

fn mk_state(
    board: [i8; 32],
    turn: i8,
    must_continue_from: Option<u8>,
    half_moves_no_progress: u16,
    move_count: u32,
    winner: i8,
) -> CheckersState {
    CheckersState {
        board,
        turn,
        must_continue_from,
        half_moves_no_progress,
        move_count,
        winner,
    }
}

fn difficulty_name(d: Difficulty) -> &'static str {
    match d {
        Difficulty::Easy => "easy",
        Difficulty::Medium => "medium",
        Difficulty::Hard => "hard",
    }
}

fn constant_lines() -> Vec<String> {
    vec![
        format!(
            "constants empty=0 red_man=1 red_king=2 black_man=-1 black_king=-2 player_red=1 player_black=-1 draw_half_moves={} max_legal_moves={}",
            DRAW_RULE_HALF_MOVES, MAX_LEGAL_MOVES
        ),
        format!(
            "weights man={} king={} back={} center={} advanced={} edge={}",
            WEIGHT_MAN, WEIGHT_KING, BONUS_BACK_RANK, BONUS_CENTER, BONUS_ADVANCED_RANK, PENALTY_EDGE
        ),
    ]
}

fn geometry_lines() -> Vec<String> {
    let mut out = Vec::new();
    for i in 0..32u8 {
        let (r, c) = index_to_coord(i);
        let idx = match coord_to_index(r, c) {
            Some(q) => q.to_string(),
            None => "none".to_string(),
        };
        let dark = bool_str(is_dark_square(r, c));
        let nn = match notation_to_index(index_to_notation(i)) {
            Some(q) => q.to_string(),
            None => "none".to_string(),
        };
        out.push(format!(
            "coord i={} row={} col={} dark={} idx={} not={}->{} center={} edge={}",
            i,
            r,
            c,
            dark,
            idx,
            i + 1,
            nn,
            bool_str(is_center_square(i)),
            bool_str(is_edge_square(i))
        ));
    }
    out.push("coord_invalid row=0 col=0 dark=false idx=none".to_string());
    out.push("coord_invalid row=8 col=1 dark=false idx=none".to_string());
    out.push("coord_invalid row=1 col=7 dark=false idx=none".to_string());
    out.push("notation notation=0 -> none".to_string());
    out.push("notation notation=33 -> none".to_string());
    out
}

fn initial_lines() -> Vec<String> {
    let s = CheckersState::new();
    let legal = s.legal_moves();
    let mut out = vec![format!(
        "initial state={}|hash={}|counts={}|kings={}|legal_len={}|legal={}",
        state_key(&s),
        hash_hex(&s),
        counts_str(&s),
        kings_str(&s),
        legal.len,
        legal_token(&legal)
    )];
    for (idx, mv) in legal.as_slice().iter().enumerate() {
        out.push(format!("initial legal idx={} move={}", idx, move_label(mv)));
    }
    out
}

fn difficulty_lines() -> Vec<String> {
    let mut out = Vec::new();
    for d in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
        out.push(format!(
            "difficulty name={} depth={} quiescence={} max_q={} label={} next={}",
            difficulty_name(d),
            d.depth(),
            bool_str(d.quiescence()),
            d.max_q_ply(),
            d.label(),
            difficulty_name(d.next())
        ));
    }
    for &v in &[-5i32, 0, 1, 2, 3, 255] {
        let d = Difficulty::from_i32(v);
        out.push(format!(
            "difficulty_from value={} -> {}",
            v,
            difficulty_name(d)
        ));
    }
    out
}

struct Fixtures {
    state_fixtures: Vec<(&'static str, CheckersState)>,
    gameover_fixtures: Vec<(&'static str, [i8; 32], i8, u16)>,
    eval_fixtures: Vec<(&'static str, [i8; 32])>,
}

fn fixtures() -> Fixtures {
    let initial_board = CheckersState::new().board;
    let empty_board = [EMPTY; 32];
    let red_only_board = board_with(&[(20, RED_MAN)]);
    let black_only_board = board_with(&[(0, BLACK_MAN)]);
    let blocked_board = board_with(&[(4, RED_MAN), (5, RED_MAN), (0, BLACK_MAN), (1, BLACK_MAN)]);

    let mandatory_state = mk_state(
        board_with(&[
            (22, RED_MAN),
            (27, RED_MAN),
            (17, BLACK_MAN),
            (9, BLACK_MAN),
        ]),
        PLAYER_RED,
        None,
        0,
        0,
        0,
    );
    let crowning_jump_state = mk_state(
        board_with(&[(10, RED_MAN), (6, BLACK_MAN), (5, BLACK_MAN)]),
        PLAYER_RED,
        None,
        0,
        0,
        0,
    );
    let crowning_step_state = mk_state(
        board_with(&[(5, RED_MAN), (31, BLACK_KING)]),
        PLAYER_RED,
        None,
        50,
        7,
        0,
    );
    let king_jumps_state = mk_state(
        board_with(&[
            (14, RED_KING),
            (9, BLACK_MAN),
            (10, BLACK_MAN),
            (17, BLACK_MAN),
            (18, BLACK_MAN),
        ]),
        PLAYER_RED,
        None,
        0,
        0,
        0,
    );
    let required_lock_state = mk_state(
        board_with(&[
            (22, RED_MAN),
            (27, RED_MAN),
            (17, BLACK_MAN),
            (23, BLACK_MAN),
        ]),
        PLAYER_RED,
        Some(27),
        0,
        0,
        0,
    );
    let terminal_reject_state = mk_state(
        board_with(&[(20, RED_MAN), (0, BLACK_MAN)]),
        PLAYER_RED,
        None,
        0,
        5,
        1,
    );
    let draw_ready_state = mk_state(
        board_with(&[(30, RED_KING), (0, BLACK_KING)]),
        PLAYER_RED,
        None,
        79,
        42,
        0,
    );
    let man_reset_state = mk_state(
        board_with(&[(20, RED_MAN), (0, BLACK_MAN)]),
        PLAYER_RED,
        None,
        50,
        3,
        0,
    );
    let counter_boundary_state = mk_state(
        board_with(&[(30, RED_KING), (0, BLACK_KING)]),
        PLAYER_RED,
        None,
        u16::MAX,
        u32::MAX,
        0,
    );

    let state_fixtures = vec![
        ("initial", CheckersState::new()),
        ("mandatory_capture", mandatory_state),
        ("crowning_jump", crowning_jump_state),
        ("crowning_step", crowning_step_state),
        ("king_jumps", king_jumps_state),
        ("required_lock", required_lock_state),
        ("terminal_reject", terminal_reject_state),
        ("draw_ready", draw_ready_state),
        ("man_reset", man_reset_state),
        ("counter_boundary", counter_boundary_state),
    ];

    let gameover_fixtures = vec![
        ("initial_red_0", initial_board, PLAYER_RED, 0),
        ("initial_red_79", initial_board, PLAYER_RED, 79),
        ("initial_red_80", initial_board, PLAYER_RED, 80),
        ("initial_black_80", initial_board, PLAYER_BLACK, 80),
        ("empty_red_0", empty_board, PLAYER_RED, 0),
        ("empty_black_0", empty_board, PLAYER_BLACK, 0),
        ("empty_red_80", empty_board, PLAYER_RED, 80),
        ("red_only_red_0", red_only_board, PLAYER_RED, 0),
        ("black_only_red_0", black_only_board, PLAYER_RED, 0),
        ("blocked_red_0", blocked_board, PLAYER_RED, 0),
        ("blocked_black_0", blocked_board, PLAYER_BLACK, 0),
        ("black_only_red_80", black_only_board, PLAYER_RED, 80),
    ];

    let eval_fixtures = vec![
        ("initial", initial_board),
        ("mandatory", mandatory_state.board),
        ("crowning_jump", crowning_jump_state.board),
        ("crowning_step", crowning_step_state.board),
        ("king_jumps", king_jumps_state.board),
        ("empty", empty_board),
        ("blocked_red", blocked_board),
    ];

    Fixtures {
        state_fixtures,
        gameover_fixtures,
        eval_fixtures,
    }
}

fn game_over_lines(f: &Fixtures) -> Vec<String> {
    f.gameover_fixtures
        .iter()
        .map(|&(name, board, p, h)| {
            let w = check_game_over(&board, p, h);
            format!(
                "gameover name={} board={} player={} half={} -> winner={}",
                name,
                board_str(&board),
                turn_symbol(p),
                h,
                winner_symbol(w)
            )
        })
        .collect()
}

fn eval_lines(f: &Fixtures) -> Vec<String> {
    f.eval_fixtures
        .iter()
        .map(|&(name, board)| {
            let r = evaluate_board(&board, PLAYER_RED);
            let bl = evaluate_board(&board, PLAYER_BLACK);
            format!(
                "eval name={} red={} black={} neg_ok={}",
                name,
                r,
                bl,
                bool_str(bl == -r)
            )
        })
        .collect()
}

fn fixture_summary_lines(f: &Fixtures) -> Vec<String> {
    let mut out = Vec::new();
    for (name, s) in &f.state_fixtures {
        let legal = s.legal_moves();
        out.push(format!(
            "fixture {} state={}|hash={}|counts={}|kings={}|legal_len={}|legal={}",
            name,
            state_key(s),
            hash_hex(s),
            counts_str(s),
            kings_str(s),
            legal.len,
            legal_token(&legal)
        ));
        for (idx, mv) in legal.as_slice().iter().enumerate() {
            let mut ns = *s;
            let res = ns.apply_hop(mv.from, mv.to);
            out.push(format!(
                "fixture {} apply idx={} move={} -> {}|next={}|next_hash={}",
                name,
                idx,
                move_label(mv),
                result_str(&res),
                state_key(&ns),
                hash_hex(&ns)
            ));
        }
    }
    out
}

fn matrix_lines(f: &Fixtures) -> Vec<String> {
    let mut out = Vec::new();
    for (name, s) in &f.state_fixtures {
        let mut h = FNV64_INIT;
        let mut valid = 0u32;
        let mut invalid = 0u32;
        for from in 0..32u8 {
            for to in 0..32u8 {
                let mut ns = *s;
                let res = ns.apply_hop(from, to);
                if res.valid {
                    valid += 1;
                } else {
                    invalid += 1;
                }
                let line = format!(
                    "{}>{}|{}|{}|{}\n",
                    from,
                    to,
                    result_str(&res),
                    state_key(&ns),
                    hash_hex(&ns)
                );
                h = fnv64_str(h, &line);
            }
        }
        out.push(format!(
            "matrix {} cases=1024 valid={} invalid={} fnv=0x{:016x}",
            name, valid, invalid, h
        ));
    }
    out
}

fn trace_lines(name: &str, initial: CheckersState, actions: &[(u8, u8)]) -> Vec<String> {
    let mut out = Vec::new();
    let legal = initial.legal_moves();
    out.push(format!(
        "trace {} start state={}|hash={}|counts={}|kings={}|legal_len={}|legal={}",
        name,
        state_key(&initial),
        hash_hex(&initial),
        counts_str(&initial),
        kings_str(&initial),
        legal.len,
        legal_token(&legal)
    ));
    let mut s = initial;
    for (idx, &(from, to)) in actions.iter().enumerate() {
        let mut ns = s;
        let res = ns.apply_hop(from, to);
        let legal = ns.legal_moves();
        out.push(format!(
            "trace {} step={} hop={}->{} -> {}|next={}|next_hash={}|legal_len={}|legal={}",
            name,
            idx,
            from,
            to,
            result_str(&res),
            state_key(&ns),
            hash_hex(&ns),
            legal.len,
            legal_token(&legal)
        ));
        s = ns;
    }
    out
}

fn scripted_traces(f: &Fixtures) -> Vec<String> {
    let get = |name: &str| -> CheckersState {
        f.state_fixtures
            .iter()
            .find(|(n, _)| *n == name)
            .map(|(_, s)| *s)
            .expect("fixture exists")
    };
    let mut out = Vec::new();
    out.extend(trace_lines(
        "opening",
        CheckersState::new(),
        &[(20, 16), (8, 12), (21, 17), (12, 21), (17, 13), (25, 16)],
    ));
    out.extend(trace_lines(
        "mandatory_multi_jump",
        get("mandatory_capture"),
        &[(27, 23), (22, 13), (27, 23), (13, 6), (6, 1)],
    ));
    out.extend(trace_lines(
        "crowning_jump_terminates",
        get("crowning_jump"),
        &[(10, 1), (5, 9), (1, 5)],
    ));
    out.extend(trace_lines(
        "crowning_step",
        get("crowning_step"),
        &[(5, 1), (31, 27)],
    ));
    out.extend(trace_lines(
        "draw_rule",
        get("draw_ready"),
        &[(30, 25), (0, 4)],
    ));
    out.extend(trace_lines(
        "man_reset",
        get("man_reset"),
        &[(20, 16), (0, 4)],
    ));
    out.extend(trace_lines(
        "terminal_reject",
        get("terminal_reject"),
        &[(20, 16)],
    ));
    out.extend(trace_lines(
        "required_lock",
        get("required_lock"),
        &[(22, 13), (27, 18), (17, 26)],
    ));
    out
}

fn raw_apply_lines() -> Vec<String> {
    let pairs: [(u8, u8); 7] = [
        (0, 0),
        (7, 7),
        (20, 16),
        (32, 32),
        (255, 255),
        (32, 0),
        (0, 32),
    ];
    pairs
        .iter()
        .map(|&(from, to)| {
            let mut ns = CheckersState::new();
            let res = ns.apply_hop(from, to);
            format!(
                "raw_apply hop={}->{} -> {}|next={}|next_hash={}",
                from,
                to,
                result_str(&res),
                state_key(&ns),
                hash_hex(&ns)
            )
        })
        .collect()
}

fn piece_lookup_lines() -> Vec<String> {
    let board = CheckersState::new().board;
    let mut indices: Vec<u32> = (0..36).collect();
    indices.push(255);
    indices
        .iter()
        .map(|&i| {
            let jumps = get_piece_jumps(&board, i as u8, PLAYER_RED);
            let steps = get_piece_steps(&board, i as u8, PLAYER_RED);
            format!(
                "piece_lookup from={} jumps={}:{} steps={}:{}",
                i,
                jumps.len,
                legal_token(&jumps),
                steps.len,
                legal_token(&steps)
            )
        })
        .collect()
}

fn perft(s: &CheckersState, depth: u32) -> u64 {
    if depth == 0 {
        return 1;
    }
    let moves = s.legal_moves();
    let mut total = 0u64;
    for mv in moves.as_slice() {
        let mut ns = *s;
        let res = ns.apply_hop(mv.from, mv.to);
        if res.valid {
            total += perft(&ns, depth - 1);
        }
    }
    total
}

fn perft_lines() -> Vec<String> {
    (1..=5u32)
        .map(|d| {
            format!(
                "perft depth={} count={}",
                d,
                perft(&CheckersState::new(), d)
            )
        })
        .collect()
}

fn perft_digest(s: &CheckersState, depth: u32, h: u64) -> (u64, u64) {
    if depth == 0 {
        return (fnv64_line(h, &state_key(s)), 1);
    }
    let moves = s.legal_moves();
    let mut hh = h;
    let mut count = 0u64;
    for mv in moves.as_slice() {
        let mut ns = *s;
        let res = ns.apply_hop(mv.from, mv.to);
        if res.valid {
            let (h2, c2) = perft_digest(&ns, depth - 1, hh);
            hh = h2;
            count += c2;
        }
    }
    (hh, count)
}

fn perft_digest_lines() -> Vec<String> {
    let (h, c) = perft_digest(&CheckersState::new(), 4, FNV64_INIT);
    vec![format!("perft_digest depth=4 count={} fnv=0x{:016x}", c, h)]
}

fn main() {
    let f = fixtures();
    let sections: Vec<(&str, Vec<String>)> = vec![
        ("constants", constant_lines()),
        ("geometry", geometry_lines()),
        ("initial", initial_lines()),
        ("difficulty", difficulty_lines()),
        ("gameover", game_over_lines(&f)),
        ("eval", eval_lines(&f)),
        ("fixtures", fixture_summary_lines(&f)),
        ("matrices", matrix_lines(&f)),
        ("traces", scripted_traces(&f)),
        ("raw_apply", raw_apply_lines()),
        ("piece_lookup", piece_lookup_lines()),
        ("perft", perft_lines()),
        ("perft_digest", perft_digest_lines()),
    ];
    let progress = std::env::var("CHECKERS_PROGRESS").is_ok();
    println!("checkers_conformance v1");
    for (name, lines) in sections {
        if progress {
            eprintln!("{}", name);
        }
        for line in lines {
            println!("{}", line);
        }
    }
}
