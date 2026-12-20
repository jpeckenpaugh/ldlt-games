//! Rust/Lean differential conformance oracle for `ldlt-chess`.
//!
//! Emits the canonical report compared byte-for-byte with `Main.lean`.

use ldlt_chess::{
    ChessMove, ChessState, GameStatus, MoveBuffer, COLOR_BLACK, COLOR_WHITE, EMPTY, PIECE_BISHOP,
    PIECE_KNIGHT, PIECE_PAWN, PIECE_QUEEN, PIECE_ROOK,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn status_name(status: GameStatus) -> &'static str {
    match status {
        GameStatus::InPlay => "inplay",
        GameStatus::Check => "check",
        GameStatus::Checkmate => "checkmate",
        GameStatus::Stalemate => "stalemate",
        GameStatus::Draw50Move => "draw50",
    }
}

fn turn_name(color: u8) -> &'static str {
    if color == COLOR_WHITE {
        "w"
    } else {
        "b"
    }
}

fn board_hex(state: &ChessState) -> String {
    let mut s = String::new();
    for &b in &state.board {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn ep_str(state: &ChessState) -> String {
    match state.en_passant {
        Some(sq) => sq.to_string(),
        None => "-".to_string(),
    }
}

fn state_key_no_status(state: &ChessState) -> String {
    format!(
        "board={}|turn={}|castle={}|ep={}|hm={}|fm={}|hash={:08x}",
        board_hex(state),
        turn_name(state.turn),
        state.castling,
        ep_str(state),
        state.halfmove_clock,
        state.fullmove_number,
        state.state_hash()
    )
}

fn state_key(state: &ChessState) -> String {
    format!(
        "board={}|turn={}|castle={}|ep={}|hm={}|fm={}|status={}|hash={:08x}",
        board_hex(state),
        turn_name(state.turn),
        state.castling,
        ep_str(state),
        state.halfmove_clock,
        state.fullmove_number,
        status_name(state.status),
        state.state_hash()
    )
}

fn move_key(m: ChessMove) -> String {
    format!(
        "{}->{}/p{}/c{}/k{}/e{}",
        m.from, m.to, m.promo, m.is_capture as u8, m.is_castling as u8, m.is_en_passant as u8
    )
}

fn move_list_key(moves: &[ChessMove]) -> String {
    if moves.is_empty() {
        "-".to_string()
    } else {
        moves
            .iter()
            .map(|m| move_key(*m))
            .collect::<Vec<_>>()
            .join(" ")
    }
}

fn legal_moves(state: &ChessState) -> Vec<ChessMove> {
    let mut buf = MoveBuffer::new();
    state.legal_moves(&mut buf);
    buf.as_slice().to_vec()
}

fn decode_piece(ch: char) -> u8 {
    match ch {
        'P' => COLOR_WHITE | PIECE_PAWN,
        'N' => COLOR_WHITE | PIECE_KNIGHT,
        'B' => COLOR_WHITE | PIECE_BISHOP,
        'R' => COLOR_WHITE | PIECE_ROOK,
        'Q' => COLOR_WHITE | PIECE_QUEEN,
        'K' => COLOR_WHITE | ldlt_chess::PIECE_KING,
        'p' => COLOR_BLACK | PIECE_PAWN,
        'n' => COLOR_BLACK | PIECE_KNIGHT,
        'b' => COLOR_BLACK | PIECE_BISHOP,
        'r' => COLOR_BLACK | PIECE_ROOK,
        'q' => COLOR_BLACK | PIECE_QUEEN,
        'k' => COLOR_BLACK | ldlt_chess::PIECE_KING,
        _ => EMPTY,
    }
}

fn parse_fen(fen: &str) -> ChessState {
    let parts: Vec<&str> = fen.split_whitespace().collect();
    let rows: Vec<&str> = parts[0].split('/').collect();
    let mut board = [EMPTY; 64];
    for (row_idx, row) in rows.iter().enumerate() {
        let rank = 7 - row_idx;
        let mut file = 0usize;
        for ch in row.chars() {
            if let Some(d) = ch.to_digit(10) {
                file += d as usize;
            } else {
                board[rank * 8 + file] = decode_piece(ch);
                file += 1;
            }
        }
    }

    let turn = if parts.get(1).copied() == Some("b") {
        COLOR_BLACK
    } else {
        COLOR_WHITE
    };

    let mut castling = 0u8;
    if let Some(field) = parts.get(2) {
        for ch in field.chars() {
            match ch {
                'K' => castling |= 0x01,
                'Q' => castling |= 0x02,
                'k' => castling |= 0x04,
                'q' => castling |= 0x08,
                _ => {}
            }
        }
    }

    let en_passant = match parts.get(3).copied() {
        Some("-") | None => None,
        Some(ep) => {
            let bytes = ep.as_bytes();
            let file = bytes[0] - b'a';
            let rank = bytes[1] - b'1';
            Some(rank * 8 + file)
        }
    };

    let halfmove_clock = parts
        .get(4)
        .and_then(|s| s.parse::<u16>().ok())
        .unwrap_or(0);
    let fullmove_number = parts
        .get(5)
        .and_then(|s| s.parse::<u16>().ok())
        .unwrap_or(1);

    ChessState {
        board,
        turn,
        castling,
        en_passant,
        halfmove_clock,
        fullmove_number,
        status: GameStatus::InPlay,
    }
}

fn perft(state: &ChessState, depth: u32) -> u64 {
    if depth == 0 {
        return 1;
    }
    let moves = legal_moves(state);
    if depth == 1 {
        return moves.len() as u64;
    }
    let mut nodes = 0u64;
    for m in moves {
        let mut next = *state;
        next.apply_move_unchecked(m);
        nodes += perft(&next, depth - 1);
    }
    nodes
}

const FNV64_OFFSET: u64 = 0xcbf29ce484222325;
const FNV64_PRIME: u64 = 0x100000001b3;

fn fnv64_step(h: u64, byte: u8) -> u64 {
    (h ^ byte as u64).wrapping_mul(FNV64_PRIME)
}

fn fnv64_string(mut h: u64, s: &str) -> u64 {
    for b in s.as_bytes() {
        h = fnv64_step(h, *b);
    }
    h
}

fn fnv64_line(h: u64, s: &str) -> u64 {
    let h = fnv64_string(h, s);
    fnv64_step(h, b'\n')
}

fn collect_tree(state: &ChessState, depth: u32, path: &mut Vec<ChessMove>, out: &mut Vec<String>) {
    if depth == 0 {
        let path_key = if path.is_empty() {
            "-".to_string()
        } else {
            path.iter()
                .map(|m| move_key(*m))
                .collect::<Vec<_>>()
                .join(";")
        };
        out.push(format!("{}|{}", path_key, state_key_no_status(state)));
        return;
    }
    let moves = legal_moves(state);
    for m in moves {
        path.push(m);
        let mut next = *state;
        next.apply_move_unchecked(m);
        collect_tree(&next, depth - 1, path, out);
        path.pop();
    }
}

fn tree_digest_lines(state: &ChessState, depth: u32) -> (usize, u64) {
    let mut out = Vec::new();
    let mut path = Vec::new();
    collect_tree(state, depth, &mut path, &mut out);
    out.sort();
    let mut h = FNV64_OFFSET;
    for line in &out {
        h = fnv64_line(h, line);
    }
    (out.len(), h)
}

fn find_legal(state: &ChessState, from: u8, to: u8, promo: u8) -> Option<ChessMove> {
    legal_moves(state)
        .into_iter()
        .find(|m| m.from == from && m.to == to && m.promo == promo)
}

fn fixture_defs() -> Vec<(&'static str, &'static str)> {
    vec![
        (
            "initial",
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
        ),
        (
            "kiwipete",
            "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
        ),
        ("endgame_ep", "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1"),
        (
            "promo_pos4",
            "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1",
        ),
        (
            "promo_pos5",
            "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8",
        ),
        ("ep_ready", "4k3/8/8/3pP3/8/8/8/4K3 w - d6 0 1"),
        ("castle_both_white", "r3k2r/8/8/8/8/8/8/R3K2R w KQkq - 0 1"),
        ("castle_both_black", "r3k2r/8/8/8/8/8/8/R3K2R b KQkq - 0 2"),
        ("castle_f_attacked", "k4r2/8/8/8/8/8/8/4K2R w K - 0 1"),
        (
            "castle_b_attacked_allowed",
            "1r5k/8/8/8/8/8/8/R3K3 w Q - 0 1",
        ),
        ("castle_in_check", "4r2k/8/8/8/8/8/8/4K2R w K - 0 1"),
        ("castle_missing_rook", "4k3/8/8/8/8/8/8/4K3 w K - 0 1"),
        ("promotion_ready", "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1"),
        ("stalemate", "k7/8/1QK5/8/8/8/8/8 b - - 0 1"),
        ("checkmate", "7k/6Q1/6K1/8/8/8/8/8 b - - 0 1"),
        ("pinned_knight", "4r2k/8/8/8/8/8/4N3/4K3 w - - 0 1"),
        ("king_into_attack", "3r3k/8/8/8/8/8/8/4K3 w - - 0 1"),
        (
            "draw50_ready",
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 100 1",
        ),
    ]
}

type ScriptedGame = (&'static str, &'static str, Vec<(u8, u8, u8)>);

fn scripted_games() -> Vec<ScriptedGame> {
    vec![
        (
            "fools_mate",
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
            vec![(13, 21, 0), (52, 36, 0), (14, 30, 0), (59, 31, 0)],
        ),
        (
            "scholars_mate",
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
            vec![
                (12, 28, 0),
                (52, 36, 0),
                (5, 26, 0),
                (57, 42, 0),
                (3, 39, 0),
                (62, 45, 0),
                (39, 53, 0),
            ],
        ),
        (
            "castling_game",
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
            vec![
                (12, 28, 0),
                (52, 36, 0),
                (6, 21, 0),
                (51, 43, 0),
                (5, 12, 0),
                (58, 44, 0),
                (4, 6, 0),
                (57, 42, 0),
                (8, 16, 0),
                (59, 51, 0),
                (9, 17, 0),
                (60, 58, 0),
            ],
        ),
        (
            "en_passant_game",
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
            vec![
                (12, 28, 0),
                (48, 40, 0),
                (28, 36, 0),
                (51, 35, 0),
                (36, 43, 0),
            ],
        ),
        (
            "check_evasion",
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
            vec![
                (12, 28, 0),
                (52, 36, 0),
                (3, 39, 0),
                (57, 42, 0),
                (39, 53, 0),
                (60, 53, 0),
            ],
        ),
        (
            "promotion_push",
            "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1",
            vec![(48, 56, 5), (57, 56, 0)],
        ),
        (
            "promotion_capture",
            "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1",
            vec![(48, 57, 5)],
        ),
    ]
}

struct ApplyCase {
    name: &'static str,
    fen: &'static str,
    from: u8,
    to: u8,
    promo: u8,
    capture: bool,
    castling: bool,
    en_passant: bool,
}

fn apply_cases() -> Vec<ApplyCase> {
    let initial = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";
    vec![
        ApplyCase {
            name: "empty_source",
            fen: initial,
            from: 20,
            to: 28,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
        ApplyCase {
            name: "wrong_turn",
            fen: initial,
            from: 48,
            to: 40,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
        ApplyCase {
            name: "blocked_rook",
            fen: initial,
            from: 0,
            to: 24,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
        ApplyCase {
            name: "illegal_pawn_diag",
            fen: initial,
            from: 12,
            to: 19,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
        ApplyCase {
            name: "pinned_knight",
            fen: "4r2k/8/8/8/8/8/4N3/4K3 w - - 0 1",
            from: 12,
            to: 29,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
        ApplyCase {
            name: "king_into_attack",
            fen: "3r3k/8/8/8/8/8/8/4K3 w - - 0 1",
            from: 4,
            to: 3,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
        ApplyCase {
            name: "castling_missing_rights",
            fen: "4k3/8/8/8/8/8/8/4K2R w - - 0 1",
            from: 4,
            to: 6,
            promo: 0,
            capture: false,
            castling: true,
            en_passant: false,
        },
        ApplyCase {
            name: "castling_through_check",
            fen: "k4r2/8/8/8/8/8/8/4K2R w K - 0 1",
            from: 4,
            to: 6,
            promo: 0,
            capture: false,
            castling: true,
            en_passant: false,
        },
        ApplyCase {
            name: "wrong_promo",
            fen: "1r5k/P7/8/8/8/8/8/4K3 w - - 0 1",
            from: 48,
            to: 56,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
        ApplyCase {
            name: "ep_not_available",
            fen: "4k3/8/8/3pP3/8/8/8/4K3 w - - 0 1",
            from: 36,
            to: 43,
            promo: 0,
            capture: true,
            castling: false,
            en_passant: true,
        },
        ApplyCase {
            name: "flag_quirk_castling_false",
            fen: "r3k2r/8/8/8/8/8/8/R3K2R w KQkq - 0 1",
            from: 4,
            to: 6,
            promo: 0,
            capture: false,
            castling: false,
            en_passant: false,
        },
    ]
}

fn main() {
    println!("ldlt-chess conformance report v1");

    // Listing of the constructed initial state and parsed initial FEN.
    let new_state = ChessState::new();
    let new_moves = legal_moves(&new_state);
    println!(
        "new state={} legal={} moves={}",
        state_key(&new_state),
        new_moves.len(),
        move_list_key(&new_moves)
    );

    let fixtures = fixture_defs();
    for (name, fen) in &fixtures {
        let parsed = parse_fen(fen);
        let moves = legal_moves(&parsed);
        let mut updated = parsed;
        updated.update_status();
        println!(
            "listing name={} parsed={} updated={} legal={} moves={}",
            name,
            state_key(&parsed),
            state_key(&updated),
            moves.len(),
            move_list_key(&moves)
        );
    }

    // Standard and special perft fixtures.
    let perft_cases: Vec<(&str, &str, Vec<u32>)> = vec![
        ("initial", fixtures[0].1, vec![1, 2, 3, 4]),
        ("kiwipete", fixtures[1].1, vec![1, 2, 3]),
        ("endgame_ep", fixtures[2].1, vec![1, 2, 3, 4]),
        ("promo_pos4", fixtures[3].1, vec![1, 2, 3]),
        ("promo_pos5", fixtures[4].1, vec![1, 2, 3]),
        ("ep_ready", fixtures[5].1, vec![1, 2, 3, 4]),
        ("castle_both_white", fixtures[6].1, vec![1, 2]),
        ("promotion_ready", fixtures[12].1, vec![1, 2, 3]),
        ("stalemate", fixtures[13].1, vec![1]),
        ("checkmate", fixtures[14].1, vec![1]),
    ];
    for (name, fen, depths) in &perft_cases {
        let state = parse_fen(fen);
        for &depth in depths {
            let nodes = perft(&state, depth);
            println!("perft fixture={} depth={} nodes={}", name, depth, nodes);
        }
    }

    // Scripted games using legal-move lookup so special-move flags are canonical.
    for (name, fen, moves_spec) in scripted_games() {
        let mut state = parse_fen(fen);
        let initial_legal = legal_moves(&state);
        println!(
            "script game={} initial state={} legal={} moves={}",
            name,
            state_key(&state),
            initial_legal.len(),
            move_list_key(&initial_legal)
        );
        for (idx, &(from, to, promo)) in moves_spec.iter().enumerate() {
            let found = find_legal(&state, from, to, promo);
            let requested = ChessMove {
                from,
                to,
                promo,
                is_capture: false,
                is_castling: false,
                is_en_passant: false,
            };
            let (applied, used_key, next) = match found {
                Some(m) => {
                    let mut next = state;
                    let applied = next.apply_move(m);
                    (applied, move_key(m), next)
                }
                None => (false, move_key(requested), state),
            };
            state = next;
            let legal = legal_moves(&state);
            println!(
                "script game={} step={} found={} applied={} req={}->{}/p{} move={} state={} legal={}",
                name,
                idx + 1,
                bool_str(found.is_some()),
                bool_str(applied),
                from,
                to,
                promo,
                used_key,
                state_key(&state),
                legal.len()
            );
        }
        let final_legal = legal_moves(&state);
        println!(
            "script game={} final state={} legal={} moves={}",
            name,
            state_key(&state),
            final_legal.len(),
            move_list_key(&final_legal)
        );
    }

    // Checked-application cases: rejections leave the state byte-identical; the
    // final case documents Rust's flag-sensitive apply_move behavior.
    for case in apply_cases() {
        let mut state = parse_fen(case.fen);
        let m = ChessMove {
            from: case.from,
            to: case.to,
            promo: case.promo,
            is_capture: case.capture,
            is_castling: case.castling,
            is_en_passant: case.en_passant,
        };
        let before = state_key(&state);
        let accepted = state.apply_move(m);
        let after = state_key(&state);
        println!(
            "apply case={} requested={} accepted={} unchanged={} state={}",
            case.name,
            move_key(m),
            bool_str(accepted),
            bool_str(before == after),
            after
        );
    }

    // Bounded exhaustive move-tree canonical digests (FNV-1a 64).
    let tree_cases: Vec<(&str, &str, u32)> = vec![
        ("initial", fixtures[0].1, 3),
        ("kiwipete", fixtures[1].1, 2),
        ("ep_ready", fixtures[5].1, 2),
    ];
    for (name, fen, depth) in tree_cases {
        let state = parse_fen(fen);
        let (nodes, digest) = tree_digest_lines(&state, depth);
        println!(
            "tree_digest fixture={} depth={} nodes={} digest={:016x}",
            name, depth, nodes, digest
        );
    }
}
