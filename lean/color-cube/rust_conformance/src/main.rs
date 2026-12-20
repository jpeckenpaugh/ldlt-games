//! Rust side of the Lean/Rust conformance oracle for `ldlt-color-cube`.
//!
//! Output matches `lean/color-cube/Main.lean` byte for byte.

use ldlt_color_cube::{
    parse_moves, write_singmaster, Color, Cube, CubeError, Move, NotationError, ParseError,
    MAX_SCRAMBLE_LEN, N_FLIP, N_SLICE, N_TWIST,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn nat_list(vals: &[usize]) -> String {
    vals.iter()
        .map(|v| v.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn cube_key(c: &Cube) -> String {
    let cp = nat_list(&c.cp.iter().map(|&v| v as usize).collect::<Vec<_>>());
    let co = nat_list(&c.co.iter().map(|&v| v as usize).collect::<Vec<_>>());
    let ep = nat_list(&c.ep.iter().map(|&v| v as usize).collect::<Vec<_>>());
    let eo = nat_list(&c.eo.iter().map(|&v| v as usize).collect::<Vec<_>>());
    format!("cp={cp}|co={co}|ep={ep}|eo={eo}")
}

fn facelets_str(c: &Cube) -> String {
    c.facelets()
        .iter()
        .map(|col| col.index().to_string())
        .collect::<Vec<_>>()
        .join("")
}

const FNV_OFFSET: u64 = 0xcbf29ce484222325;

fn fnv_step(h: u64, byte: u8) -> u64 {
    (h ^ (byte as u64)).wrapping_mul(0x100_0000_01b3)
}

fn fnv_string(mut h: u64, s: &str) -> u64 {
    for &b in s.as_bytes() {
        h = fnv_step(h, b);
    }
    h
}

fn fnv_line(mut h: u64, s: &str) -> u64 {
    h = fnv_string(h, s);
    fnv_step(h, b'\n')
}

fn fnv_lines(lines: &[String]) -> u64 {
    let mut h = FNV_OFFSET;
    for line in lines {
        h = fnv_line(h, line);
    }
    h
}

fn fnv_facelets(c: &Cube) -> u64 {
    let mut h = FNV_OFFSET;
    for col in c.facelets() {
        h = fnv_step(h, col.index() as u8);
    }
    h
}

fn hex_u64(x: u64) -> String {
    format!("{:016x}", x)
}

fn hex_bytes(bs: &[u8]) -> String {
    bs.iter()
        .map(|b| format!("{:02x}", b))
        .collect::<Vec<_>>()
        .join("")
}

fn cube_summary(c: &Cube) -> String {
    format!(
        "key={}|facelets={}|fnv={}|valid={}|solved={}|twist={}|flip={}|slice={}",
        cube_key(c),
        facelets_str(c),
        hex_u64(fnv_facelets(c)),
        bool_str(c.is_valid()),
        bool_str(c.is_solved()),
        c.corner_twist(),
        c.edge_flip(),
        c.slice_combination()
    )
}

fn cube_brief(c: &Cube) -> String {
    format!(
        "key={}|fnv={}|valid={}|solved={}|twist={}|flip={}|slice={}",
        cube_key(c),
        hex_u64(fnv_facelets(c)),
        bool_str(c.is_valid()),
        bool_str(c.is_solved()),
        c.corner_twist(),
        c.edge_flip(),
        c.slice_combination()
    )
}

fn format_moves(ms: &[Move]) -> String {
    ms.iter()
        .map(|m| m.to_singmaster())
        .collect::<Vec<_>>()
        .join(" ")
}

fn moves_token(ms: &[Move]) -> String {
    if ms.is_empty() {
        "-".to_string()
    } else {
        format_moves(ms)
    }
}

fn parse_moves_ok(s: &str) -> Vec<Move> {
    match parse_moves(s) {
        Ok(fixed) => fixed.as_slice().to_vec(),
        Err(_) => Vec::new(),
    }
}

fn superflip_seq() -> Vec<Move> {
    parse_moves_ok("U R2 F B R B2 R U2 L B2 R U' D' R2 F R' L B2 U2 F2")
}

fn checker_seq() -> Vec<Move> {
    parse_moves_ok("U2 D2 R2 L2 F2 B2")
}

fn repeat_moves(n: usize, ms: &[Move]) -> Vec<Move> {
    let mut out = Vec::new();
    for _ in 0..n {
        out.extend_from_slice(ms);
    }
    out
}

fn base_states() -> Vec<(String, Cube)> {
    let solver = Cube::SOLVED;
    let mut superflip = Cube::SOLVED;
    superflip.apply_all(&superflip_seq());
    let mut checker = Cube::SOLVED;
    checker.apply_all(&checker_seq());
    let (scr_cube, _) = Cube::from_scramble(7, 25);
    vec![
        ("solved".to_string(), solver),
        ("seed0".to_string(), Cube::from_seed(0)),
        ("seed42".to_string(), Cube::from_seed(42)),
        ("seedmax".to_string(), Cube::from_seed(u64::MAX)),
        (
            "seed_id".to_string(),
            Cube::from_seed(0x0123_4567_89ab_cdef),
        ),
        ("scramble_7_25".to_string(), scr_cube),
        ("superflip".to_string(), superflip),
        ("checker".to_string(), checker),
    ]
}

fn move_metadata_lines() -> Vec<String> {
    Move::ALL
        .iter()
        .map(|&m| {
            format!(
                "move idx={} name={} face={} power={} qt={} inv={} invname={} from_index_ok={} inv_inv_ok={}",
                m.0,
                m.to_singmaster(),
                m.face(),
                m.power(),
                m.quarter_turns(),
                m.inverse().0,
                m.inverse().to_singmaster(),
                bool_str(Move::from_index(m.0) == Some(m)),
                bool_str(m.inverse().inverse() == m)
            )
        })
        .collect()
}

fn transition_lines() -> Vec<String> {
    let mut out = Vec::new();
    for (name, c) in base_states() {
        for m in Move::ALL {
            let mut next = c;
            next.apply(m);
            let mut cancelled = next;
            cancelled.apply_inverse(m);
            let cancel_ok = cube_key(&cancelled) == cube_key(&c);
            out.push(format!(
                "apply base={} move={} name={} cancel={} -> {}",
                name,
                m.0,
                m.to_singmaster(),
                bool_str(cancel_ok),
                cube_summary(&next)
            ));
        }
    }
    out
}

fn seqs_of_len(n: usize) -> Vec<Vec<Move>> {
    if n == 0 {
        return vec![vec![]];
    }
    let prev = seqs_of_len(n - 1);
    let mut out = Vec::new();
    for m in Move::ALL {
        for s in &prev {
            let mut v = Vec::with_capacity(n);
            v.push(m);
            v.extend_from_slice(s);
            out.push(v);
        }
    }
    out
}

fn short_sequence_lines() -> Vec<String> {
    let mut out = Vec::new();
    for len in [1usize, 2, 3] {
        for seq in seqs_of_len(len) {
            let mut c = Cube::SOLVED;
            c.apply_all(&seq);
            out.push(format!(
                "seq len={} moves={} -> {}",
                len,
                moves_token(&seq),
                cube_summary(&c)
            ));
        }
    }
    out
}

fn scripted_sequence_lines() -> Vec<String> {
    let cases: Vec<(String, Vec<Move>)> = vec![
        ("superflip".to_string(), superflip_seq()),
        ("checker".to_string(), checker_seq()),
        (
            "sexy6".to_string(),
            repeat_moves(6, &parse_moves_ok("R U R' U'")),
        ),
        (
            "sexy6_alt".to_string(),
            repeat_moves(6, &parse_moves_ok("U R U' R'")),
        ),
        (
            "inverse_pairs".to_string(),
            Move::ALL.iter().flat_map(|&m| [m, m.inverse()]).collect(),
        ),
        ("all_moves".to_string(), Move::ALL.to_vec()),
        (
            "double_all".to_string(),
            Move::ALL
                .iter()
                .copied()
                .chain(Move::ALL.iter().copied())
                .collect(),
        ),
    ];
    cases
        .into_iter()
        .map(|(name, seq)| {
            let mut c = Cube::SOLVED;
            c.apply_all(&seq);
            format!(
                "script name={} moves={} -> {}",
                name,
                moves_token(&seq),
                cube_summary(&c)
            )
        })
        .collect()
}

fn algebraic_check_lines() -> Vec<String> {
    let (base, _) = Cube::from_scramble(12345, 20);
    let mut out = Vec::new();
    for m in Move::ALL {
        let mut c1 = base;
        c1.apply(m);
        let mut c2 = c1;
        c2.apply(m.inverse());
        out.push(format!(
            "cancel idx={} ok={}",
            m.0,
            bool_str(cube_key(&c2) == cube_key(&base))
        ));
    }
    for m in Move::ALL {
        let mut c4 = base;
        for _ in 0..4 {
            c4.apply(m);
        }
        out.push(format!(
            "order4 idx={} ok={}",
            m.0,
            bool_str(cube_key(&c4) == cube_key(&base))
        ));
    }
    let pairs = [(0u8, 3u8), (1, 4), (2, 5)];
    for (fa, fb) in pairs {
        for pa in 0u8..3 {
            for pb in 0u8..3 {
                let ma = Move(fa * 3 + pa);
                let mb = Move(fb * 3 + pb);
                let mut c1 = base;
                c1.apply(ma);
                c1.apply(mb);
                let mut c2 = base;
                c2.apply(mb);
                c2.apply(ma);
                out.push(format!(
                    "commute a={} b={} ok={}",
                    ma.0,
                    mb.0,
                    bool_str(cube_key(&c1) == cube_key(&c2))
                ));
            }
        }
    }
    out
}

fn facelets_list(c: &Cube) -> Vec<Color> {
    c.facelets().to_vec()
}

fn from_facelets_list(l: &[Color]) -> Result<Cube, CubeError> {
    let mut arr = [Color::U; 54];
    for (i, c) in l.iter().enumerate().take(54) {
        arr[i] = *c;
    }
    Cube::from_facelets(&arr)
}

fn cube_error_name(e: CubeError) -> &'static str {
    match e {
        CubeError::MalformedFacelets => "MalformedFacelets",
        CubeError::InvalidCenter => "InvalidCenter",
        CubeError::InvalidPermutation => "InvalidPermutation",
        CubeError::Twist => "Twist",
        CubeError::Flip => "Flip",
        CubeError::Parity => "Parity",
        _ => "Unknown",
    }
}

fn facelet_result_str(r: Result<Cube, CubeError>) -> String {
    match r {
        Ok(c) => format!("ok:{}|valid={}", cube_key(&c), bool_str(c.is_valid())),
        Err(e) => format!("err:{}", cube_error_name(e)),
    }
}

fn list_set<T: Clone>(l: &mut [T], i: usize, v: T) {
    if i < l.len() {
        l[i] = v;
    }
}

fn swap_list_at<T: Clone>(l: &mut [T], i: usize, j: usize) {
    let a = l[i].clone();
    let b = l[j].clone();
    l[i] = b;
    l[j] = a;
}

fn facelet_fixture_lines() -> Vec<String> {
    let solved = facelets_list(&Cube::SOLVED);
    let mut malformed = solved.clone();
    list_set(&mut malformed, 0, Color::D);
    let mut center = solved.clone();
    swap_list_at(&mut center, 4, 31);
    let mut dup = solved.clone();
    list_set(&mut dup, 8, Color::L);
    list_set(&mut dup, 36, Color::U);
    let mut missing = solved.clone();
    list_set(&mut missing, 9, Color::F);
    list_set(&mut missing, 18, Color::R);
    let mut twist = solved.clone();
    list_set(&mut twist, 8, Color::R);
    list_set(&mut twist, 9, Color::U);
    let mut flip = solved.clone();
    list_set(&mut flip, 5, Color::R);
    list_set(&mut flip, 10, Color::U);
    let mut parity_cube = Cube::SOLVED;
    parity_cube.cp.swap(0, 1);
    let parity = facelets_list(&parity_cube);
    let mut precedence1 = solved.clone();
    list_set(&mut precedence1, 0, Color::D);
    list_set(&mut precedence1, 4, Color::D);
    let mut precedence2 = center.clone();
    swap_list_at(&mut precedence2, 8, 36);
    let mut mirrored = solved.clone();
    swap_list_at(&mut mirrored, 9, 20);
    let cases: Vec<(&str, Vec<Color>)> = vec![
        ("solved", solved),
        ("malformed", malformed),
        ("center", center),
        ("duplicate", dup),
        ("missing", missing),
        ("twist", twist),
        ("flip", flip),
        ("parity", parity),
        ("precedence_counts_before_center", precedence1),
        ("precedence_center_before_perm", precedence2),
        ("mirrored_corner", mirrored.clone()),
    ];
    let mut out: Vec<String> = cases
        .iter()
        .map(|(name, fs)| {
            format!(
                "facelet_case name={} result={}",
                name,
                facelet_result_str(from_facelets_list(fs))
            )
        })
        .collect();
    match from_facelets_list(&mirrored) {
        Ok(c) => out.push(format!(
            "mirror_reencode_equals_input={}",
            bool_str(facelets_list(&c) == mirrored)
        )),
        Err(e) => out.push(format!("mirror_error={}", cube_error_name(e))),
    }
    for (name, c) in base_states() {
        let fs = facelets_list(&c);
        let expected = format!("ok:{}|valid={}", cube_key(&c), bool_str(c.is_valid()));
        out.push(format!(
            "facelet_roundtrip base={} ok={}",
            name,
            bool_str(facelet_result_str(from_facelets_list(&fs)) == expected)
        ));
    }
    out
}

fn bounded_valid_lines() -> Vec<String> {
    let mut dup_cp = Cube::SOLVED;
    dup_cp.cp[0] = dup_cp.cp[1];
    let mut dup_ep = Cube::SOLVED;
    dup_ep.ep[0] = dup_ep.ep[1];
    let mut twist = Cube::SOLVED;
    twist.co[0] = 1;
    let mut flip = Cube::SOLVED;
    flip.eo[0] = 1;
    let mut parity = Cube::SOLVED;
    parity.cp.swap(0, 1);
    let cases = [
        ("solved", Cube::SOLVED),
        ("dup_cp", dup_cp),
        ("dup_ep", dup_ep),
        ("twist", twist),
        ("flip", flip),
        ("parity", parity),
    ];
    cases
        .iter()
        .map(|(name, c)| {
            format!(
                "bounded_valid name={} valid={}",
                name,
                bool_str(c.is_valid())
            )
        })
        .collect()
}

fn raw_is_perm(l: &[u8], n: usize) -> bool {
    if l.len() != n {
        return false;
    }
    (0..n).all(|v| l.iter().filter(|&&x| x as usize == v).count() == 1)
}

fn raw_parity(vals: &[u8]) -> u8 {
    let mut inv = 0usize;
    for i in 0..vals.len() {
        for j in (i + 1)..vals.len() {
            if vals[i] > vals[j] {
                inv += 1;
            }
        }
    }
    (inv % 2) as u8
}

fn raw_is_valid(cp: &[u8], co: &[u8], ep: &[u8], eo: &[u8]) -> bool {
    cp.iter().all(|&v| v < 8)
        && ep.iter().all(|&v| v < 12)
        && co.iter().all(|&v| v < 3)
        && eo.iter().all(|&v| v < 2)
        && raw_is_perm(cp, 8)
        && raw_is_perm(ep, 12)
        && co.iter().map(|&v| v as u32).sum::<u32>() % 3 == 0
        && eo.iter().map(|&v| v as u32).sum::<u32>() % 2 == 0
        && raw_parity(cp) == raw_parity(ep)
}

fn raw_valid_lines() -> Vec<String> {
    let cp = vec![0u8, 1, 2, 3, 4, 5, 6, 7];
    let co = vec![0u8; 8];
    let ep = vec![0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let eo = vec![0u8; 12];
    let mut cp_range = cp.clone();
    cp_range[0] = 8;
    let mut ep_range = ep.clone();
    ep_range[0] = 200;
    let mut co_range = co.clone();
    co_range[0] = 3;
    let mut eo_range = eo.clone();
    eo_range[0] = 2;
    let mut cp255 = cp.clone();
    cp255[0] = 255;
    let mut dup_cp = cp.clone();
    dup_cp[1] = 0;
    let mut dup_ep = ep.clone();
    dup_ep[1] = 0;
    let mut twist = co.clone();
    twist[0] = 1;
    let mut flip = eo.clone();
    flip[0] = 1;
    let parity_cp = vec![1u8, 0, 2, 3, 4, 5, 6, 7];
    type RawValidCase = (&'static str, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>);
    let cases: Vec<RawValidCase> = vec![
        ("solved", cp.clone(), co.clone(), ep.clone(), eo.clone()),
        ("cp_range", cp_range, co.clone(), ep.clone(), eo.clone()),
        ("ep_range", cp.clone(), co.clone(), ep_range, eo.clone()),
        ("co_range", cp.clone(), co_range, ep.clone(), eo.clone()),
        ("eo_range", cp.clone(), co.clone(), ep.clone(), eo_range),
        ("cosolved_range", cp255, co.clone(), ep.clone(), eo.clone()),
        ("dup_cp", dup_cp, co.clone(), ep.clone(), eo.clone()),
        ("dup_ep", cp.clone(), co.clone(), dup_ep, eo.clone()),
        ("twist", cp.clone(), twist, ep.clone(), eo.clone()),
        ("flip", cp.clone(), co.clone(), ep.clone(), flip),
        ("parity", parity_cp, co, ep, eo),
    ];
    cases
        .iter()
        .map(|(name, a, b, c, d)| {
            format!(
                "raw_valid name={} valid={}",
                name,
                bool_str(raw_is_valid(a, b, c, d))
            )
        })
        .collect()
}

fn coord_base_lines() -> Vec<String> {
    base_states()
        .iter()
        .map(|(name, c)| {
            let tw = c.corner_twist();
            let fl = c.edge_flip();
            let sl = c.slice_combination();
            let mut c_tw = *c;
            c_tw.set_corner_twist(tw);
            let mut c_fl = *c;
            c_fl.set_edge_flip(fl);
            let mut c_sl = *c;
            c_sl.set_slice_combination(sl);
            format!(
                "coords base={} twist={} twist_lt={} flip={} flip_lt={} slice={} set_twist_roundtrip={} set_flip_roundtrip={} set_slice_roundtrip={}",
                name,
                tw,
                bool_str((tw as usize) < N_TWIST),
                fl,
                bool_str((fl as usize) < N_FLIP),
                sl,
                bool_str(c_tw.corner_twist() == tw && cube_key(&c_tw) == cube_key(c)),
                bool_str(c_fl.edge_flip() == fl && cube_key(&c_fl) == cube_key(c)),
                bool_str(c_sl.slice_combination() == sl && cube_key(&c_sl) == cube_key(c))
            )
        })
        .collect()
}

fn twist_coord_lines() -> Vec<String> {
    (0..N_TWIST)
        .map(|v| {
            let mut c = Cube::SOLVED;
            c.set_corner_twist(v as u16);
            let got = c.corner_twist() as usize;
            format!(
                "twist v={} got={} ok={} valid={}",
                v,
                got,
                bool_str(got == v),
                bool_str(c.is_valid())
            )
        })
        .collect()
}

fn flip_coord_lines() -> Vec<String> {
    (0..N_FLIP)
        .map(|v| {
            let mut c = Cube::SOLVED;
            c.set_edge_flip(v as u16);
            let got = c.edge_flip() as usize;
            format!(
                "flip v={} got={} ok={} valid={}",
                v,
                got,
                bool_str(got == v),
                bool_str(c.is_valid())
            )
        })
        .collect()
}

fn slice_coord_lines() -> Vec<String> {
    (0..N_SLICE)
        .map(|v| {
            let mut c = Cube::SOLVED;
            c.set_slice_combination(v as u16);
            let got = c.slice_combination() as usize;
            format!(
                "slice v={} got={} ok={} valid={}",
                v,
                got,
                bool_str(got == v),
                bool_str(c.is_valid())
            )
        })
        .collect()
}

fn coordinate_digest_lines() -> Vec<String> {
    let t = twist_coord_lines();
    let f = flip_coord_lines();
    let s = slice_coord_lines();
    vec![
        format!(
            "coord_twist count={} fnv={}",
            t.len(),
            hex_u64(fnv_lines(&t))
        ),
        format!(
            "coord_flip count={} fnv={}",
            f.len(),
            hex_u64(fnv_lines(&f))
        ),
        format!(
            "coord_slice count={} fnv={}",
            s.len(),
            hex_u64(fnv_lines(&s))
        ),
        format!("slice_solved_rank={}", Cube::SOLVED.slice_combination()),
    ]
}

fn notation_sample_lists() -> Vec<Vec<Move>> {
    vec![
        vec![],
        vec![Move(0)],
        vec![Move(0), Move(1), Move(2)],
        Move::ALL.to_vec(),
        vec![Move(4), Move(8), Move(9), Move(13), Move(17)],
        repeat_moves(64, &[Move(0)]),
        repeat_moves(32, &Move::ALL),
    ]
}

fn notation_format_lines() -> Vec<String> {
    notation_sample_lists()
        .iter()
        .map(|ms| {
            let text = format_moves(ms);
            let parsed_ok = match parse_moves(&text) {
                Ok(fixed) => bool_str(fixed.as_slice() == ms.as_slice()),
                Err(_) => "false",
            };
            format!(
                "notation_format moves={} text=\"{}\" parse_ok={}",
                moves_token(ms),
                text,
                parsed_ok
            )
        })
        .collect()
}

fn notation_buffer_lines() -> Vec<String> {
    let m3 = vec![Move(0), Move(1), Move(2)];
    let cases: Vec<(&str, Vec<Move>, usize)> = vec![
        ("empty_cap0", vec![], 0),
        ("three_cap0", m3.clone(), 0),
        ("three_cap6", m3.clone(), 6),
        ("three_cap7", m3.clone(), 7),
        ("three_cap10", m3.clone(), 10),
        ("all18_cap100", Move::ALL.to_vec(), 100),
    ];
    cases
        .iter()
        .map(|(name, ms, cap)| {
            let mut buf = vec![0xAAu8; *cap];
            match write_singmaster(ms, &mut buf) {
                Err(e) => {
                    let ename = match e {
                        NotationError::BufferTooSmall => "BufferTooSmall",
                        _ => "Unknown",
                    };
                    format!(
                        "notation_buf name={} cap={} result=err:{} bytes={}",
                        name,
                        cap,
                        ename,
                        hex_bytes(&buf)
                    )
                }
                Ok(n) => format!(
                    "notation_buf name={} cap={} result=ok len={} bytes={}",
                    name,
                    cap,
                    n,
                    hex_bytes(&buf)
                ),
            }
        })
        .collect()
}

fn parse_inputs() -> Vec<String> {
    let sixty_four = "U ".repeat(64);
    let sixty_three = "U ".repeat(63);
    vec![
        "U".to_string(),
        "U2".to_string(),
        "U'".to_string(),
        "R U R' U'".to_string(),
        "  R\tU'\nR2 \r ".to_string(),
        "".to_string(),
        "   \t\n ".to_string(),
        "U U'".to_string(),
        "u".to_string(),
        "X".to_string(),
        "U3".to_string(),
        "U2'".to_string(),
        "U''".to_string(),
        "M".to_string(),
        "U '".to_string(),
        "R3".to_string(),
        "U  R   F2".to_string(),
        sixty_four.clone(),
        format!("{}U", sixty_four),
        format!("{}X", sixty_four),
        format!("{} U", sixty_four),
        format!("{}X", sixty_three),
        " R ".to_string(),
        "R2\tL'".to_string(),
        "R\u{a0}U".to_string(),
    ]
}

fn escape_input_impl(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{a0}' => out.push_str("\\u00a0"),
            other => out.push(other),
        }
    }
    out
}

fn parse_result_string(s: &str) -> String {
    match parse_moves(s) {
        Ok(fixed) => format!("ok:{}:len={}", moves_token(fixed.as_slice()), fixed.len()),
        Err(e) => {
            let ename = match e {
                ParseError::InvalidToken => "InvalidToken",
                ParseError::TooManyMoves => "TooManyMoves",
                _ => "Unknown",
            };
            format!("err:{}", ename)
        }
    }
}

fn notation_parse_lines() -> Vec<String> {
    parse_inputs()
        .iter()
        .enumerate()
        .map(|(i, s)| {
            format!(
                "notation_parse idx={} input=\"{}\" result={}",
                i,
                escape_input_impl(s),
                parse_result_string(s)
            )
        })
        .collect()
}

fn notation_roundtrip_lines() -> Vec<String> {
    (0..=64)
        .map(|n| {
            let ms: Vec<Move> = (0..n)
                .map(|i| Move::from_index(((i * 7 + 3) % 18) as u8).unwrap())
                .collect();
            let text = format_moves(&ms);
            let text2 = match parse_moves(&text) {
                Ok(fixed) => format_moves(fixed.as_slice()),
                Err(_) => "ERR".to_string(),
            };
            format!(
                "notation_roundtrip n={} same={} len={}",
                n,
                bool_str(text == text2),
                text.len()
            )
        })
        .collect()
}

fn seed_list() -> Vec<u64> {
    let mut out: Vec<u64> = (0..64u64).collect();
    out.push(0x0123_4567_89ab_cdef);
    out.push(0xdead_beef_cafe_babe);
    out.push(u64::MAX);
    out
}

fn seed_lines() -> Vec<String> {
    seed_list()
        .iter()
        .map(|&seed| {
            let c = Cube::from_seed(seed);
            format!("seed seed={} some=true {}", seed, cube_brief(&c))
        })
        .collect()
}

fn seed_digest_line() -> String {
    let lines: Vec<String> = (0..1000u64)
        .map(|s| {
            let c = Cube::from_seed(s);
            format!(
                "{}:{}:{}:{}",
                s,
                hex_u64(fnv_facelets(&c)),
                bool_str(c.is_valid()),
                bool_str(c.is_solved())
            )
        })
        .collect();
    format!(
        "seed_digest_1000 count={} fnv={}",
        lines.len(),
        hex_u64(fnv_lines(&lines))
    )
}

fn seed_dependence_lines() -> Vec<String> {
    let pairs = [(0u64, 1u64), (0, 42), (1, 2), (42, u64::MAX)];
    pairs
        .iter()
        .map(|&(a, b)| {
            format!(
                "seed_pair a={} b={} distinct={}",
                a,
                b,
                bool_str(cube_key(&Cube::from_seed(a)) != cube_key(&Cube::from_seed(b)))
            )
        })
        .collect()
}

fn scramble_seeds() -> Vec<u64> {
    let mut out: Vec<u64> = (0..32u64).collect();
    out.push(0x0123_4567_89ab_cdef);
    out.push(u64::MAX);
    out
}

fn scramble_turns() -> Vec<usize> {
    vec![0, 1, 2, 5, 25, 30, 32, 33, 200, 255]
}

fn canonical_pairs(ms: &[Move]) -> bool {
    if ms.len() <= 1 {
        return true;
    }
    let a = ms[0];
    let b = ms[1];
    let mut mask = [0.0f32; 18];
    Cube::SOLVED.write_canonical_mask(Some(a), &mut mask);
    mask[b.0 as usize] == 1.0 && canonical_pairs(&ms[1..])
}

fn scramble_lines() -> Vec<String> {
    let mut out = Vec::new();
    for seed in scramble_seeds() {
        for &turns in scramble_turns().iter() {
            let (cube, scramble) = Cube::from_scramble(seed, turns as u8);
            let ms = scramble.as_slice().to_vec();
            let expected_len = turns.min(MAX_SCRAMBLE_LEN);
            let mut replay = Cube::SOLVED;
            replay.apply_all(&ms);
            out.push(format!(
                "scramble seed={} turns={} len={} len_ok={} moves={} replay={} canonical={} solved_status={} {}",
                seed,
                turns,
                ms.len(),
                bool_str(ms.len() == expected_len),
                moves_token(&ms),
                bool_str(replay == cube),
                bool_str(canonical_pairs(&ms)),
                bool_str(cube.is_solved()),
                cube_brief(&cube)
            ));
        }
    }
    out
}

fn scramble_digest_line() -> String {
    let turns = [0usize, 1, 25, 32, 255];
    let mut lines = Vec::new();
    for s in 0..128u64 {
        for &t in turns.iter() {
            let (cube, scramble) = Cube::from_scramble(s, t as u8);
            let ms = scramble.as_slice().to_vec();
            lines.push(format!(
                "{}:{}:{}:{}:{}:{}:{}",
                s,
                t,
                ms.len(),
                hex_u64(fnv_facelets(&cube)),
                bool_str(cube.is_valid()),
                bool_str(cube.is_solved()),
                moves_token(&ms)
            ));
        }
    }
    format!(
        "scramble_digest count={} fnv={}",
        lines.len(),
        hex_u64(fnv_lines(&lines))
    )
}

fn obs_string(c: &Cube) -> String {
    let mut obs = [0.0f32; 324];
    c.write_observation(&mut obs);
    obs.iter()
        .map(|&v| if v == 1.0 { "1" } else { "0" })
        .collect::<Vec<_>>()
        .join("")
}

fn observation_lines() -> Vec<String> {
    let mut out = Vec::new();
    for (name, c) in base_states() {
        let obs = obs_string(&c);
        let ones = obs.chars().filter(|&ch| ch == '1').count();
        out.push(format!(
            "obs base={} len={} ones={} bits={}",
            name,
            obs.chars().count(),
            ones,
            obs
        ));
    }
    let mut mask = [0.0f32; 18];
    Cube::SOLVED.write_action_mask(&mut mask);
    let all_ones = mask
        .iter()
        .map(|&v| if v == 1.0 { '1' } else { '0' })
        .collect::<String>();
    out.push(format!("action_mask bits={}", all_ones));
    for (idx, last) in std::iter::once(None)
        .chain(Move::ALL.iter().map(|&m| Some(m)))
        .enumerate()
    {
        let mut cmask = [0.0f32; 18];
        Cube::SOLVED.write_canonical_mask(last, &mut cmask);
        let bits = cmask
            .iter()
            .map(|&v| if v == 1.0 { '1' } else { '0' })
            .collect::<String>();
        let last_str = match last {
            None => "none".to_string(),
            Some(m) => m.0.to_string(),
        };
        out.push(format!("cmask idx={} last={} bits={}", idx, last_str, bits));
    }
    let lines: Vec<String> = (0..100u64)
        .map(|s| obs_string(&Cube::from_seed(s)))
        .collect();
    out.push(format!(
        "obs_digest_100 count={} fnv={}",
        lines.len(),
        hex_u64(fnv_lines(&lines))
    ));
    out
}

fn report_lines() -> Vec<String> {
    let mut out = Vec::new();
    out.push("color_cube_conformance v1".to_string());
    out.push("section moves".to_string());
    out.extend(move_metadata_lines());
    out.push("section transitions".to_string());
    out.extend(transition_lines());
    out.push("section short_sequences".to_string());
    out.extend(short_sequence_lines());
    out.push("section scripted_sequences".to_string());
    out.extend(scripted_sequence_lines());
    out.push("section algebraic".to_string());
    out.extend(algebraic_check_lines());
    out.push("section facelets".to_string());
    out.extend(facelet_fixture_lines());
    out.push("section validity".to_string());
    out.extend(bounded_valid_lines());
    out.extend(raw_valid_lines());
    out.push("section coordinates".to_string());
    out.extend(coord_base_lines());
    out.extend(coordinate_digest_lines());
    out.push("section notation".to_string());
    out.extend(notation_format_lines());
    out.extend(notation_buffer_lines());
    out.extend(notation_parse_lines());
    out.extend(notation_roundtrip_lines());
    out.push("section seeds".to_string());
    out.extend(seed_lines());
    out.push(seed_digest_line());
    out.extend(seed_dependence_lines());
    out.push("section scrambles".to_string());
    out.extend(scramble_lines());
    out.push(scramble_digest_line());
    out.push("section observation".to_string());
    out.extend(observation_lines());
    let count = out.len() + 1;
    out.push(format!("report_lines={}", count));
    out
}

fn main() {
    let lines = report_lines();
    for line in lines {
        println!("{}", line);
    }
}
