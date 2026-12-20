//! Rust side of the Lean/Rust conformance oracle for `ldlt-umpire`.
//!
//! The output is kept byte-for-byte identical to `lean/umpire/Main.lean`.
//! Run `lean/umpire/check_conformance.sh` to compare both reports.

use std::collections::{HashSet, VecDeque};

use ldlt_umpire::hash::fnv1a64;
use ldlt_umpire::{
    ai_move, contract_fingerprint, help, manifest, manual, parse_event, parse_intent,
    write_event_json, write_journal_line, Authority, Event, EventLog, Fnv1a64, Intent,
    JournalEntry, Move, Outcome, Phase, RejectReason, State, ABI_VERSION,
};

fn hex_u64(n: u64) -> String {
    format!("0x{:016x}", n)
}

fn phase_str(p: Phase) -> &'static str {
    match p {
        Phase::Idle => "idle",
        Phase::Playing => "playing",
        Phase::MatchOver => "match_over",
    }
}

fn state_key(s: &State) -> String {
    format!(
        "phase={}|round={}|rounds={}|seed={}|wins={}|losses={}|draws={}|commitment={}|moves={}",
        phase_str(s.phase),
        s.round,
        s.rounds,
        s.seed,
        s.wins,
        s.losses,
        s.draws,
        hex_u64(s.commitment),
        s.moves_this_round
    )
}

fn intent_key(intent: &Intent) -> String {
    match intent {
        Intent::NewMatch { seed, rounds } => {
            format!("new_match(seed={},rounds={})", seed, rounds)
        }
        Intent::PlayMove { mv } => format!("play_move({})", mv.as_char()),
        Intent::Reset => "reset".to_string(),
    }
}

fn render_event(event: Event) -> String {
    let mut buf = [0u8; 512];
    let len = write_event_json(&mut buf, event).expect("event fits");
    String::from_utf8(buf[..len].to_vec()).expect("utf8")
}

fn render_intent(intent: Intent) -> String {
    match intent {
        Intent::NewMatch { seed, rounds } => format!(
            "{{\"intent\":\"new_match\",\"seed\":{},\"rounds\":{}}}",
            seed, rounds
        ),
        Intent::PlayMove { mv } => {
            format!("{{\"intent\":\"play_move\",\"move\":\"{}\"}}", mv.as_char())
        }
        Intent::Reset => "{\"intent\":\"reset\"}".to_string(),
    }
}

fn events_key_from_events(events: &[Event]) -> String {
    events
        .iter()
        .map(|&e| render_event(e))
        .collect::<Vec<_>>()
        .join(";")
}

fn events_key(log: &EventLog) -> String {
    let events: Vec<Event> = log.iter().collect();
    events_key_from_events(&events)
}

fn render_journal_entry(entry: JournalEntry) -> String {
    let mut buf = [0u8; 1024];
    let len = write_journal_line(&mut buf, entry).expect("journal line fits");
    String::from_utf8(buf[..len].to_vec()).expect("utf8")
}

fn contract_lines() -> Vec<String> {
    vec![
        format!("contract abi={}", ABI_VERSION),
        format!("contract fingerprint={}", hex_u64(contract_fingerprint())),
    ]
}

fn ai_report() -> Vec<String> {
    let seeds: [u64; 5] = [0, 1, 42, 0xDEAD_BEEF_CAFE_BABE, 0xFFFF_FFFF_FFFF_FFFF];
    let mut out = Vec::new();
    for seed in seeds {
        for round in 0..=10u8 {
            out.push(format!(
                "ai seed={} round={} move={}",
                seed,
                round,
                ai_move(seed, round).as_char()
            ));
        }
    }
    out
}

fn fnv_report() -> Vec<String> {
    vec![
        format!("fnv empty={}", hex_u64(fnv1a64(b""))),
        format!("fnv a={}", hex_u64(fnv1a64(b"a"))),
        format!("fnv foobar={}", hex_u64(fnv1a64(b"foobar"))),
        format!(
            "fnv line={}",
            hex_u64(fnv1a64(
                b"{\"event\":\"rejected\",\"reason\":\"no_match\"}\n"
            ))
        ),
    ]
}

fn sample_events() -> Vec<Event> {
    vec![
        Event::MatchStarted {
            seed: 42,
            rounds: 5,
        },
        Event::MoveAccepted {
            round: 1,
            mv: Move::Rock,
        },
        Event::AiMoved {
            round: 1,
            mv: Move::Paper,
        },
        Event::RoundResolved {
            round: 1,
            outcome: Outcome::Loss,
            wins: 0,
            losses: 1,
            draws: 0,
        },
        Event::MatchOver {
            wins: 1,
            losses: 3,
            draws: 1,
            hash: 0x0123_4567_89ab_cdef,
        },
        Event::Rejected {
            reason: RejectReason::InvalidMove,
        },
        Event::MatchOver {
            wins: 0,
            losses: 0,
            draws: 0,
            hash: 1,
        },
        Event::MatchStarted { seed: 0, rounds: 9 },
        Event::MoveAccepted {
            round: 9,
            mv: Move::Scissors,
        },
        Event::RoundResolved {
            round: 9,
            outcome: Outcome::Draw,
            wins: 9,
            losses: 9,
            draws: 9,
        },
        Event::MatchOver {
            wins: 0,
            losses: 0,
            draws: 0,
            hash: 0,
        },
        Event::Rejected {
            reason: RejectReason::NoMatch,
        },
    ]
}

fn event_json_report() -> Vec<String> {
    let mut out = Vec::new();
    for (i, event) in sample_events().into_iter().enumerate() {
        out.push(format!("event_json {} {}", i, render_event(event)));
    }
    out.push(format!(
        "event_json longest {}",
        render_event(Event::RoundResolved {
            round: 255,
            outcome: Outcome::Win,
            wins: 255,
            losses: 255,
            draws: 255,
        })
    ));
    out.push(format!(
        "event_json maxhash {}",
        render_event(Event::MatchOver {
            wins: 255,
            losses: 255,
            draws: 255,
            hash: 0xFFFF_FFFF_FFFF_FFFF,
        })
    ));
    out
}

fn journal_line_report() -> Vec<String> {
    let entries = [
        JournalEntry {
            seq: 0,
            event: Event::MatchStarted {
                seed: 42,
                rounds: 5,
            },
        },
        JournalEntry {
            seq: 5,
            event: Event::Rejected {
                reason: RejectReason::NoMatch,
            },
        },
        JournalEntry {
            seq: 4_294_967_295,
            event: Event::MatchOver {
                wins: 1,
                losses: 3,
                draws: 1,
                hash: 0x0123_4567_89ab_cdef,
            },
        },
    ];
    entries
        .into_iter()
        .enumerate()
        .map(|(i, entry)| format!("journal_line {} {}", i, render_journal_entry(entry)))
        .collect()
}

fn intent_parse_inputs() -> Vec<String> {
    vec![
        "{\"intent\":\"new_match\",\"seed\":42,\"rounds\":5}".into(),
        "{\"intent\":\"play_move\",\"move\":\"R\"}".into(),
        "{\"intent\":\"reset\"}".into(),
        "{\"intent\":\"new_match\",\"seed\":7}".into(),
        " \t{ \"rounds\" : 5 ,\n \"intent\" : \"new_match\" , \"seed\" : 42 }\r\n".into(),
        "{\"move\":\"S\",\"intent\":\"play_move\"}\n".into(),
        "{\"intent\":\"new_match\",\"seed\":18446744073709551615,\"rounds\":9}".into(),
        "{\"intent\":\"new_match\",\"seed\":0,\"rounds\":1}".into(),
        "{\"intent\":\"play_move\",\"move\":\"s\"}".into(),
        "{\"intent\":\"reset\",\"intent\":\"reset\"}".into(),
        "{\"intent\":\"reset\",\"seed\":1}".into(),
        "{\"intent\":\"reset\",}".into(),
        "{}".into(),
        "".into(),
        "  \n\t".into(),
        "{\"intent\":\"bogus\"}".into(),
        "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":5,\"extra\":0}".into(),
        "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":5,\"rounds\":5}".into(),
        "{\"intent\":\"play_move\"}".into(),
        "{\"intent\":\"play_move\",\"move\":\"RR\"}".into(),
        "{\"intent\":\"play_move\",\"move\":\"\"}".into(),
        "{\"intent\":\"play_move\",\"move\":\"X\"}".into(),
        "{\"intent\":\"play_move\",\"move\":\"R\",\"move\":\"P\"}".into(),
        "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":0}".into(),
        "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":10}".into(),
        "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":256}".into(),
        "{\"intent\":\"new_match\",\"seed\":18446744073709551616,\"rounds\":5}".into(),
        "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":999999999999999999999999}".into(),
        "{\"intent\":\"new_match\",\"seed\":-1}".into(),
        "{\"intent\":\"new_match\",\"seed\":1.0}".into(),
        "{\"intent\":\"new_match\",\"seed\":1".into(),
        "{\"intent\":\"res\\et\"}".into(),
        "not json".into(),
        "{\"intent\":\"reset\"} trailing".into(),
        "{\"intent\":\"new_match\",\"seed\":\"1\",\"rounds\":5}".into(),
    ]
}

fn event_parse_inputs() -> Vec<String> {
    let mut out: Vec<String> = sample_events()
        .into_iter()
        .map(|ev| format!("{}\n", render_event(ev)))
        .collect();
    let extra = [
        " \t{ \"rounds\" : 5 ,\n \"event\" : \"match_started\" , \"seed\" : 42 }\r\n",
        "{\"move\":\"r\",\"round\":1,\"event\":\"move_accepted\"}",
        "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"WIN\",\"wins\":1,\"losses\":0,\"draws\":0,\"move\":\"R\"}",
        "{\"hash\":\"0x0000000000000001\",\"draws\":0,\"losses\":0,\"wins\":0,\"event\":\"match_over\"}",
        "{\"reason\":\"no_match\",\"event\":\"rejected\"}",
        "{\"event\":\"ai_moved\",\"round\":3,\"move\":\"S\"}",
    ];
    let bad = [
        "",
        "  \n",
        "{}",
        "{\"event\":\"bogus\"}",
        "{\"event\":\"match_started\",\"seed\":1,\"rounds\":5,\"extra\":1}",
        "{\"event\":\"match_started\",\"seed\":1,\"rounds\":5,\"rounds\":5}",
        "{\"event\":\"match_started\",\"seed\":1}",
        "{\"event\":\"match_started\",\"rounds\":5}",
        "{\"event\":\"match_started\",\"seed\":1,\"rounds\":256}",
        "{\"event\":\"match_started\",\"seed\":1,\"rounds\":5,\"round\":1}",
        "{\"event\":\"move_accepted\",\"round\":256,\"move\":\"R\"}",
        "{\"event\":\"move_accepted\",\"round\":1,\"move\":\"X\"}",
        "{\"event\":\"move_accepted\",\"round\":1,\"move\":\"RR\"}",
        "{\"event\":\"move_accepted\",\"round\":1,\"move\":\"R\",\"seed\":1}",
        "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"WIN\",\"wins\":1,\"losses\":0}",
        "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"win\",\"wins\":1,\"losses\":0,\"draws\":0}",
        "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"DRAW\",\"wins\":0,\"losses\":0,\"draws\":0,\"hash\":\"0x0000000000000001\"}",
        "{\"event\":\"match_over\",\"wins\":1,\"losses\":0,\"draws\":0,\"hash\":\"0x1\"}",
        "{\"event\":\"match_over\",\"wins\":1,\"losses\":0,\"draws\":0,\"hash\":\"0x0123456789ABCDEF\"}",
        "{\"event\":\"match_over\",\"wins\":1,\"losses\":0,\"draws\":0,\"hash\":\"0x0123456789abcde\"}",
        "{\"event\":\"rejected\",\"reason\":\"nope\"}",
        "{\"event\":\"rejected\"}",
        "{\"event\":\"rejected\",\"reason\":\"no_match\",\"seed\":1}",
        "{\"event\":\"round_resolved\",\"round\":1,\"result\":\"WIN\",\"wins\":256,\"losses\":0,\"draws\":0}",
        "{\"event\":\"match_started\",\"seed\":18446744073709551616,\"rounds\":5}",
        "{\"event\":\"rejected\",\"reason\":\"no_match\"} trailing",
        "not json",
    ];
    out.extend(extra.iter().map(|s| (*s).to_string()));
    out.extend(bad.iter().map(|s| (*s).to_string()));
    out
}

fn parse_intent_report() -> Vec<String> {
    intent_parse_inputs()
        .into_iter()
        .enumerate()
        .map(|(i, line)| match parse_intent(line.as_bytes()) {
            Ok(intent) => format!("parse_intent {} ok {}", i, intent_key(&intent)),
            Err(e) => format!("parse_intent {} err {}", i, e.as_str()),
        })
        .collect()
}

fn parse_event_report() -> Vec<String> {
    event_parse_inputs()
        .into_iter()
        .enumerate()
        .map(|(i, line)| match parse_event(line.as_bytes()) {
            Ok(ev) => format!("parse_event {} ok {}", i, render_event(ev)),
            Err(e) => format!("parse_event {} err {}", i, e.as_str()),
        })
        .collect()
}

fn j_new(seed: u64, rounds: u8) -> String {
    format!(
        "{{\"intent\":\"new_match\",\"seed\":{},\"rounds\":{}}}",
        seed, rounds
    )
}

fn j_new_default(seed: u64) -> String {
    format!("{{\"intent\":\"new_match\",\"seed\":{}}}", seed)
}

fn j_move(mv: &str) -> String {
    format!("{{\"intent\":\"play_move\",\"move\":\"{}\"}}", mv)
}

fn j_reset() -> String {
    "{\"intent\":\"reset\"}".to_string()
}

fn match_transcript(seed: u64, rounds: u8, moves: &[&str]) -> Vec<String> {
    let mut out = vec![j_new(seed, rounds)];
    out.extend(moves.iter().map(|m| j_move(m)));
    out
}

fn transcript_for_rounds() -> Vec<String> {
    let mut out = Vec::new();
    for i in 0..9u8 {
        let rounds = i + 1;
        let seed = 100 + rounds as u64;
        let moves: Vec<&str> = (0..rounds)
            .map(|j| match j % 3 {
                0 => "R",
                1 => "P",
                _ => "S",
            })
            .collect();
        out.extend(match_transcript(seed, rounds, &moves));
    }
    out
}

fn budget_transcript(count: usize) -> Vec<String> {
    (0..count).map(|_| j_move("R")).collect()
}

fn scripted_transcripts() -> Vec<(String, Vec<String>)> {
    let mut out = vec![
        (
            "full_match_seed42".to_string(),
            match_transcript(42, 5, &["R", "P", "S", "R", "P"]),
        ),
        ("best_of_1".to_string(), match_transcript(7, 1, &["R"])),
        (
            "rounds_9_max_seed".to_string(),
            match_transcript(
                18_446_744_073_709_551_615,
                9,
                &["R", "P", "S", "R", "P", "S", "R", "P", "S"],
            ),
        ),
        (
            "rejections_and_reset".to_string(),
            vec![
                j_move("R"),
                j_new(42, 0),
                j_new(42, 10),
                j_new(42, 5),
                j_move("R"),
                j_move("p"),
                j_reset(),
                j_move("S"),
                j_new_default(9),
                j_move("S"),
                j_reset(),
            ],
        ),
        (
            "wire_parse_failures".to_string(),
            vec![
                j_new(1, 2),
                "{\"intent\":\"play_move\",\"move\":\"X\"}".into(),
                "{\"intent\":\"new_match\",\"seed\":1,\"rounds\":256}".into(),
                "{\"intent\":\"new_match\",\"seed\":18446744073709551616,\"rounds\":5}".into(),
                "{\"intent\":\"unknown\"}".into(),
                "{\"intent\":\"reset\",\"seed\":1}".into(),
                "{\"intent\":\"new_match\",\"seed\":1,\"extra\":0}".into(),
                "{\"intent\":\"play_move\"}".into(),
                "{\"intent\":\"play_move\",\"move\":\"RR\"}".into(),
                "{\"seed\":2,\"rounds\":1,\"intent\":\"new_match\"}".into(),
                "{\"intent\":\"play_move\",\"move\":\"r\"}".into(),
                "{\"intent\":\"play_move\",\"move\":\"R\"}".into(),
                "".into(),
                "  \n\t".into(),
            ],
        ),
        (
            "new_match_from_any_phase".to_string(),
            vec![
                j_new(5, 3),
                j_move("R"),
                j_move("P"),
                j_new(6, 2),
                j_move("S"),
                j_move("R"),
                j_move("P"),
                j_new(8, 1),
                j_move("P"),
                j_reset(),
            ],
        ),
    ];
    let mut overflow = budget_transcript(40);
    overflow.extend([j_new(11, 2), j_move("R"), j_move("P"), j_reset()]);
    out.push(("journal_ring_overflow".to_string(), overflow));
    out.push((
        "different_seed_a".to_string(),
        match_transcript(42, 3, &["R", "R", "R"]),
    ));
    out.push((
        "different_seed_b".to_string(),
        match_transcript(43, 3, &["R", "R", "R"]),
    ));
    out.push((
        "seed_zero_rounds2".to_string(),
        match_transcript(0, 2, &["R", "P"]),
    ));
    let mut all_rounds = transcript_for_rounds();
    all_rounds.extend([j_move("R"), j_reset()]);
    out.push(("all_round_counts_1_to_9".to_string(), all_rounds));
    out
}

fn run_transcript_lines(name: &str, inputs: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut authority = Authority::new();
    for (idx, line) in inputs.iter().enumerate() {
        match parse_intent(line.as_bytes()) {
            Err(e) => {
                out.push(format!("trace {} {} parse_err {}", name, idx, e.as_str()));
            }
            Ok(intent) => {
                let log = authority.apply(intent);
                out.push(format!(
                    "trace {} {} intent {}",
                    name,
                    idx,
                    intent_key(&intent)
                ));
                for ev in log.iter() {
                    out.push(format!("event {} {} {}", name, idx, render_event(ev)));
                }
                out.push(format!(
                    "state {} {} {}",
                    name,
                    idx,
                    state_key(authority.state())
                ));
                out.push(format!(
                    "journal {} {} len={} dropped={} next_seq={}",
                    name,
                    idx,
                    authority.journal().len(),
                    authority.journal().dropped(),
                    authority.journal().next_seq()
                ));
                for entry in authority.journal().iter() {
                    out.push(format!(
                        "jline {} {} {}",
                        name,
                        idx,
                        render_journal_entry(entry)
                    ));
                }
            }
        }
    }
    out
}

fn transcript_report() -> Vec<String> {
    let mut out = Vec::new();
    for (name, inputs) in scripted_transcripts() {
        out.extend(run_transcript_lines(&name, &inputs));
    }
    out
}

fn journal_rebuild_events() -> Vec<Event> {
    vec![
        Event::MatchStarted {
            seed: 42,
            rounds: 5,
        },
        Event::Rejected {
            reason: RejectReason::NoMatch,
        },
        Event::MoveAccepted {
            round: 1,
            mv: Move::Rock,
        },
        Event::AiMoved {
            round: 1,
            mv: Move::Paper,
        },
        Event::RoundResolved {
            round: 1,
            outcome: Outcome::Loss,
            wins: 0,
            losses: 1,
            draws: 0,
        },
    ]
}

fn show_rebuilt(label: &str, result: Option<ldlt_umpire::EventJournal>) -> Vec<String> {
    match result {
        None => vec![format!("{} none", label)],
        Some(j) => {
            let mut out = vec![format!(
                "{} ok len={} next_seq={} dropped={}",
                label,
                j.len(),
                j.next_seq(),
                j.dropped()
            )];
            for entry in j.iter() {
                out.push(format!("{} entry {}", label, render_journal_entry(entry)));
            }
            out
        }
    }
}

fn journal_rebuild_report() -> Vec<String> {
    let events = journal_rebuild_events();
    let many = vec![
        Event::Rejected {
            reason: RejectReason::OutOfTurn,
        };
        33
    ];
    let mut out = Vec::new();
    out.extend(show_rebuilt(
        "from_events sample",
        ldlt_umpire::EventJournal::from_events(&events, 10, 2),
    ));
    out.extend(show_rebuilt(
        "from_events empty",
        ldlt_umpire::EventJournal::from_events(&[], 0, 0),
    ));
    out.extend(show_rebuilt(
        "from_events exact",
        ldlt_umpire::EventJournal::from_events(&events, 5, 0),
    ));
    out.extend(show_rebuilt(
        "from_events underflow",
        ldlt_umpire::EventJournal::from_events(&events, 4, 0),
    ));
    out.extend(show_rebuilt(
        "from_events overcap",
        ldlt_umpire::EventJournal::from_events(&many, 33, 0),
    ));
    out
}

fn direct_report() -> Vec<String> {
    let latched = State {
        phase: Phase::Playing,
        round: 2,
        rounds: 5,
        seed: 5,
        wins: 0,
        losses: 0,
        draws: 0,
        commitment: Fnv1a64::OFFSET_BASIS,
        moves_this_round: 1,
    };
    let mut latched_mut = latched;
    let latched_log = latched_mut.apply(Intent::PlayMove { mv: Move::Paper });
    let mut out = vec![
        format!("latched before {}", state_key(&latched)),
        format!("latched after {}", state_key(&latched_mut)),
        format!("latched unchanged {}", latched_mut == latched),
        format!("latched events {}", events_key(&latched_log)),
    ];

    let mut base = State::new();
    base.apply(Intent::NewMatch {
        seed: 99,
        rounds: 5,
    });
    base.apply(Intent::PlayMove { mv: Move::Rock });
    base.apply(Intent::PlayMove { mv: Move::Paper });
    let snap = base.snapshot();
    let suffix = [Move::Scissors, Move::Rock, Move::Paper];
    let mut orig_state = base;
    let mut orig_events = Vec::new();
    for &mv in &suffix {
        let log = orig_state.apply(Intent::PlayMove { mv });
        orig_events.extend(log.iter());
    }
    let mut restored = State::new();
    restored.restore(snap);
    let mut rest_state = restored;
    let mut rest_events = Vec::new();
    for &mv in &suffix {
        let log = rest_state.apply(Intent::PlayMove { mv });
        rest_events.extend(log.iter());
    }
    out.push(format!("snapshot equal {}", snap == restored));
    out.push(format!("snapshot final {}", state_key(&orig_state)));
    out.push(format!(
        "snapshot suffix equal {}",
        orig_state == rest_state && orig_events == rest_events
    ));
    out.push(format!(
        "snapshot events {}",
        events_key_from_events(&orig_events)
    ));

    let mut auth1 = Authority::new();
    auth1.apply(Intent::NewMatch { seed: 3, rounds: 2 });
    let auth_state = *auth1.state();
    let auth_hash = auth1.state().hash();
    let mut auth2 = auth1;
    auth2.record(Event::Rejected {
        reason: RejectReason::InvalidMove,
    });
    let mut auth3 = auth2;
    auth3.reset();
    let last = auth2
        .journal()
        .iter()
        .last()
        .map(render_journal_entry)
        .unwrap_or_else(|| "-".to_string());
    out.push(format!(
        "record state unchanged {}",
        *auth2.state() == auth_state
    ));
    out.push(format!(
        "record hash unchanged {}",
        auth2.state().hash() == auth_hash
    ));
    out.push(format!(
        "record journal len={} next_seq={} last={}",
        auth2.journal().len(),
        auth2.journal().next_seq(),
        last
    ));
    out.push(format!("reset state {}", state_key(auth3.state())));
    out.push(format!(
        "reset journal len={} dropped={} next_seq={}",
        auth3.journal().len(),
        auth3.journal().dropped(),
        auth3.journal().next_seq()
    ));
    out.push(format!(
        "from_parts equal {}",
        Authority::from_parts(*auth2.state(), *auth2.journal()) == auth2
    ));
    out
}

fn walk_actions() -> Vec<Intent> {
    let seeds: [u64; 3] = [0, 1, 42];
    let rounds: [u8; 5] = [0, 1, 2, 3, 10];
    let mut out = Vec::new();
    for seed in seeds {
        for r in rounds {
            out.push(Intent::NewMatch { seed, rounds: r });
        }
    }
    out.extend([
        Intent::PlayMove { mv: Move::Rock },
        Intent::PlayMove { mv: Move::Paper },
        Intent::PlayMove { mv: Move::Scissors },
        Intent::Reset,
    ]);
    out
}

fn bounded_walk() -> (Vec<String>, usize) {
    let actions = walk_actions();
    let initial = State::new();
    let mut queue = VecDeque::new();
    let mut visited: HashSet<String> = HashSet::new();
    let mut lines: Vec<String> = Vec::new();
    let mut count = 0usize;
    visited.insert(state_key(&initial));
    queue.push_back(initial);
    count += 1;
    while let Some(s) = queue.pop_front() {
        let from_key = state_key(&s);
        for &intent in &actions {
            let mut next = s;
            let log = next.apply(intent);
            let key = state_key(&next);
            let tr = format!(
                "{}|{}|{}|{}",
                from_key,
                render_intent(intent),
                key,
                events_key(&log)
            );
            lines.push(tr);
            if visited.insert(key) {
                queue.push_back(next);
                count += 1;
            }
        }
    }
    (lines, count)
}

fn fnv_lines(lines: &[String]) -> u64 {
    let mut hash = Fnv1a64::new();
    for line in lines {
        hash.write(line.as_bytes());
        hash.write(b"\n");
    }
    hash.finish()
}

fn bounded_report(lines: &[String], count: usize, transitions: usize) -> Vec<String> {
    vec![
        format!("bounded_states {}", count),
        format!("bounded_transitions {}", transitions),
        format!("bounded_fnv {}", hex_u64(fnv_lines(lines))),
    ]
}

fn main() {
    let (mut bounded_lines, bounded_states) = bounded_walk();
    bounded_lines.sort();
    let bounded_transitions = bounded_lines.len();

    let mut fixed = Vec::new();
    fixed.extend(contract_lines());
    fixed.extend(ai_report());
    fixed.extend(fnv_report());
    fixed.extend(event_json_report());
    fixed.extend(journal_line_report());
    fixed.extend(parse_intent_report());
    fixed.extend(parse_event_report());
    fixed.extend(transcript_report());
    fixed.extend(direct_report());
    fixed.extend(journal_rebuild_report());
    fixed.extend(bounded_report(
        &bounded_lines,
        bounded_states,
        bounded_transitions,
    ));

    if std::env::var("UMPIRE_CONFORMANCE_VERBOSE").is_ok() {
        for line in &bounded_lines {
            println!("{}", line);
        }
    }

    let mut report = fixed.join("\n");
    report.push_str("\nmanifest_begin\n");
    report.push_str(manifest());
    report.push_str("manifest_end\nhelp_begin\n");
    report.push_str(help());
    report.push_str("help_end\nmanual_begin\n");
    report.push_str(manual());
    report.push_str("manual_end\n");
    print!("{}", report);
}
