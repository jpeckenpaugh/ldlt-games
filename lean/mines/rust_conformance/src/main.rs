//! Rust side of the Lean/Rust conformance oracle for `ldlt-mines`.
//!
//! The output format is kept byte-for-byte identical to `lean/mines/Main.lean`.
//! Run `lean/mines/check_conformance.sh` to compare them.

use ldlt_mines::{Action, ActionType, BoardState, Rules, StepResult};

const FULL64: u64 = u64::MAX;

fn bit(cell: u8) -> u64 {
    1u64 << cell
}

fn rev(cell: u8) -> Action {
    Action {
        action_type: ActionType::Reveal,
        cell,
    }
}

fn flg(cell: u8) -> Action {
    Action {
        action_type: ActionType::Flag,
        cell,
    }
}

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn action_kind_string(kind: ActionType) -> &'static str {
    match kind {
        ActionType::Reveal => "reveal",
        ActionType::Flag => "flag",
    }
}

fn action_string(a: &Action) -> String {
    format!("{}:{}", action_kind_string(a.action_type), a.cell)
}

fn result_string(r: &StepResult) -> String {
    format!(
        "valid={},new={},hit={},term={},won={}",
        bool_str(r.valid_move),
        r.newly_revealed,
        bool_str(r.hit_bomb),
        bool_str(r.terminal),
        bool_str(r.won)
    )
}

fn board_key(b: &BoardState) -> String {
    let adj: Vec<String> = (0..64usize).map(|i| b.adj_counts[i].to_string()).collect();
    format!(
        "seed={}|nb={}|mc={}|st={}|ms={}|mine={}|adj={}|rev={}|flag={}|det={}|term={}|won={}",
        b.seed,
        b.num_bombs,
        b.move_count,
        b.strikes,
        b.rules.max_strikes,
        b.mine_mask,
        adj.join(","),
        b.revealed_mask,
        b.flagged_mask,
        b.detonated_mask,
        bool_str(b.is_terminal),
        bool_str(b.is_won)
    )
}

fn observation_tokens(b: &BoardState) -> String {
    let mut obs = [0f32; 64];
    b.get_observation(&mut obs);
    let tokens: Vec<String> = obs
        .iter()
        .map(|&v| {
            if v == -2.0 {
                "D".to_string()
            } else if v == -0.5 {
                "F".to_string()
            } else if v == -1.0 {
                "H".to_string()
            } else {
                let mut found = None;
                for n in 0..9u32 {
                    if v == (n as f32) / 10.0 {
                        found = Some(n);
                        break;
                    }
                }
                match found {
                    Some(n) => format!("E{n}"),
                    None => "?".to_string(),
                }
            }
        })
        .collect();
    tokens.join(",")
}

fn action_mask_tokens(b: &BoardState) -> String {
    let mut mask = [0f32; 64];
    b.get_action_mask(&mut mask);
    let mut s = String::new();
    for &v in mask.iter() {
        if v == 1.0 {
            s.push('1');
        } else if v == 0.0 {
            s.push('0');
        } else {
            s.push('?');
        }
    }
    s
}

fn fnv_step(h: u64, byte: u8) -> u64 {
    (h ^ (byte as u64)).wrapping_mul(0x100_0000_01b3)
}

fn fnv_line(mut h: u64, line: &str) -> u64 {
    for &b in line.as_bytes() {
        h = fnv_step(h, b);
    }
    fnv_step(h, b'\n')
}

fn digest_lines(lines: &[String]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for line in lines {
        h = fnv_line(h, line);
    }
    h
}

fn masks_up_to_two() -> Vec<u64> {
    let mut out = vec![0u64];
    for i in 0..64u8 {
        out.push(bit(i));
    }
    for i in 0..64u8 {
        for j in (i + 1)..64u8 {
            out.push(bit(i) | bit(j));
        }
    }
    out
}

fn seeded_cases() -> Vec<(u64, u8, u8)> {
    let mut seeds: Vec<u64> = (0..17u64).collect();
    seeds.push(0x0123_4567_89AB_CDEF);
    seeds.push(u64::MAX);
    let bombs: [u8; 12] = [0, 1, 2, 3, 5, 8, 10, 20, 32, 63, 64, 200];
    let rules: [u8; 2] = [1, 3];
    let mut out = Vec::new();
    for &seed in &seeds {
        for &nb in &bombs {
            for &ms in &rules {
                out.push((seed, nb, ms));
            }
        }
    }
    out
}

fn seeded_board_lines() -> Vec<String> {
    seeded_cases()
        .into_iter()
        .map(|(seed, bombs, ms)| {
            let b = BoardState::new(seed, bombs, Rules { max_strikes: ms });
            format!(
                "seed={}|in_bombs={}|ms={}|{}|obs={}|amask={}",
                seed,
                bombs,
                ms,
                board_key(&b),
                observation_tokens(&b),
                action_mask_tokens(&b)
            )
        })
        .collect()
}

fn from_mask_board_lines() -> Vec<String> {
    masks_up_to_two()
        .into_iter()
        .map(|mask| {
            let b = BoardState::from_mine_mask(mask, Rules { max_strikes: 1 });
            format!(
                "in_mask={}|{}|obs={}|amask={}",
                mask,
                board_key(&b),
                observation_tokens(&b),
                action_mask_tokens(&b)
            )
        })
        .collect()
}

fn transition_lines() -> Vec<String> {
    let mut out = Vec::new();
    for mask in masks_up_to_two() {
        let b = BoardState::from_mine_mask(mask, Rules { max_strikes: 1 });
        for kind in [ActionType::Reveal, ActionType::Flag] {
            for cell in 0..66u8 {
                let mut nb = b.clone();
                let a = Action {
                    action_type: kind,
                    cell,
                };
                let r = nb.step(a);
                out.push(format!(
                    "in_mask={}|a={}|r={}|next={}",
                    mask,
                    action_string(&a),
                    result_string(&r),
                    board_key(&nb)
                ));
            }
        }
    }
    out
}

fn run_trace(name: &str, initial: BoardState, actions: &[Action]) -> Vec<String> {
    let mut out = vec![format!(
        "trace {} start|{}|obs={}|amask={}",
        name,
        board_key(&initial),
        observation_tokens(&initial),
        action_mask_tokens(&initial)
    )];
    let mut cur = initial;
    for &action in actions {
        let mut next = cur.clone();
        let r = next.step(action);
        out.push(format!(
            "trace {} {} -> {}|{}|obs={}|amask={}",
            name,
            action_string(&action),
            result_string(&r),
            board_key(&next),
            observation_tokens(&next),
            action_mask_tokens(&next)
        ));
        cur = next;
    }
    out
}

fn trace_seeded(name: &str, seed: u64, bombs: u8, ms: u8, actions: &[Action]) -> Vec<String> {
    let initial = BoardState::new(seed, bombs, Rules { max_strikes: ms });
    run_trace(name, initial, actions)
}

fn trace_mask(name: &str, mask: u64, ms: u8, actions: &[Action]) -> Vec<String> {
    let initial = BoardState::from_mine_mask(mask, Rules { max_strikes: ms });
    run_trace(name, initial, actions)
}

fn scripted_traces() -> Vec<String> {
    let mut out = Vec::new();

    out.extend(trace_seeded(
        "seeded_42_10",
        42,
        10,
        1,
        &[
            rev(27),
            flg(0),
            rev(0),
            flg(0),
            rev(0),
            flg(5),
            rev(5),
            flg(5),
            rev(5),
            rev(64),
            flg(64),
            flg(255),
            rev(255),
            rev(63),
        ],
    ));

    out.extend(trace_seeded(
        "seeded_clamp_200",
        9,
        200,
        1,
        &[rev(0), flg(1), rev(1), flg(1), rev(1)],
    ));

    out.extend(trace_seeded(
        "seeded_zero_bombs",
        5,
        0,
        1,
        &[rev(0), rev(1), flg(2)],
    ));

    out.extend(trace_seeded(
        "seeded_63_bombs_win",
        1234,
        63,
        3,
        &[rev(0), rev(1), flg(2)],
    ));

    out.extend(trace_mask(
        "mask_single_relocation",
        bit(10),
        1,
        &[rev(10), rev(10), flg(0), rev(0), flg(0), rev(0)],
    ));

    out.extend(trace_mask(
        "mask_flag_before_first_reveal",
        bit(5),
        1,
        &[flg(6), rev(5), flg(6), rev(6)],
    ));

    out.extend(trace_mask(
        "mask_cascade_flag_block",
        bit(0) | bit(27),
        1,
        &[flg(9), rev(63), rev(9), flg(9), rev(9)],
    ));

    out.extend(trace_mask(
        "mask_strikes_shielded",
        bit(0) | bit(1) | bit(2),
        3,
        &[
            rev(8),
            rev(0),
            rev(1),
            rev(1),
            rev(2),
            rev(9),
            flg(10),
            rev(64),
        ],
    ));

    let mut survive_win = vec![rev(8), rev(0)];
    survive_win.extend((0..64u8).map(rev));
    out.extend(trace_mask(
        "mask_strike_survive_win",
        bit(0),
        3,
        &survive_win,
    ));

    out.extend(trace_mask(
        "mask_full_unwinnable",
        FULL64,
        2,
        &[rev(0), rev(1), rev(2), flg(0), rev(64)],
    ));

    out.extend(trace_mask(
        "mask_zero_flag_win",
        0,
        1,
        &[flg(5), rev(0), flg(5), rev(5), rev(6)],
    ));

    out.extend(trace_mask(
        "mask_max_zero",
        bit(0),
        0,
        &[rev(8), rev(0), rev(1)],
    ));

    out.extend(trace_mask(
        "mask_flag_reject_reveal",
        bit(3),
        1,
        &[flg(3), rev(3), flg(3), rev(3), flg(5), flg(5)],
    ));

    out
}

fn golden_lines() -> Vec<String> {
    let cases: [(u64, u8); 5] = [(42, 10), (6, 1), (1, 5), (7, 3), (0, 0)];
    cases
        .into_iter()
        .map(|(seed, bombs)| {
            let b = BoardState::new(seed, bombs, Rules { max_strikes: 1 });
            format!("golden seed={}|bombs={}|mask={}", seed, bombs, b.mine_mask)
        })
        .collect()
}

fn main() {
    let seeded = seeded_board_lines();
    let from_mask = from_mask_board_lines();
    let transitions = transition_lines();
    let scripted = scripted_traces();
    let goldens = golden_lines();

    println!("mines_conformance v1");
    println!("seeded_boards {}", seeded.len());
    println!("seeded_boards_fnv {}", digest_lines(&seeded));
    println!("from_mask_boards {}", from_mask.len());
    println!("from_mask_boards_fnv {}", digest_lines(&from_mask));
    println!("from_mask_transitions {}", transitions.len());
    println!("from_mask_transitions_fnv {}", digest_lines(&transitions));
    println!("scripted_traces {}", scripted.len());
    println!("scripted_traces_fnv {}", digest_lines(&scripted));
    for line in goldens {
        println!("{line}");
    }
    for line in scripted {
        println!("{line}");
    }
}
