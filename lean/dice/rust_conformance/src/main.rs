//! Rust/Lean differential conformance oracle for `ldlt-dice`.
//!
//! Emits the canonical report compared byte-for-byte with `Main.lean`.

use ldlt_dice::{Dice, Die, Rolls, ScriptedRolls};
use ldlt_rng::SplitMix64;

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn hex64(x: u64) -> String {
    format!("{x:016X}")
}

fn fmt_u8_list(xs: &[u8]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn fmt_hex_list(xs: &[u64]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(|x| hex64(*x)).collect::<Vec<_>>().join(",")
    }
}

fn fmt_opt_u8(v: Option<u8>) -> String {
    match v {
        None => "none".to_string(),
        Some(x) => format!("some({x})"),
    }
}

fn fmt_die_opt(d: Option<Die>) -> String {
    match d {
        None => "none".to_string(),
        Some(x) => format!("some(sides={})", x.sides()),
    }
}

fn fmt_dice_opt(d: Option<Dice>) -> String {
    match d {
        None => "none".to_string(),
        Some(x) => format!("some(count={},sides={})", x.count(), x.sides()),
    }
}

fn fmt_script_opt(s: Option<ScriptedRolls>) -> String {
    match s {
        None => "none".to_string(),
        Some(x) => format!("some(len={})", x.len()),
    }
}

fn fmt_script_step(res: Option<(u8, ScriptedRolls)>) -> String {
    match res {
        None => "none".to_string(),
        Some((v, s)) => format!(
            "some({v}) position={} remaining={} finished={}",
            s.position(),
            s.remaining(),
            bool_str(s.is_finished())
        ),
    }
}

fn splitmix_draws(n: usize, mut rng: SplitMix64) -> (Vec<u64>, SplitMix64) {
    let mut out = Vec::new();
    for _ in 0..n {
        out.push(rng.next_u64());
    }
    (out, rng)
}

fn die_summary(res: Option<(Vec<u8>, SplitMix64)>) -> String {
    match res {
        None => "none".to_string(),
        Some((faces, rng)) => format!("rolls={} state={}", fmt_u8_list(&faces), hex64(rng.state())),
    }
}

fn pool_summary(res: Option<(Rolls, SplitMix64)>) -> String {
    match res {
        None => "none".to_string(),
        Some((r, rng)) => format!(
            "rolls={} sum={} state={}",
            fmt_u8_list(r.as_slice()),
            r.sum(),
            hex64(rng.state())
        ),
    }
}

fn die_rolls(die: Die, n: usize, seed: u64) -> Option<(Vec<u8>, SplitMix64)> {
    let mut rng = SplitMix64::new(seed);
    let mut faces = Vec::new();
    for _ in 0..n {
        faces.push(die.roll(&mut rng));
    }
    Some((faces, rng))
}

fn roll_pool(count: u8, sides: u8, seed: u64) -> Option<(Rolls, SplitMix64)> {
    let mut dice = Dice::new(count, sides)?;
    let mut rng = SplitMix64::new(seed);
    let rolls = dice.roll(&mut rng);
    Some((rolls, rng))
}

fn mixed_stream(seed: u64) -> Option<(Vec<u8>, SplitMix64)> {
    let mut rng = SplitMix64::new(seed);
    let mut faces = Vec::new();
    faces.push(Die::d6().roll(&mut rng));
    faces.push(Die::d20().roll(&mut rng));
    for (count, sides) in [(2u8, 6u8), (3, 20), (4, 8), (16, 255)] {
        let mut dice = Dice::new(count, sides)?;
        let rolls = dice.roll(&mut rng);
        faces.extend_from_slice(rolls.as_slice());
    }
    Some((faces, rng))
}

fn script_roll(s: &ScriptedRolls, sides: u8) -> Option<(u8, ScriptedRolls)> {
    let mut next = s.clone();
    next.roll(sides).map(|v| (v, next))
}

fn script_next(s: &ScriptedRolls) -> Option<(u8, ScriptedRolls)> {
    let mut next = s.clone();
    next.next().map(|v| (v, next))
}

fn script_rolls(s: &ScriptedRolls, sides: u8, n: usize) -> Option<(Vec<u8>, ScriptedRolls)> {
    let mut cur = s.clone();
    let mut faces = Vec::new();
    for _ in 0..n {
        faces.push(cur.roll(sides)?);
    }
    Some((faces, cur))
}

fn script_nexts(s: &ScriptedRolls, n: usize) -> Option<(Vec<u8>, ScriptedRolls)> {
    let mut cur = s.clone();
    let mut faces = Vec::new();
    for _ in 0..n {
        faces.push(cur.next()?);
    }
    Some((faces, cur))
}

enum ScriptAction {
    Roll(u8),
    Next,
    Reset,
}

fn run_script_actions(name: &str, start: &ScriptedRolls, actions: &[ScriptAction]) -> Vec<String> {
    let mut cur = start.clone();
    let mut lines = Vec::new();
    for action in actions {
        match action {
            ScriptAction::Roll(sides) => {
                let res = script_roll(&cur, *sides);
                lines.push(format!(
                    "{name} roll sides={} -> {}",
                    sides,
                    fmt_script_step(res.clone())
                ));
                if let Some((_, next_script)) = res {
                    cur = next_script;
                }
            }
            ScriptAction::Next => {
                let res = script_next(&cur);
                lines.push(format!("{name} next -> {}", fmt_script_step(res.clone())));
                if let Some((_, next_script)) = res {
                    cur = next_script;
                }
            }
            ScriptAction::Reset => {
                cur.reset();
                lines.push(format!(
                    "{name} reset position={} remaining={} finished={}",
                    cur.position(),
                    cur.remaining(),
                    bool_str(cur.is_finished())
                ));
            }
        }
    }
    lines
}

fn constructor_lines() -> Vec<String> {
    let mut lines = Vec::new();
    for sides in [0u8, 1, 2, 3, 6, 20, 255] {
        lines.push(format!(
            "die_new sides={sides} -> {}",
            fmt_die_opt(Die::new(sides))
        ));
    }
    lines.push(format!("die_d6 sides={}", Die::d6().sides()));
    lines.push(format!("die_d20 sides={}", Die::d20().sides()));
    lines.push(format!("die_default sides={}", Die::default().sides()));

    for count in [0u8, 1, 2, 15, 16, 17, 255] {
        lines.push(format!(
            "dice_new count={count} sides=6 -> {}",
            fmt_dice_opt(Dice::new(count, 6))
        ));
    }
    for sides in [0u8, 1, 2, 6, 20, 255] {
        lines.push(format!(
            "dice_new count=1 sides={sides} -> {}",
            fmt_dice_opt(Dice::new(1, sides))
        ));
    }
    for (count, sides) in [(16u8, 255u8), (17, 255), (255, 255)] {
        lines.push(format!(
            "dice_new count={count} sides={sides} -> {}",
            fmt_dice_opt(Dice::new(count, sides))
        ));
    }
    lines.push(format!(
        "dice_d6 count={} sides={}",
        Dice::d6().count(),
        Dice::d6().sides()
    ));
    lines.push(format!(
        "dice_d20 count={} sides={}",
        Dice::d20().count(),
        Dice::d20().sides()
    ));
    lines.push(format!(
        "dice_default count={} sides={}",
        Dice::default().count(),
        Dice::default().sides()
    ));
    lines.push(format!(
        "dice_die count=5 sides=8 -> {}",
        fmt_die_opt(Dice::new(5, 8).map(|d| d.die()))
    ));
    lines.push(format!("dice_d6_die sides={}", Dice::d6().die().sides()));
    lines.push(format!("dice_d20_die sides={}", Dice::d20().die().sides()));

    lines.push(format!(
        "scripted_from_slice len=0 -> {}",
        fmt_script_opt(ScriptedRolls::from_slice(&[]))
    ));
    lines.push(format!(
        "scripted_from_slice len=1 -> {}",
        fmt_script_opt(ScriptedRolls::from_slice(&[3]))
    ));
    lines.push(format!(
        "scripted_from_slice len=256 -> {}",
        fmt_script_opt(ScriptedRolls::from_slice(&vec![3u8; 256]))
    ));
    lines.push(format!(
        "scripted_from_slice len=257 -> {}",
        fmt_script_opt(ScriptedRolls::from_slice(&vec![3u8; 257]))
    ));
    let empty = ScriptedRolls::empty();
    lines.push(format!(
        "scripted_empty len={} empty={} remaining={} position={} finished={}",
        empty.len(),
        bool_str(empty.is_empty()),
        empty.remaining(),
        empty.position(),
        bool_str(empty.is_finished())
    ));
    lines
}

fn golden_lines_for(seed: u64) -> Vec<String> {
    let seed_str = hex64(seed);
    let (draws, rng) = splitmix_draws(3, SplitMix64::new(seed));
    let mut lines = Vec::new();
    lines.push(format!(
        "splitmix seed={seed_str} draws={} state={}",
        fmt_hex_list(&draws),
        hex64(rng.state())
    ));
    lines.push(format!(
        "die_d6 seed={seed_str} {}",
        die_summary(die_rolls(Die::d6(), 5, seed))
    ));
    lines.push(format!(
        "die_d20 seed={seed_str} {}",
        die_summary(die_rolls(Die::d20(), 5, seed))
    ));
    lines.push(format!(
        "dice_2d6 seed={seed_str} {}",
        pool_summary(roll_pool(2, 6, seed))
    ));
    lines.push(format!(
        "dice_5d6 seed={seed_str} {}",
        pool_summary(roll_pool(5, 6, seed))
    ));
    lines.push(format!(
        "dice_3d20 seed={seed_str} {}",
        pool_summary(roll_pool(3, 20, seed))
    ));
    lines.push(format!(
        "mixed_stream seed={seed_str} {}",
        die_summary(mixed_stream(seed))
    ));
    lines
}

fn golden_lines() -> Vec<String> {
    let seeds = [
        0u64,
        1,
        42,
        99,
        0x1234,
        0xDEAD_BEEF_CAFE_BABE,
        0xFFFF_FFFF_FFFF_FFFF,
    ];
    seeds
        .iter()
        .flat_map(|seed| golden_lines_for(*seed))
        .collect()
}

fn pool_boundary_lines() -> Vec<String> {
    let mut lines = Vec::new();
    for seed in [0u64, 42] {
        let seed_str = hex64(seed);
        lines.push(format!(
            "pool_1d2 seed={seed_str} {}",
            pool_summary(roll_pool(1, 2, seed))
        ));
        lines.push(format!(
            "pool_16d2 seed={seed_str} {}",
            pool_summary(roll_pool(16, 2, seed))
        ));
        lines.push(format!(
            "pool_16d255 seed={seed_str} {}",
            pool_summary(roll_pool(16, 255, seed))
        ));
    }
    lines
}

fn rolls_lines() -> Vec<String> {
    let mut lines = Vec::new();
    let empty = Rolls::new();
    let empty_iter: Vec<u8> = empty.iter().copied().collect();
    lines.push(format!(
        "rolls_new len={} empty={} sum={} total={} get0={} iter={}",
        empty.len(),
        bool_str(empty.is_empty()),
        empty.sum(),
        empty.total(),
        fmt_opt_u8(empty.get(0)),
        fmt_u8_list(&empty_iter)
    ));
    let res = roll_pool(5, 6, 0);
    let detail = match res {
        None => "none".to_string(),
        Some((r, _)) => {
            let iter: Vec<u8> = r.iter().copied().collect();
            format!(
                "len={} empty={} slice={} iter={} get0={} get4={} get5={} index0={} index3={} sum={} total={}",
                r.len(),
                bool_str(r.is_empty()),
                fmt_u8_list(r.as_slice()),
                fmt_u8_list(&iter),
                fmt_opt_u8(r.get(0)),
                fmt_opt_u8(r.get(4)),
                fmt_opt_u8(r.get(5)),
                r[0],
                r[3],
                r.sum(),
                r.total()
            )
        }
    };
    lines.push(format!("rolls_5d6 seed=0 {detail}"));
    let (sum_val, reverse_sum, perm_sum) = match res {
        None => (0u32, 0u32, 0u32),
        Some((r, _)) => {
            let sum_val = r.sum();
            let reverse_sum: u32 = r.as_slice().iter().rev().map(|&x| u32::from(x)).sum();
            let perm = [r[4], r[3], r[2], r[1], r[0]];
            let perm_sum: u32 = perm.iter().map(|&x| u32::from(x)).sum();
            (sum_val, reverse_sum, perm_sum)
        }
    };
    lines.push(format!(
        "rolls_sum_order seed=0 sum={sum_val} reverse_sum={reverse_sum} perm_sum={perm_sum}"
    ));
    lines
}

fn scripted_lines() -> Vec<String> {
    let mut lines = Vec::new();

    match ScriptedRolls::from_slice(&[2, 1, 2, 5, 2]) {
        None => lines.push("scripted_replay from_slice=none".to_string()),
        Some(s) => {
            lines.push(format!(
                "scripted_replay init len={} empty={} remaining={} position={} finished={}",
                s.len(),
                bool_str(s.is_empty()),
                s.remaining(),
                s.position(),
                bool_str(s.is_finished())
            ));
            let actions = [
                ScriptAction::Roll(6),
                ScriptAction::Roll(6),
                ScriptAction::Roll(6),
                ScriptAction::Roll(6),
                ScriptAction::Roll(6),
                ScriptAction::Roll(6),
                ScriptAction::Next,
                ScriptAction::Reset,
            ];
            lines.extend(run_script_actions("scripted_replay", &s, &actions));
            let mut reset_s = s.clone();
            reset_s.reset();
            match script_rolls(&reset_s, 6, 5) {
                None => lines.push("scripted_replay after_reset=none".to_string()),
                Some((faces, s2)) => lines.push(format!(
                    "scripted_replay after_reset values={} position={} remaining={} finished={}",
                    fmt_u8_list(&faces),
                    s2.position(),
                    s2.remaining(),
                    bool_str(s2.is_finished())
                )),
            }
            let mut r1 = s.clone();
            r1.reset();
            let mut r2 = r1.clone();
            r2.reset();
            lines.push(format!(
                "scripted_replay reset_twice_equal={}",
                bool_str(r1 == r2)
            ));
        }
    }

    match ScriptedRolls::from_slice(&[0, 7, 6, 1]) {
        None => lines.push("scripted_invalid from_slice=none".to_string()),
        Some(s) => {
            lines.push(format!(
                "scripted_invalid init len={} remaining={} position={}",
                s.len(),
                s.remaining(),
                s.position()
            ));
            for sides in [6u8, 8, 1, 0] {
                let res = script_roll(&s, sides);
                lines.push(format!(
                    "scripted_invalid roll sides={sides} -> {}",
                    fmt_script_step(res)
                ));
            }
        }
    }

    match ScriptedRolls::from_slice(&[5, 7, 6, 1]) {
        None => lines.push("scripted_retry from_slice=none".to_string()),
        Some(s) => {
            let actions = [
                ScriptAction::Roll(6),
                ScriptAction::Roll(6),
                ScriptAction::Roll(8),
                ScriptAction::Next,
                ScriptAction::Next,
                ScriptAction::Next,
                ScriptAction::Roll(6),
            ];
            lines.extend(run_script_actions("scripted_retry", &s, &actions));
        }
    }

    match ScriptedRolls::from_slice(&[1, 2, 3]) {
        None => lines.push("scripted_iter from_slice=none".to_string()),
        Some(s) => {
            lines.push(format!(
                "scripted_iter init len={} remaining={} position={} finished={}",
                s.len(),
                s.remaining(),
                s.position(),
                bool_str(s.is_finished())
            ));
            let actions = [
                ScriptAction::Next,
                ScriptAction::Next,
                ScriptAction::Next,
                ScriptAction::Next,
                ScriptAction::Reset,
            ];
            lines.extend(run_script_actions("scripted_iter", &s, &actions));
            match script_nexts(&s, 3) {
                None => lines.push("scripted_iter collect=none".to_string()),
                Some((faces, s2)) => lines.push(format!(
                    "scripted_iter collect values={} position={} remaining={} finished={}",
                    fmt_u8_list(&faces),
                    s2.position(),
                    s2.remaining(),
                    bool_str(s2.is_finished())
                )),
            }
        }
    }

    match ScriptedRolls::from_slice(&vec![3u8; 256]) {
        None => lines.push("scripted_capacity from_slice=none".to_string()),
        Some(s) => {
            lines.push(format!(
                "scripted_capacity len={} remaining={} position={} finished={}",
                s.len(),
                s.remaining(),
                s.position(),
                bool_str(s.is_finished())
            ));
            let actions = [ScriptAction::Roll(6), ScriptAction::Reset];
            lines.extend(run_script_actions("scripted_capacity", &s, &actions));
        }
    }

    match roll_pool(5, 6, 0) {
        None => lines.push("scripted_replay_dice seed=0 pool=none".to_string()),
        Some((rolls, _)) => match ScriptedRolls::from_slice(rolls.as_slice()) {
            None => lines.push("scripted_replay_dice seed=0 from_slice=none".to_string()),
            Some(s) => match script_rolls(&s, 6, 5) {
                None => lines.push("scripted_replay_dice seed=0 replay=none".to_string()),
                Some((faces, s2)) => lines.push(format!(
                    "scripted_replay_dice seed=0 rolls={} replay={} finished={}",
                    fmt_u8_list(rolls.as_slice()),
                    fmt_u8_list(&faces),
                    bool_str(s2.is_finished())
                )),
            },
        },
    }

    match ScriptedRolls::from_slice(&[2, 1, 2, 5, 2]) {
        None => lines.push("scripted_reset_deterministic from_slice=none".to_string()),
        Some(s) => match script_rolls(&s, 6, 3) {
            None => lines.push("scripted_reset_deterministic consume=none".to_string()),
            Some((_, s3)) => {
                let mut r = s3.clone();
                r.reset();
                let replay_str = match script_rolls(&r, 6, 5) {
                    None => "none".to_string(),
                    Some((faces, _)) => fmt_u8_list(&faces),
                };
                let mut r2 = r.clone();
                r2.reset();
                lines.push(format!(
                    "scripted_reset_deterministic consumed=3 position={} remaining={} finished={} replay={} reset_twice_equal={}",
                    r.position(),
                    r.remaining(),
                    bool_str(r.is_finished()),
                    replay_str,
                    bool_str(r == r2)
                ));
            }
        },
    }

    lines
}

fn report() -> String {
    let mut lines = vec![
        "dice_conformance report v1".to_string(),
        "[constructors]".to_string(),
    ];
    lines.extend(constructor_lines());
    lines.push("[golden]".to_string());
    lines.extend(golden_lines());
    lines.extend(pool_boundary_lines());
    lines.push("[rolls]".to_string());
    lines.extend(rolls_lines());
    lines.push("[scripted]".to_string());
    lines.extend(scripted_lines());
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn main() {
    print!("{}", report());
}
