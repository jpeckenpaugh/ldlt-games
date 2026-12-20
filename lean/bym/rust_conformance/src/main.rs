//! Rust side of the Lean/Rust conformance oracle for `ldlt-bym`.
//!
//! Output is byte-for-byte identical to `lean/bym/Main.lean`. Run
//! `lean/bym/check_conformance.sh` to compare.

use ldlt_bym::level::{LevelDef, DEMO_LEVEL};
use ldlt_bym::{
    Action, Cell, Creature, CreatureKind, Dir, Event, Game, Pos, Rng, Status, COLS, ROWS,
};

const WALL_ROW: &str = "###################";
const FNV_INIT: u64 = 0xcbf29ce484222325;

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn dir_str(d: Dir) -> &'static str {
    match d {
        Dir::Up => "up",
        Dir::Down => "down",
        Dir::Left => "left",
        Dir::Right => "right",
        Dir::None => "none",
    }
}

fn kind_str(k: CreatureKind) -> &'static str {
    match k {
        CreatureKind::Cat => "cat",
        CreatureKind::Dog => "dog",
        CreatureKind::Squirrel => "squirrel",
        CreatureKind::Snake => "snake",
        CreatureKind::Hawk => "hawk",
        CreatureKind::Owl => "owl",
    }
}

fn status_str(s: Status) -> &'static str {
    match s {
        Status::Playing => "playing",
        Status::Won => "won",
        Status::GameOver => "gameover",
    }
}

fn cell_code(c: Cell) -> &'static str {
    match c {
        Cell::Wall => "0",
        Cell::Empty => "1",
        Cell::Crumb => "2",
        Cell::Cheese => "3",
        Cell::Shield => "4",
        Cell::Speed => "5",
        Cell::Boots => "6",
    }
}

fn action_str(a: Action) -> String {
    match a {
        Action::Move(d) => format!("move:{}", dir_str(d)),
        Action::Jump(d) => format!("jump:{}", dir_str(d)),
        Action::Wait => "wait".to_string(),
    }
}

fn pos_str(p: Pos) -> String {
    format!("{},{}", p.r, p.c)
}

fn event_str(e: &Event) -> String {
    match *e {
        Event::Moved { to } => format!("Moved({})", pos_str(to)),
        Event::Jumped { to } => format!("Jumped({})", pos_str(to)),
        Event::Blocked => "Blocked".to_string(),
        Event::AteCrumb { pos, score } => format!("AteCrumb({},{})", pos_str(pos), score),
        Event::AteCheese { pos } => format!("AteCheese({})", pos_str(pos)),
        Event::GotShield { pos } => format!("GotShield({})", pos_str(pos)),
        Event::GotSpeed { pos } => format!("GotSpeed({})", pos_str(pos)),
        Event::GotBoots { pos } => format!("GotBoots({})", pos_str(pos)),
        Event::BitCat { kind, pos } => format!("BitCat({},{})", kind_str(kind), pos_str(pos)),
        Event::HitBy { kind, pos } => format!("HitBy({},{})", kind_str(kind), pos_str(pos)),
        Event::ShieldAbsorbed { kind, pos } => {
            format!("ShieldAbsorbed({},{})", kind_str(kind), pos_str(pos))
        }
        Event::FriendNudge { kind, pos } => {
            format!("FriendNudge({},{})", kind_str(kind), pos_str(pos))
        }
        Event::LifeLost { lives } => format!("LifeLost({})", lives),
        Event::LevelCleared => "LevelCleared".to_string(),
        Event::GameOver => "GameOver".to_string(),
        Event::Nothing => "Nothing".to_string(),
    }
}

fn events_str(es: &[Event]) -> String {
    let parts: Vec<String> = es.iter().map(event_str).collect();
    format!("[{}]", parts.join(","))
}

fn creature_str(g: &Game, c: &Creature) -> String {
    format!(
        "{}@{};home={};dir={};sc={};rs={};tm={};alive={};fr={}",
        kind_str(c.kind),
        pos_str(c.pos),
        pos_str(c.home),
        dir_str(c.dir),
        c.scared,
        c.respawn,
        c.timer,
        bool_str(c.alive),
        bool_str(g.is_friendly(c))
    )
}

fn creatures_str(g: &Game) -> String {
    let parts: Vec<String> = g.creatures().map(|c| creature_str(g, c)).collect();
    format!("[{}]", parts.join("|"))
}

fn cells_str(g: &Game) -> String {
    let mut out = String::with_capacity(ROWS * COLS);
    for r in 0..ROWS {
        for c in 0..COLS {
            out.push_str(cell_code(g.cell(Pos::new(r as u8, c as u8))));
        }
    }
    out
}

fn state_key(g: &Game) -> String {
    format!(
        "tick={}|status={}|score={}|lives={}|crumbs={}|bb={}|sh={}|sp={}|bc={}|bcd={}|mouse={}|mh={}|md={}|la={}|cc={}|creatures={}|cells={}|events={}",
        g.tick_count(),
        status_str(g.status()),
        g.score(),
        g.lives(),
        g.crumbs_remaining(),
        g.bite_back_ticks(),
        g.shield_ticks(),
        g.speed_ticks(),
        g.boots_charges(),
        g.boots_cooldown(),
        pos_str(g.mouse()),
        pos_str(g.mouse_home()),
        dir_str(g.mouse_dir()),
        action_str(g.last_action()),
        g.creature_count(),
        creatures_str(g),
        cells_str(g),
        events_str(g.events())
    )
}

fn fnv_step(h: u64, byte: u8) -> u64 {
    (h ^ byte as u64).wrapping_mul(0x100000001b3)
}

fn fnv_string(h: u64, s: &str) -> u64 {
    s.bytes().fold(h, fnv_step)
}

fn fnv_line(h: u64, s: &str) -> u64 {
    fnv_string(fnv_string(h, s), "\n")
}

fn digest_lines(lines: &[String]) -> u64 {
    lines.iter().fold(FNV_INIT, |h, l| fnv_line(h, l))
}

fn rng_line(seed: u32) -> String {
    let mut r = Rng::new(seed);
    let u0 = r.next_u32();
    let u1 = r.next_u32();
    let r7 = r.next_range(7);
    let r0 = r.next_range(0);
    let u2 = r.next_u32();
    let r100 = r.next_range(100);
    format!(
        "rng seed={}|u0={}|u1={}|r7={}|r0={}|u2={}|r100={}",
        seed, u0, u1, r7, r0, u2, r100
    )
}

fn one_row_map(row: &'static str) -> [&'static str; ROWS] {
    let mut map = [WALL_ROW; ROWS];
    map[1] = row;
    map
}

fn map2(row1: &'static str, row2: &'static str) -> [&'static str; ROWS] {
    let mut map = [WALL_ROW; ROWS];
    map[1] = row1;
    map[10] = row2;
    map
}

fn open_map() -> [&'static str; ROWS] {
    let mut map = [WALL_ROW; ROWS];
    map[1] = "#M................#";
    for row in map.iter_mut().take(14).skip(2) {
        *row = "#.................#";
    }
    map
}

const MR: Action = Action::Move(Dir::Right);
const ML: Action = Action::Move(Dir::Left);
const MU: Action = Action::Move(Dir::Up);
const MD: Action = Action::Move(Dir::Down);
const MN: Action = Action::Move(Dir::None);
const JR: Action = Action::Jump(Dir::Right);
const JU: Action = Action::Jump(Dir::Up);
const JN: Action = Action::Jump(Dir::None);
const WT: Action = Action::Wait;

fn repeat_actions(pattern: &[Action], n: usize) -> Vec<Action> {
    let mut out = Vec::with_capacity(pattern.len() * n);
    for _ in 0..n {
        out.extend_from_slice(pattern);
    }
    out
}

struct Fixture {
    name: &'static str,
    map: Vec<&'static str>,
    actions: Vec<Action>,
}

fn fixtures() -> Vec<Fixture> {
    let demo_pattern = [
        MR, MR, MD, MD, MR, WT, JR, ML, MU, MD, ML, WT, JU, MR, ML, MD, MU, MR, WT, WT,
    ];
    let open_pattern = [
        MR, MD, ML, MU, WT, MR, MR, JR, MD, WT, ML, MU, JU, MN, JN, WT,
    ];
    let mut cheese_actions = vec![MR, MR];
    cheese_actions.extend(repeat_actions(&[WT], 25));
    cheese_actions.extend([MR, ML, MR, WT, WT]);
    let mut shield_timer = vec![MR];
    shield_timer.extend(repeat_actions(&[WT], 55));
    shield_timer.extend([MR, WT]);
    let mut speed_timer = vec![MR, MR, MD, ML, WT];
    speed_timer.extend(repeat_actions(&[WT], 40));
    speed_timer.push(MR);
    let mut jumpy_boots = vec![MR, JR, MR, JR, MR, MR];
    jumpy_boots.extend(repeat_actions(&[WT], 12));
    jumpy_boots.extend([JR, ML, JN, MR, JR, WT]);
    let mut boots_timer = vec![MR, JR, JR, MD, MU];
    boots_timer.extend(repeat_actions(&[WT], 12));
    boots_timer.extend([JR, JR, WT]);
    let mut squirrel_actions = vec![WT, WT, WT, WT, WT, WT, MR, WT, MR, ML];
    squirrel_actions.extend(repeat_actions(&[WT], 4));
    vec![
        Fixture {
            name: "demo",
            map: DEMO_LEVEL.map.to_vec(),
            actions: repeat_actions(&demo_pattern, 8),
        },
        Fixture {
            name: "open",
            map: open_map().to_vec(),
            actions: repeat_actions(&open_pattern, 6),
        },
        Fixture {
            name: "wall_blocked",
            map: one_row_map("#M#...............#").to_vec(),
            actions: vec![MR, MR, MU, JR, WT, ML, MD, MR],
        },
        Fixture {
            name: "crumb_win",
            map: one_row_map("#M.################").to_vec(),
            actions: vec![MR, MR, WT, JR, MR, WT, MN, JN, WT],
        },
        Fixture {
            name: "crumbs_partial",
            map: one_row_map("#M..###############").to_vec(),
            actions: vec![MR, MD, ML, MR, MR, WT, JR, MR, WT],
        },
        Fixture {
            name: "cat_lives",
            map: one_row_map("#M.C..............#").to_vec(),
            actions: vec![MR, MR, MR, MR, WT, MR, ML, WT, MR],
        },
        Fixture {
            name: "cheese_bite",
            map: map2("#M.oC##############", "#.#################").to_vec(),
            actions: cheese_actions,
        },
        Fixture {
            name: "shield_absorb",
            map: one_row_map("#MS.C##############").to_vec(),
            actions: vec![MR, MR, WT, WT, MR, WT, ML, ML, WT],
        },
        Fixture {
            name: "shield_timer",
            map: one_row_map("#MS              .#").to_vec(),
            actions: shield_timer,
        },
        Fixture {
            name: "speed_timer",
            map: one_row_map("#MV              .#").to_vec(),
            actions: speed_timer,
        },
        Fixture {
            name: "speed_boost",
            map: one_row_map("#MV...#############").to_vec(),
            actions: vec![MR, MR, MR, MR, WT, ML, ML, WT],
        },
        Fixture {
            name: "jumpy_boots",
            map: map2("#MJ#..#############", "#.#################").to_vec(),
            actions: jumpy_boots,
        },
        Fixture {
            name: "boots_timer",
            map: one_row_map("#MJ              .#").to_vec(),
            actions: boots_timer,
        },
        Fixture {
            name: "dog_shield",
            map: one_row_map("#M.S.D#############").to_vec(),
            actions: vec![MR, MR, WT, MR, MR, MR, MR, MR, WT, WT, MR, ML, WT],
        },
        Fixture {
            name: "owl_quiet",
            map: map2("#MO################", "#.#################").to_vec(),
            actions: vec![WT, WT, MR, MR, WT, WT, WT, ML, WT, MR, WT, WT],
        },
        Fixture {
            name: "owl_corridor",
            map: one_row_map("#M.O###############").to_vec(),
            actions: vec![MR, WT, WT, MR, ML, WT, WT, MR],
        },
        Fixture {
            name: "snake_patrol",
            map: map2("#M..N......########", "#.#################").to_vec(),
            actions: vec![WT, WT, WT, WT, ML, WT, MR, MR, WT, WT, WT, WT],
        },
        Fixture {
            name: "snake_danger",
            map: map2("#NM.###############", "#.#################").to_vec(),
            actions: vec![WT, WT, WT, WT, MR, WT, WT],
        },
        Fixture {
            name: "hawk_swoop",
            map: map2("#M......H##########", "#.#################").to_vec(),
            actions: vec![WT, WT, WT, WT, WT, WT, MR, WT, WT, WT],
        },
        Fixture {
            name: "squirrel",
            map: map2("#M...Q.############", "#.#################").to_vec(),
            actions: squirrel_actions,
        },
        Fixture {
            name: "multi_creatures",
            map: map2("#MCCCCCCCCCCCCCCCC#", "#.#################").to_vec(),
            actions: vec![WT, WT, MR, ML, WT, WT, WT],
        },
        Fixture {
            name: "pickups_all",
            map: one_row_map("#MSVJ.............#").to_vec(),
            actions: vec![MR, MR, MR, MR, MR, WT, JR, WT, WT, ML, ML],
        },
        Fixture {
            name: "zero_crumbs",
            map: one_row_map("#M                #").to_vec(),
            actions: vec![WT, MR, MR, JR, WT],
        },
    ]
}

fn trace_lines(f: &Fixture) -> Vec<String> {
    let mut g = Game::from_ascii(ROWS, COLS, &f.map, 42);
    let mut out = vec![format!("trace {} start|{}", f.name, state_key(&g))];
    for (idx, &a) in f.actions.iter().enumerate() {
        g.step(a);
        out.push(format!(
            "trace {} {} {}|{}",
            f.name,
            idx + 1,
            action_str(a),
            state_key(&g)
        ));
    }
    out
}

fn initial_lines() -> Vec<String> {
    let demo = Game::new();
    let open = Game::from_ascii(ROWS, COLS, &open_map(), 42);
    let demo0 = Game::from_ascii(ROWS, COLS, &DEMO_LEVEL.map, 0);
    let demomax = Game::from_ascii(ROWS, COLS, &DEMO_LEVEL.map, u32::MAX);
    vec![
        format!("initial demo|{}", state_key(&demo)),
        format!("initial open42|{}", state_key(&open)),
        format!("initial demo_seed0|{}", state_key(&demo0)),
        format!("initial demo_seedmax|{}", state_key(&demomax)),
    ]
}

fn reset_probe_lines() -> Vec<String> {
    let mut g = Game::new();
    g.step(MR);
    g.step(WT);
    g.reset();
    let level = LevelDef {
        rows: ROWS,
        cols: COLS,
        map: open_map(),
    };
    let mut g2 = Game::new();
    g2.step(MR);
    g2.step(WT);
    g2.reset_with_seed(&level, 123);
    vec![
        format!("reset_probe|{}", state_key(&g)),
        format!("reset_with_seed_probe|{}", state_key(&g2)),
    ]
}

fn seed_trace_lines() -> Vec<String> {
    let seeds = [0u32, 1, 42, u32::MAX];
    let acts = [MR, MR, WT, MD, ML, WT, JR, MR, WT];
    let map = one_row_map("#M.C.S.V.J.o......#");
    let mut out = Vec::new();
    for seed in seeds {
        let mut g = Game::from_ascii(ROWS, COLS, &map, seed);
        out.push(format!("seedtrace seed={} start|{}", seed, state_key(&g)));
        for (idx, &a) in acts.iter().enumerate() {
            g.step(a);
            out.push(format!(
                "seedtrace seed={} {} {}|{}",
                seed,
                idx + 1,
                action_str(a),
                state_key(&g)
            ));
        }
    }
    out
}

fn all_actions() -> [Action; 11] {
    [
        Action::Move(Dir::Up),
        Action::Move(Dir::Down),
        Action::Move(Dir::Left),
        Action::Move(Dir::Right),
        Action::Move(Dir::None),
        Action::Jump(Dir::Up),
        Action::Jump(Dir::Down),
        Action::Jump(Dir::Left),
        Action::Jump(Dir::Right),
        Action::Jump(Dir::None),
        Action::Wait,
    ]
}

fn bounded_walk(
    name: &str,
    pref: &mut Vec<usize>,
    depth: usize,
    g: &Game,
    actions: &[Action],
    out: &mut Vec<String>,
) {
    if depth == 0 {
        return;
    }
    for (i, &a) in actions.iter().enumerate() {
        let mut g2 = g.clone();
        g2.step(a);
        pref.push(i);
        let seq = pref
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(".");
        out.push(format!("bounded f={} seq={}|{}", name, seq, state_key(&g2)));
        bounded_walk(name, pref, depth - 1, &g2, actions, out);
        pref.pop();
    }
}

fn bounded_summary_lines() -> Vec<String> {
    let actions = all_actions();
    let fixtures = [
        ("bounded_win", one_row_map("#M.################")),
        ("bounded_owl", one_row_map("#MO...............#")),
        (
            "bounded_cheese",
            map2("#M.oC##############", "#.#################"),
        ),
    ];
    fixtures
        .iter()
        .map(|(name, map)| {
            let initial = Game::from_ascii(ROWS, COLS, map, 42);
            let mut lines = Vec::new();
            let mut pref = Vec::new();
            bounded_walk(name, &mut pref, 3, &initial, &actions, &mut lines);
            format!(
                "bounded {} transitions={} fnv={}",
                name,
                lines.len(),
                digest_lines(&lines)
            )
        })
        .collect()
}

fn report() -> String {
    let mut lines = vec!["bym_conformance v1".to_string()];
    for seed in [0u32, 1, 42, 0xC0FFEE, 0xDEADBEEF, 0xFFFFFFFF] {
        lines.push(rng_line(seed));
    }
    lines.extend(initial_lines());
    for f in fixtures() {
        lines.extend(trace_lines(&f));
    }
    lines.extend(reset_probe_lines());
    lines.extend(seed_trace_lines());
    lines.extend(bounded_summary_lines());
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn main() {
    print!("{}", report());
}
