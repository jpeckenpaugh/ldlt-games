//! Rust side of the Lean/Rust conformance oracle for `ldlt-theseus`.
//!
//! Output is kept byte-for-byte identical to `lean/theseus/Main.lean`.
//! Run `lean/theseus/check_conformance.sh` to compare both reports.

use std::fmt::Write as _;

use ldlt_theseus::{
    Action, Cell, Direction, Maze, Mode, Policy, RandomPolicy, RunSummary, Status, StepResult,
    Theseus, TurnDirection, GOAL_TIMEOUT, N_CELLS, N_OBS,
};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn bit_str(b: bool) -> &'static str {
    if b {
        "1"
    } else {
        "0"
    }
}

fn dir_letter(d: Direction) -> &'static str {
    match d {
        Direction::North => "N",
        Direction::East => "E",
        Direction::South => "S",
        Direction::West => "W",
    }
}

fn mode_str(m: Mode) -> &'static str {
    match m {
        Mode::Explore => "explore",
        Mode::Goal => "goal",
    }
}

fn status_str(s: Status) -> &'static str {
    match s {
        Status::Running => "running",
        Status::Solved => "solved",
    }
}

fn turn_str(t: TurnDirection) -> &'static str {
    match t {
        TurnDirection::Clockwise => "cw",
        TurnDirection::CounterClockwise => "ccw",
    }
}

fn opt_dir_str(o: Option<Direction>) -> &'static str {
    match o {
        Some(d) => dir_letter(d),
        None => "-",
    }
}

fn cell_of(n: usize) -> Cell {
    Cell::from_index(n as u8).unwrap()
}

fn opt_cell_str(o: Option<Cell>) -> String {
    match o {
        Some(c) => c.index().to_string(),
        None => "-".to_string(),
    }
}

fn result_string(r: &StepResult) -> String {
    format!(
        "valid={}|moved={}|bumped={}|reached={}|timedout={}|from={}|to={}|dir={}|mode={}|status={}|adv={}",
        bool_str(r.valid),
        bool_str(r.moved),
        bool_str(r.bumped),
        bool_str(r.reached_goal),
        bool_str(r.timed_out),
        r.from.index(),
        r.to.index(),
        dir_letter(r.direction),
        mode_str(r.mode),
        status_str(r.status),
        bool_str(r.advanced())
    )
}

fn memory_string(m: &Theseus) -> String {
    m.memory().iter().map(|&d| dir_letter(d)).collect()
}

fn bool_mask_string(mask: &[f32]) -> String {
    let mut s = String::new();
    for &v in mask {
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

fn obs_array(m: &Theseus) -> [f32; N_OBS] {
    let mut obs = [0f32; N_OBS];
    m.write_observation(&mut obs);
    obs
}

fn obs_string_from(m: &Theseus, obs: &[f32; N_OBS]) -> String {
    let mut tokens = Vec::with_capacity(N_OBS);
    for (i, &v) in obs.iter().enumerate() {
        if i == 165 {
            let expected = m.goal_moves() as f32 / GOAL_TIMEOUT as f32;
            assert_eq!(v, expected, "goalMoves observation slot mismatch");
            tokens.push(format!("g{}", m.goal_moves()));
        } else if v == 1.0 {
            tokens.push("1".to_string());
        } else if v == 0.0 {
            tokens.push("0".to_string());
        } else {
            tokens.push(format!("?{}", v));
        }
    }
    tokens.join(",")
}

fn entry_from_obs(obs: &[f32; N_OBS]) -> Option<Direction> {
    Direction::ALL
        .into_iter()
        .find(|&d| obs[160 + d.index()] == 1.0)
}

fn compact_state(m: &Theseus) -> String {
    let obs = obs_array(m);
    let entry = entry_from_obs(&obs);
    let lock = obs[164] == 1.0;
    let just = obs[167] == 1.0;
    let mut action_mask = [0f32; 4];
    m.write_action_mask(&mut action_mask);
    let mut open_mask = [0f32; 4];
    m.write_open_mask(&mut open_mask);
    let mut s = String::new();
    write!(
        s,
        "maze={}:{}|mem={}|pos={}|head={}|goal={}|mode={}|entry={}|lock={}|just={}|gm={}|rm={}|status={}|turn={}|key={}|am={}|om={}",
        m.maze().horizontal_mask(),
        m.maze().vertical_mask(),
        memory_string(m),
        m.position().index(),
        dir_letter(m.heading()),
        m.goal().index(),
        mode_str(m.mode()),
        opt_dir_str(entry),
        bit_str(lock),
        bit_str(just),
        m.goal_moves(),
        m.run_moves(),
        status_str(m.status()),
        turn_str(m.turn_direction()),
        m.state_key(),
        bool_mask_string(&action_mask),
        bool_mask_string(&open_mask)
    )
    .unwrap();
    s
}

fn full_state(m: &Theseus) -> String {
    let obs = obs_array(m);
    format!("{}|obs={}", compact_state(m), obs_string_from(m, &obs))
}

fn summary_option_string(out: &Option<RunSummary>) -> String {
    match out {
        None => "none".to_string(),
        Some(s) => format!(
            "some(steps={},moves={},bumps={},timeouts={})",
            s.steps, s.moves, s.bumps, s.timeouts
        ),
    }
}

fn option_nat_string(out: &Option<u32>) -> String {
    match out {
        None => "none".to_string(),
        Some(n) => format!("some({})", n),
    }
}

fn auto_field(m: &Theseus) -> String {
    let mut c = m.clone();
    match c.autopilot_step() {
        None => format!("auto=none|next={}", compact_state(&c)),
        Some(r) => format!(
            "auto=some({})|next={}",
            result_string(&r),
            compact_state(&c)
        ),
    }
}

fn fnv_init() -> u64 {
    0xcbf2_9ce4_8422_2325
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
    let mut h = fnv_init();
    for line in lines {
        h = fnv_line(h, line);
    }
    h
}

fn reconfigured_maze() -> Maze {
    let mut m = Maze::open();
    m.set_wall(cell_of(0), Direction::North, false);
    m.set_wall(cell_of(0), Direction::West, false);
    m.set_wall(cell_of(6), Direction::East, true);
    m.toggle_wall(cell_of(12), Direction::South);
    m.toggle_wall(cell_of(18), Direction::North);
    m.set_wall(cell_of(4), Direction::South, true);
    m.set_wall(cell_of(20), Direction::East, false);
    m.toggle_wall(cell_of(24), Direction::South);
    m.set_wall(cell_of(7), Direction::West, true);
    m.toggle_wall(cell_of(18), Direction::East);
    m
}

fn named_mazes() -> Vec<(&'static str, Maze)> {
    vec![
        ("open", Maze::open()),
        ("boundary", Maze::boundary()),
        ("zero_masks", Maze::from_masks(0, 0)),
        ("custom", Maze::from_masks(0x12345678, 0x0abcdef1)),
        ("video1", Maze::from_masks(0x3fa514df, 0x21cfdd61)),
        ("getty", Maze::from_masks(0x3ec5491f, 0x23d6bbf1)),
        ("all_bits", Maze::from_masks(0xffffffff, 0xffffffff)),
        ("reconfigured", reconfigured_maze()),
    ]
}

fn exhaustive_mazes() -> Vec<(&'static str, Maze)> {
    vec![
        ("open", Maze::open()),
        ("custom", Maze::from_masks(0x12345678, 0x0abcdef1)),
        ("video1", Maze::from_masks(0x3fa514df, 0x21cfdd61)),
        ("reconfigured", reconfigured_maze()),
        ("all_bits", Maze::from_masks(0xffffffff, 0xffffffff)),
    ]
}

fn dir_of_index(n: usize) -> Direction {
    Direction::ALL[n % 4]
}

fn apply_pattern(t: &mut Theseus, pat: u32) {
    if pat != 0 {
        for i in 0..N_CELLS {
            t.set_memory(cell_of(i), dir_of_index(i % 4));
        }
    }
}

fn canonical(maze: Maze, pat: u32, pos: Cell, mode: Mode, turn: TurnDirection) -> Theseus {
    let mut t = Theseus::with_turn(maze, pos, cell_of(12), turn);
    match mode {
        Mode::Explore => t.start_explore(pos),
        Mode::Goal => t.start_goal_run(pos),
    }
    apply_pattern(&mut t, pat);
    t
}

fn direction_lines() -> Vec<String> {
    Direction::ALL
        .iter()
        .map(|&d| {
            format!(
                "direction {}|idx={}|opp={}|cw={}|ccw={}|dr={}|dc={}",
                dir_letter(d),
                d.index(),
                dir_letter(d.opposite()),
                dir_letter(d.turn(TurnDirection::Clockwise)),
                dir_letter(d.turn(TurnDirection::CounterClockwise)),
                d.delta().0,
                d.delta().1
            )
        })
        .collect()
}

fn cell_lines() -> Vec<String> {
    (0..N_CELLS)
        .map(|i| {
            let c = cell_of(i);
            format!(
                "cell {}|row={}|col={}|n={}|e={}|s={}|w={}",
                c.index(),
                c.row(),
                c.col(),
                opt_cell_str(c.neighbor(Direction::North)),
                opt_cell_str(c.neighbor(Direction::East)),
                opt_cell_str(c.neighbor(Direction::South)),
                opt_cell_str(c.neighbor(Direction::West))
            )
        })
        .collect()
}

fn maze_lines() -> Vec<String> {
    named_mazes()
        .into_iter()
        .map(|(name, m)| {
            let mut walls = String::new();
            for i in 0..N_CELLS {
                let c = cell_of(i);
                for d in Direction::ALL {
                    walls.push_str(bit_str(m.has_wall(c, d)));
                }
            }
            format!(
                "maze {}|h={}|v={}|walls={}",
                name,
                m.horizontal_mask(),
                m.vertical_mask(),
                walls
            )
        })
        .collect()
}

struct BaseState {
    mname: &'static str,
    pat: u32,
    pos: Cell,
    mode: Mode,
    turn: TurnDirection,
    state: Theseus,
}

fn base_states() -> Vec<BaseState> {
    let mut out = Vec::new();
    for (mname, maze) in exhaustive_mazes() {
        for pat in [0u32, 1u32] {
            for i in 0..N_CELLS {
                let pos = cell_of(i);
                for mode in [Mode::Explore, Mode::Goal] {
                    for turn in [TurnDirection::Clockwise, TurnDirection::CounterClockwise] {
                        out.push(BaseState {
                            mname,
                            pat,
                            pos,
                            mode,
                            turn,
                            state: canonical(maze, pat, pos, mode, turn),
                        });
                    }
                }
            }
        }
    }
    out
}

fn apply_ex_lines(states: &[BaseState]) -> Vec<String> {
    let mut out = Vec::new();
    for b in states {
        for d in Direction::ALL {
            let mut next = b.state.clone();
            let r = next.apply(Action::Move(d));
            out.push(format!(
                "apply_ex m={}|pat={}|pos={}|mode={}|turn={}|pre={}|a={}|r={}|next={}",
                b.mname,
                b.pat,
                b.pos.index(),
                mode_str(b.mode),
                turn_str(b.turn),
                compact_state(&b.state),
                dir_letter(d),
                result_string(&r),
                compact_state(&next)
            ));
        }
    }
    out
}

fn auto_ex_lines(states: &[BaseState]) -> Vec<String> {
    let mut out = Vec::new();
    for b in states {
        out.push(format!(
            "auto_ex m={}|pat={}|pos={}|mode={}|turn={}|pre={}|{}",
            b.mname,
            b.pat,
            b.pos.index(),
            mode_str(b.mode),
            turn_str(b.turn),
            compact_state(&b.state),
            auto_field(&b.state)
        ));
    }
    out
}

fn post_entry_lines() -> Vec<String> {
    let mut out = Vec::new();
    for (mname, maze) in exhaustive_mazes() {
        for i in 0..N_CELLS {
            let pos = cell_of(i);
            for dir in Direction::ALL {
                if maze.has_wall(pos, dir) {
                    continue;
                }
                for mode in [Mode::Explore, Mode::Goal] {
                    for turn in [TurnDirection::Clockwise, TurnDirection::CounterClockwise] {
                        let base = canonical(maze, 1, pos, mode, turn);
                        let mut mid = base.clone();
                        let ar = mid.apply(Action::Move(dir));
                        out.push(format!(
                            "post_entry m={}|pos={}|mode={}|turn={}|dir={}|pre={}|ar={}|mid={}|{}",
                            mname,
                            pos.index(),
                            mode_str(mode),
                            turn_str(turn),
                            dir_letter(dir),
                            compact_state(&base),
                            result_string(&ar),
                            compact_state(&mid),
                            auto_field(&mid)
                        ));
                    }
                }
            }
        }
    }
    out
}

fn entry_matrix_lines() -> Vec<String> {
    let mut out = Vec::new();
    let center = cell_of(12);
    for dir in Direction::ALL {
        let Some(target) = center.neighbor(dir) else {
            continue;
        };
        for turn in [TurnDirection::Clockwise, TurnDirection::CounterClockwise] {
            for mode in [Mode::Explore, Mode::Goal] {
                for stored in Direction::ALL {
                    let mut base0 = Theseus::with_turn(Maze::open(), center, cell_of(24), turn);
                    base0.set_memory(target, stored);
                    let mut base2 = base0.clone();
                    match mode {
                        Mode::Explore => base2.start_explore(center),
                        Mode::Goal => base2.start_goal_run(center),
                    }
                    let mut mid = base2.clone();
                    let ar = mid.apply(Action::Move(dir));
                    out.push(format!(
                        "entry_matrix dir={}|target={}|turn={}|mode={}|stored={}|pre={}|ar={}|mid={}|{}",
                        dir_letter(dir),
                        target.index(),
                        turn_str(turn),
                        mode_str(mode),
                        dir_letter(stored),
                        compact_state(&base2),
                        result_string(&ar),
                        compact_state(&mid),
                        auto_field(&mid)
                    ));
                }
            }
        }
    }
    out
}

fn bounce_goal_state(turn: TurnDirection, n: usize) -> Theseus {
    let mut t = Theseus::with_turn(Maze::open(), cell_of(0), cell_of(24), turn);
    t.start_goal_run(cell_of(0));
    for i in 0..n {
        let dir = if i % 2 == 0 {
            Direction::East
        } else {
            Direction::West
        };
        let _ = t.apply(Action::Move(dir));
    }
    t
}

fn timeout_ex_lines() -> Vec<String> {
    let mut out = Vec::new();
    for turn in [TurnDirection::Clockwise, TurnDirection::CounterClockwise] {
        for n in [0usize, 1, 24, 25, 26] {
            let st = bounce_goal_state(turn, n);
            out.push(format!(
                "timeout_ex n={}|turn={}|pre={}|{}",
                n,
                turn_str(turn),
                compact_state(&st),
                auto_field(&st)
            ));
        }
    }
    out
}

fn first_open_edge(maze: &Maze) -> Option<(Cell, Direction, Cell)> {
    for i in 0..N_CELLS {
        let c = cell_of(i);
        for d in Direction::ALL {
            if !maze.has_wall(c, d) {
                if let Some(to) = c.neighbor(d) {
                    return Some((c, d, to));
                }
            }
        }
    }
    None
}

fn solved_ex_lines() -> Vec<String> {
    let mut out = Vec::new();
    for (mname, maze) in exhaustive_mazes() {
        let Some((src, sdir, dst)) = first_open_edge(&maze) else {
            continue;
        };
        for mode in [Mode::Explore, Mode::Goal] {
            for turn in [TurnDirection::Clockwise, TurnDirection::CounterClockwise] {
                let mut t0 = Theseus::with_turn(maze, src, dst, turn);
                match mode {
                    Mode::Explore => t0.start_explore(src),
                    Mode::Goal => t0.start_goal_run(src),
                }
                let mut solved = t0.clone();
                let solve_r = solved.apply(Action::Move(sdir));
                for a in Direction::ALL {
                    let mut next = solved.clone();
                    let r = next.apply(Action::Move(a));
                    out.push(format!(
                        "solved_apply m={}|mode={}|turn={}|solve_dir={}|solve_r={}|a={}|r={}|next={}",
                        mname,
                        mode_str(mode),
                        turn_str(turn),
                        dir_letter(sdir),
                        result_string(&solve_r),
                        dir_letter(a),
                        result_string(&r),
                        compact_state(&next)
                    ));
                }
                out.push(format!(
                    "solved_auto m={}|mode={}|turn={}|solve_dir={}|solve_r={}|pre={}|{}",
                    mname,
                    mode_str(mode),
                    turn_str(turn),
                    dir_letter(sdir),
                    result_string(&solve_r),
                    compact_state(&solved),
                    auto_field(&solved)
                ));
            }
        }
    }
    out
}

fn splitmix_next(state: u64) -> (u64, u64) {
    let s1 = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let z1 = (s1 ^ (s1 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z2 = (z1 ^ (z1 >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    (s1, z2 ^ (z2 >> 31))
}

fn splitmix_lines() -> Vec<String> {
    let seeds: [u64; 5] = [0, 1, 42, 0xDEAD_BEEF_CAFE_BABE, u64::MAX];
    let mut out = Vec::new();
    for seed in seeds {
        let mut state = seed;
        for i in 0..5 {
            let (s, o) = splitmix_next(state);
            state = s;
            out.push(format!("rng seed={}|i={}|out={}", seed, i, o));
        }
    }
    out
}

fn random_action_lines() -> Vec<String> {
    let mazes = vec![
        ("open", Maze::open()),
        ("video1", Maze::from_masks(0x3fa514df, 0x21cfdd61)),
    ];
    let mut out = Vec::new();
    for (mname, maze) in mazes {
        for i in 0..N_CELLS {
            let pos = cell_of(i);
            for seed in [0u64, 1, 42] {
                let machine = Theseus::new(maze, pos, cell_of(24));
                let mut p = RandomPolicy::new(seed);
                let a1 = p.next_action(&machine);
                let a2 = p.next_action(&machine);
                out.push(format!(
                    "random_action m={}|pos={}|seed={}|a1={}|a2={}",
                    mname,
                    pos.index(),
                    seed,
                    dir_letter(a1.direction()),
                    dir_letter(a2.direction())
                ));
            }
        }
    }
    out
}

#[derive(Clone, Debug)]
enum Op {
    Apply(Direction),
    Autopilot,
    StartExplore(Cell),
    StartGoalRun(Cell),
    PlaceMouse(Cell),
    ResetMemory(Direction),
    SetMemory(Cell, Direction),
    SetWall(Cell, Direction, bool),
    ToggleWall(Cell, Direction),
    SetGoal(Cell),
    SetTurn(TurnDirection),
    RunAutoSummary(usize),
    RunAutoPlain(usize),
    RunPolicyCycle(usize),
    RunRandom(u64, usize),
}

fn op_string(op: &Op) -> String {
    match op {
        Op::Apply(d) => format!("apply {}", dir_letter(*d)),
        Op::Autopilot => "autopilot".to_string(),
        Op::StartExplore(c) => format!("start_explore {}", c.index()),
        Op::StartGoalRun(c) => format!("start_goal_run {}", c.index()),
        Op::PlaceMouse(c) => format!("place_mouse {}", c.index()),
        Op::ResetMemory(d) => format!("reset_memory {}", dir_letter(*d)),
        Op::SetMemory(c, d) => format!("set_memory {} {}", c.index(), dir_letter(*d)),
        Op::SetWall(c, d, p) => {
            format!("set_wall {} {} {}", c.index(), dir_letter(*d), bool_str(*p))
        }
        Op::ToggleWall(c, d) => format!("toggle_wall {} {}", c.index(), dir_letter(*d)),
        Op::SetGoal(c) => format!("set_goal {}", c.index()),
        Op::SetTurn(t) => format!("set_turn {}", turn_str(*t)),
        Op::RunAutoSummary(n) => format!("run_auto_summary {}", n),
        Op::RunAutoPlain(n) => format!("run_auto_plain {}", n),
        Op::RunPolicyCycle(n) => format!("run_policy_cycle {}", n),
        Op::RunRandom(seed, n) => format!("run_random {} {}", seed, n),
    }
}

struct CyclePolicy {
    counter: u32,
}

impl Policy for CyclePolicy {
    fn next_action(&mut self, _machine: &Theseus) -> Action {
        let idx = ((self.counter + 1) % 4) as usize;
        self.counter += 1;
        Action::Move(Direction::ALL[idx])
    }
}

fn run_op(machine: &mut Theseus, op: &Op) -> String {
    match op {
        Op::Apply(d) => {
            let r = machine.apply(Action::Move(*d));
            result_string(&r)
        }
        Op::Autopilot => match machine.autopilot_step() {
            None => "none".to_string(),
            Some(r) => format!("some({})", result_string(&r)),
        },
        Op::StartExplore(c) => {
            machine.start_explore(*c);
            "ok".to_string()
        }
        Op::StartGoalRun(c) => {
            machine.start_goal_run(*c);
            "ok".to_string()
        }
        Op::PlaceMouse(c) => {
            machine.place_mouse(*c);
            "ok".to_string()
        }
        Op::ResetMemory(d) => {
            machine.reset_memory(*d);
            "ok".to_string()
        }
        Op::SetMemory(c, d) => {
            machine.set_memory(*c, *d);
            "ok".to_string()
        }
        Op::SetWall(c, d, p) => {
            machine.set_wall(*c, *d, *p);
            "ok".to_string()
        }
        Op::ToggleWall(c, d) => {
            machine.toggle_wall(*c, *d);
            "ok".to_string()
        }
        Op::SetGoal(c) => {
            machine.set_goal(*c);
            "ok".to_string()
        }
        Op::SetTurn(t) => {
            machine.set_turn_direction(*t);
            "ok".to_string()
        }
        Op::RunAutoSummary(n) => {
            let out = machine.run_autopilot_summary(*n as u32);
            summary_option_string(&out)
        }
        Op::RunAutoPlain(n) => {
            let out = machine.run_autopilot(*n as u32);
            option_nat_string(&out)
        }
        Op::RunPolicyCycle(n) => {
            let mut p = CyclePolicy { counter: 0 };
            let out = machine.run_policy(*n as u32, &mut p);
            format!("{}|calls={}", summary_option_string(&out), p.counter)
        }
        Op::RunRandom(seed, n) => {
            let out = machine.run_random(*seed, *n as u32);
            summary_option_string(&out)
        }
    }
}

fn run_ops(name: &str, initial: Theseus, ops: &[Op]) -> Vec<String> {
    let mut out = vec![format!(
        "trace {} start state={}",
        name,
        full_state(&initial)
    )];
    let mut t = initial;
    for (idx, op) in ops.iter().enumerate() {
        let outcome = run_op(&mut t, op);
        out.push(format!(
            "trace {} {} {} -> {}|state={}",
            name,
            idx,
            op_string(op),
            outcome,
            full_state(&t)
        ));
    }
    out
}

fn o_apply(d: Direction) -> Op {
    Op::Apply(d)
}
fn o_start_explore(n: usize) -> Op {
    Op::StartExplore(cell_of(n))
}
fn o_start_goal(n: usize) -> Op {
    Op::StartGoalRun(cell_of(n))
}
fn o_place(n: usize) -> Op {
    Op::PlaceMouse(cell_of(n))
}
fn o_reset_mem(d: Direction) -> Op {
    Op::ResetMemory(d)
}
fn o_set_mem(n: usize, d: Direction) -> Op {
    Op::SetMemory(cell_of(n), d)
}
fn o_set_wall(n: usize, d: Direction, p: bool) -> Op {
    Op::SetWall(cell_of(n), d, p)
}
fn o_toggle(n: usize, d: Direction) -> Op {
    Op::ToggleWall(cell_of(n), d)
}
fn o_set_goal(n: usize) -> Op {
    Op::SetGoal(cell_of(n))
}
fn o_set_turn(t: TurnDirection) -> Op {
    Op::SetTurn(t)
}
fn o_run_auto_summary(n: usize) -> Op {
    Op::RunAutoSummary(n)
}
fn o_run_auto_plain(n: usize) -> Op {
    Op::RunAutoPlain(n)
}
fn o_run_policy(n: usize) -> Op {
    Op::RunPolicyCycle(n)
}
fn o_run_random(seed: u64, n: usize) -> Op {
    Op::RunRandom(seed, n)
}

fn scripted_traces() -> Vec<(&'static str, Theseus, Vec<Op>)> {
    let custom = Maze::from_masks(0x12345678, 0x0abcdef1);
    let video1 = Maze::from_masks(0x3fa514df, 0x21cfdd61);
    let getty = Maze::from_masks(0x3ec5491f, 0x23d6bbf1);
    vec![
        (
            "open_action_walls",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![
                o_apply(Direction::West),
                o_apply(Direction::North),
                o_apply(Direction::East),
                o_apply(Direction::East),
                o_apply(Direction::North),
                o_apply(Direction::South),
                o_apply(Direction::West),
                o_apply(Direction::East),
                o_apply(Direction::South),
            ],
        ),
        (
            "turn_both_directions",
            Theseus::with_turn(
                Maze::open(),
                cell_of(0),
                cell_of(24),
                TurnDirection::CounterClockwise,
            ),
            vec![
                o_apply(Direction::North),
                o_apply(Direction::West),
                o_apply(Direction::East),
                o_set_turn(TurnDirection::Clockwise),
                o_apply(Direction::West),
                o_apply(Direction::East),
                Op::Autopilot,
                Op::Autopilot,
                Op::Autopilot,
                Op::Autopilot,
            ],
        ),
        (
            "turn_cw_autopilot",
            Theseus::with_turn(
                Maze::open(),
                cell_of(0),
                cell_of(24),
                TurnDirection::Clockwise,
            ),
            vec![Op::Autopilot; 12],
        ),
        (
            "turn_ccw_autopilot",
            Theseus::with_turn(
                Maze::open(),
                cell_of(0),
                cell_of(24),
                TurnDirection::CounterClockwise,
            ),
            vec![Op::Autopilot; 12],
        ),
        (
            "goal_timeout_cycle",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            {
                let mut ops = vec![
                    o_set_mem(0, Direction::East),
                    o_set_mem(1, Direction::South),
                    o_set_mem(6, Direction::West),
                    o_set_mem(5, Direction::North),
                    o_start_goal(0),
                ];
                ops.extend(vec![Op::Autopilot; 27]);
                ops
            },
        ),
        (
            "goal_learned_video1",
            Theseus::new(video1, cell_of(0), cell_of(24)),
            vec![
                o_run_auto_plain(100000),
                o_start_goal(0),
                o_run_auto_summary(1000),
                o_run_auto_plain(1000),
                o_run_auto_summary(0),
            ],
        ),
        (
            "summary_quirk_running_zero",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![
                o_run_auto_summary(0),
                o_run_auto_summary(1),
                o_run_auto_plain(0),
            ],
        ),
        (
            "summary_quirk_solve_last",
            Theseus::new(Maze::open(), cell_of(0), cell_of(1)),
            vec![
                o_run_auto_summary(1),
                o_run_auto_summary(0),
                o_run_auto_plain(0),
                o_run_auto_plain(5),
            ],
        ),
        (
            "policy_cycle_solve",
            Theseus::new(Maze::open(), cell_of(0), cell_of(1)),
            vec![o_run_policy(1), o_run_policy(0), o_run_policy(5)],
        ),
        (
            "policy_cycle_running",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![o_run_policy(0), o_run_policy(20)],
        ),
        (
            "random_open_seed42",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![
                o_run_random(42, 10000),
                o_run_random(42, 0),
                o_run_random(7, 0),
            ],
        ),
        (
            "random_small_custom",
            Theseus::new(custom, cell_of(0), cell_of(24)),
            vec![
                o_run_random(42, 0),
                o_run_random(42, 20),
                o_run_random(43, 20),
                o_run_random(u64::MAX, 20),
            ],
        ),
        (
            "reset_and_mode_ops",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![
                o_apply(Direction::East),
                o_apply(Direction::South),
                o_set_mem(0, Direction::West),
                o_start_explore(0),
                o_apply(Direction::East),
                o_start_goal(1),
                o_set_mem(2, Direction::West),
                o_place(2),
                o_apply(Direction::East),
                o_set_goal(3),
                o_apply(Direction::East),
                o_set_mem(3, Direction::West),
                o_place(3),
                o_set_goal(8),
                o_apply(Direction::South),
                o_set_goal(5),
                o_start_explore(8),
                o_reset_mem(Direction::North),
                o_apply(Direction::North),
                o_apply(Direction::North),
            ],
        ),
        (
            "maze_reconfigure_ops",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![
                o_set_wall(0, Direction::North, false),
                o_apply(Direction::North),
                o_toggle(1, Direction::East),
                o_apply(Direction::East),
                o_apply(Direction::East),
                o_toggle(1, Direction::East),
                o_apply(Direction::East),
                o_set_wall(2, Direction::South, true),
                o_apply(Direction::South),
                o_toggle(2, Direction::South),
                o_apply(Direction::South),
                o_toggle(24, Direction::South),
                o_set_turn(TurnDirection::CounterClockwise),
                o_reset_mem(Direction::South),
                o_apply(Direction::North),
            ],
        ),
        (
            "entry_lock_explore_match",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![
                o_set_mem(1, Direction::South),
                o_apply(Direction::East),
                Op::Autopilot,
                Op::Autopilot,
                Op::Autopilot,
            ],
        ),
        (
            "entry_lock_explore_mismatch",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![o_apply(Direction::East), Op::Autopilot, Op::Autopilot],
        ),
        (
            "entry_lock_goal_match",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![
                o_set_mem(1, Direction::West),
                o_start_goal(0),
                o_apply(Direction::East),
                Op::Autopilot,
                Op::Autopilot,
            ],
        ),
        (
            "entry_lock_goal_mismatch",
            Theseus::new(Maze::open(), cell_of(0), cell_of(24)),
            vec![o_start_goal(0), o_apply(Direction::South), Op::Autopilot],
        ),
        (
            "timeout_boundary_24",
            bounce_goal_state(TurnDirection::Clockwise, 24),
            vec![Op::Autopilot, Op::Autopilot, Op::Autopilot],
        ),
        (
            "timeout_boundary_25",
            bounce_goal_state(TurnDirection::Clockwise, 25),
            vec![Op::Autopilot, Op::Autopilot],
        ),
        (
            "timeout_boundary_26",
            bounce_goal_state(TurnDirection::Clockwise, 26),
            vec![Op::Autopilot],
        ),
        (
            "getty_maze_actions",
            Theseus::new(getty, cell_of(0), cell_of(24)),
            vec![
                o_apply(Direction::East),
                o_apply(Direction::South),
                o_apply(Direction::South),
                o_apply(Direction::West),
                o_apply(Direction::East),
                o_apply(Direction::North),
            ],
        ),
    ]
}

fn scripted_lines() -> Vec<String> {
    let mut out = Vec::new();
    for (name, initial, ops) in scripted_traces() {
        out.extend(run_ops(name, initial, &ops));
    }
    out
}

fn determinism_lines() -> Vec<String> {
    let mut a = Theseus::new(Maze::open(), cell_of(0), cell_of(24));
    let mut b = Theseus::new(Maze::open(), cell_of(0), cell_of(24));
    let sa = a.run_random(42, 10000);
    let sb = b.run_random(42, 10000);
    let same = summary_option_string(&sa) == summary_option_string(&sb)
        && full_state(&a) == full_state(&b);
    vec![format!(
        "random_determinism equal={}|summary={}|state={}",
        bool_str(same),
        summary_option_string(&sa),
        full_state(&a)
    )]
}

fn digest_section(label: &str, lines: &[String]) -> Vec<String> {
    vec![
        format!("{} {}", label, lines.len()),
        format!("{}_fnv {}", label, digest_lines(lines)),
    ]
}

fn main() {
    let dirs = direction_lines();
    let cells = cell_lines();
    let mazes = maze_lines();
    let states = base_states();
    let apply_ex = apply_ex_lines(&states);
    let auto_ex = auto_ex_lines(&states);
    let post_entry = post_entry_lines();
    let entry_matrix = entry_matrix_lines();
    let timeout_ex = timeout_ex_lines();
    let solved_ex = solved_ex_lines();
    let random_action = random_action_lines();
    let splitmix = splitmix_lines();
    let scripted = scripted_lines();
    let determinism = determinism_lines();

    let mut lines = vec!["theseus_conformance v1".to_string()];
    lines.extend(digest_section("directions", &dirs));
    lines.extend(digest_section("cells", &cells));
    lines.extend(digest_section("mazes", &mazes));
    lines.extend(digest_section("apply_ex", &apply_ex));
    lines.extend(digest_section("auto_ex", &auto_ex));
    lines.extend(digest_section("post_entry", &post_entry));
    lines.extend(digest_section("entry_matrix", &entry_matrix));
    lines.extend(digest_section("timeout_ex", &timeout_ex));
    lines.extend(digest_section("solved_ex", &solved_ex));
    lines.extend(digest_section("random_action", &random_action));
    lines.extend(digest_section("splitmix", &splitmix));
    lines.extend(digest_section("scripted_traces", &scripted));
    lines.extend(determinism);
    lines.extend(splitmix);
    lines.extend(scripted);

    println!("{}", lines.join("\n"));
}
