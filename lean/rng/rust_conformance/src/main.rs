//! Rust/Lean differential conformance oracle for `ldlt-rng`.
//!
//! Drives the actual `ldlt-rng` crate and emits the canonical report compared
//! byte-for-byte with `Main.lean`.

use ldlt_rng::{SplitMix64, GAMMA, MUL_A, MUL_B};

fn bool_str(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

fn hex_u64(x: u64) -> String {
    format!("{x:016x}")
}

fn next_u64_lines_for_seed(seed: u64) {
    let mut rng = SplitMix64::new(seed);
    for i in 0..5u64 {
        let out = rng.next_u64();
        println!(
            "next_u64 seed={} i={} out={} state={}",
            hex_u64(seed),
            i,
            hex_u64(out),
            hex_u64(rng.state())
        );
    }
}

fn state_roundtrip_lines_for_seed(seed: u64) {
    let mut drawn = SplitMix64::new(seed);
    for _ in 0..3 {
        let _ = drawn.next_u64();
    }
    let saved = drawn.state();
    let restored = SplitMix64::from_state(saved);
    let mut direct = drawn;
    let mut restored_mut = restored;
    let direct_next = direct.next_u64();
    let restored_next = restored_mut.next_u64();
    let fresh = SplitMix64::new(seed);
    let from = SplitMix64::from_state(seed);
    let mut reset_base = restored;
    reset_base.set_state(0);
    let reset_next = reset_base.next_u64();
    println!(
        "state_roundtrip seed={} new={} from_state={} eq={} saved={} restored={} next_direct={} next_restored={} next_eq={} reset_next={} reset_state={} original_state={}",
        hex_u64(seed),
        hex_u64(fresh.state()),
        hex_u64(from.state()),
        bool_str(fresh == from),
        hex_u64(saved),
        hex_u64(restored.state()),
        hex_u64(direct_next),
        hex_u64(restored_next),
        bool_str(direct_next == restored_next),
        hex_u64(reset_next),
        hex_u64(reset_base.state()),
        hex_u64(drawn.state())
    );
}

fn skip_lines_for_seed(seed: u64) {
    for steps in [0u64, 1, 2, 3, 5, 17] {
        let base = SplitMix64::new(seed);
        let mut skipped = base;
        skipped.skip(steps);
        let mut skipped_after = skipped;
        let skip_next = skipped_after.next_u64();
        let mut direct = base;
        for _ in 0..steps {
            let _ = direct.next_u64();
        }
        let direct_next = direct.next_u64();
        println!(
            "skip seed={} steps={} state={} out={} next_state={} match={}",
            hex_u64(seed),
            hex_u64(steps),
            hex_u64(skipped.state()),
            hex_u64(skip_next),
            hex_u64(skipped_after.state()),
            bool_str(skip_next == direct_next && skipped_after.state() == direct.state())
        );
    }
}

fn skip_compose_lines_for_seed(seed: u64) {
    let cases: [(u64, u64); 7] = [
        (0, 0),
        (0, 3),
        (1, 2),
        (3, 5),
        (17, 1),
        (u64::MAX, 1),
        (u64::MAX - 1, 3),
    ];
    for (a, b) in cases {
        let mut progressed = SplitMix64::new(seed);
        progressed.skip(a);
        progressed.skip(b);
        let mut summed = SplitMix64::new(seed);
        summed.skip(a.wrapping_add(b));
        println!(
            "skip_compose seed={} a={} b={} state={} equal={}",
            hex_u64(seed),
            hex_u64(a),
            hex_u64(b),
            hex_u64(progressed.state()),
            bool_str(progressed == summed)
        );
    }
}

fn repro_line() {
    let seed = 0xDEAD_BEEFu64;
    let bound = 37u64;
    let mut a = SplitMix64::new(seed);
    let mut b = SplitMix64::new(seed);
    let mut ok = true;
    for _ in 0..8 {
        let va = a.next_bounded(bound);
        let vb = b.next_bounded(bound);
        ok = ok && a == b && va == vb;
    }
    println!(
        "repro seed={} bound={} calls=8 equal={} state={}",
        hex_u64(seed),
        hex_u64(bound),
        bool_str(ok),
        hex_u64(a.state())
    );
}

fn bounded_lines_for_spec(seed: u64, bound: u64, count: u64) {
    let mut rng = SplitMix64::new(seed);
    for i in 0..count {
        let out = rng.next_bounded(bound);
        println!(
            "bounded seed={} bound={} i={} out={} state={}",
            hex_u64(seed),
            hex_u64(bound),
            i,
            hex_u64(out),
            hex_u64(rng.state())
        );
    }
}

fn bound_zero_line() {
    let mut rng = SplitMix64::new(0);
    let previous_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| rng.next_bounded(0)));
    std::panic::set_hook(previous_hook);
    let label = if result.is_err() {
        "panic"
    } else {
        "unexpected"
    };
    println!("bound_zero result={label}");
}

fn bias_lines_for_bound(bound: u64) {
    let threshold = bound.wrapping_neg() % bound;
    let accepted = (1u128 << 64) - u128::from(threshold);
    let divisible = accepted.is_multiple_of(u128::from(bound));
    println!(
        "bias bound={} threshold={} threshold_lt_bound={} accepted_mod_zero={}",
        hex_u64(bound),
        hex_u64(threshold),
        bool_str(threshold < bound),
        bool_str(divisible)
    );
}

fn draws_until_state(seed: u64, target: u64, max_draws: u64) -> u64 {
    let mut probe = SplitMix64::new(seed);
    for draws in 1..=max_draws {
        let _ = probe.next_u64();
        if probe.state() == target {
            return draws;
        }
    }
    0
}

fn rejection_lines_for_case(seed: u64, bound: u64) {
    let mut raw = SplitMix64::new(seed);
    let first_draw = raw.next_u64();
    let threshold = bound.wrapping_neg() % bound;
    let mut rng = SplitMix64::new(seed);
    let out = rng.next_bounded(bound);
    let draws = draws_until_state(seed, rng.state(), 64);
    println!(
        "reject seed={} bound={} threshold={} first_draw={} first_rejected={} out={} state={} draws={}",
        hex_u64(seed),
        hex_u64(bound),
        hex_u64(threshold),
        hex_u64(first_draw),
        bool_str(first_draw < threshold),
        hex_u64(out),
        hex_u64(rng.state()),
        draws
    );
}

fn fnv_mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x100_0000_01B3)
}

fn sweep_line() {
    let seed = 0x1234_5678_9ABC_DEF0u64;
    let mut rng = SplitMix64::new(seed);
    let mut in_range = true;
    let mut seen_zero = false;
    let mut seen_max = false;
    let mut digest = 0xCBF2_9CE4_8422_2325u64;
    for bound in 2u64..=64 {
        for _ in 0..32 {
            let out = rng.next_bounded(bound);
            in_range = in_range && out < bound;
            seen_zero = seen_zero || out == 0;
            seen_max = seen_max || out == bound - 1;
            digest = fnv_mix(digest, out);
        }
    }
    println!(
        "sweep seed={} bounds=2..64 calls=2016 in_range={} seen_zero={} seen_max={} digest={} state={}",
        hex_u64(seed),
        bool_str(in_range),
        bool_str(seen_zero),
        bool_str(seen_max),
        hex_u64(digest),
        hex_u64(rng.state())
    );
}

fn main() {
    println!("ldlt-rng conformance report v1");
    println!(
        "constants gamma={} mul_a={} mul_b={}",
        hex_u64(GAMMA),
        hex_u64(MUL_A),
        hex_u64(MUL_B)
    );

    for seed in [0u64, 1, 42, 0xDEAD_BEEF_CAFE_BABE, u64::MAX] {
        next_u64_lines_for_seed(seed);
    }
    for seed in [0u64, 42, 0xDEAD_BEEF_CAFE_BABE] {
        state_roundtrip_lines_for_seed(seed);
    }
    repro_line();
    for seed in [0u64, 42, 0xDEAD_BEEF, 0x1234_5678_9ABC_DEF0, u64::MAX] {
        skip_lines_for_seed(seed);
    }
    for seed in [0u64, 42, 0xDEAD_BEEF_CAFE_BABE] {
        skip_compose_lines_for_seed(seed);
    }

    let bounded_specs: [(u64, u64, u64); 21] = [
        (0, 6, 10),
        (42, 52, 8),
        (7, 2, 10),
        (1, 1, 5),
        (0, 3, 8),
        (0, 4, 8),
        (0, 5, 8),
        (0, 7, 8),
        (0, 8, 8),
        (0, 9, 8),
        (0, 16, 8),
        (0, 37, 8),
        (0, 64, 8),
        (0, 1000, 8),
        (0, 4_294_967_296, 8),
        (0, 9_223_372_036_854_775_808, 8),
        (0, 18_446_744_073_709_551_615, 8),
        (0x1234_5678_9ABC_DEF0, 6, 8),
        (3, 9_223_372_036_854_775_809, 4),
        (14, 9_223_372_036_854_775_809, 2),
        (47, 9_223_372_036_854_775_809, 2),
    ];
    for (seed, bound, count) in bounded_specs {
        bounded_lines_for_spec(seed, bound, count);
    }

    bound_zero_line();

    for bound in [
        1u64,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        16,
        37,
        52,
        64,
        1000,
        4_294_967_296,
        9_223_372_036_854_775_808,
        9_223_372_036_854_775_809,
        u64::MAX,
    ] {
        bias_lines_for_bound(bound);
    }

    for (seed, bound) in [
        (3u64, 9_223_372_036_854_775_809u64),
        (14, 9_223_372_036_854_775_809),
        (47, 9_223_372_036_854_775_809),
        (20, 9_223_372_036_854_775_809),
    ] {
        rejection_lines_for_case(seed, bound);
    }

    sweep_line();
}
