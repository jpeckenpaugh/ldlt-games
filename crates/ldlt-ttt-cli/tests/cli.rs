use std::process::Command;

fn ttt() -> Command {
    Command::new(env!("CARGO_BIN_EXE_ttt"))
}

fn stdout(command: &mut Command) -> String {
    let output = command.output().expect("run ttt");
    assert!(
        output.status.success(),
        "ttt failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("utf-8 stdout")
}

#[test]
fn demo_rounds_one_clinches() {
    let text = stdout(ttt().args(["--rounds", "1", "--demo"]));
    assert!(text.contains("Format: best of 1"));
    assert!(text.contains("Rounds: 1/1 played"));
    assert!(text.contains("R1: x_wins"));
    assert!(text.contains("Result: X wins the match"));
}

#[test]
fn demo_rounds_three_stops_at_two() {
    let text = stdout(ttt().args(["--rounds", "3", "--demo"]));
    assert!(text.contains("Format: best of 3"));
    assert!(text.contains("Rounds: 2/3 played"));
    assert!(text.contains("R3: not played"));
    assert!(text.contains("Result: X wins the match"));
}

#[test]
fn demo_rounds_ten_stops_when_uncatchable() {
    let text = stdout(ttt().args(["--rounds", "10", "--demo"]));
    assert!(text.contains("Format: best of 10"));
    assert!(text.contains("Rounds: 6/10 played"));
    assert!(text.contains("R7: not played"));
    assert!(text.contains("Result: X wins the match"));
}

#[test]
fn invalid_rounds_is_an_error() {
    let output = ttt()
        .args(["--rounds", "11", "--demo"])
        .output()
        .expect("run ttt");
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("rounds must be 1..=10"));
}

#[test]
fn contract_declares_the_configurable_format() {
    let text = stdout(ttt().args(["--contract"]));
    assert!(text.contains("rounds_min|1"));
    assert!(text.contains("rounds_max|10"));
    assert!(text.contains("opening|X_first_then_alternate"));
    assert!(text.contains("clinch|opponent_cannot_catch_up"));
    assert!(text.contains("actions|place,next_round,reset"));
    assert!(text.contains("fingerprint|0x"));
}
