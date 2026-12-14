//! Tiny terminal client for the lodolite-ttt match machine.
//!
//! It is deliberately a thin renderer/parser: all rules, validation, scoring,
//! hashing, and documentation live in `ldlt-ttt`. The client only maps keys to
//! actions and paints the result.

use std::env;
use std::io::{self, Write};
use std::process;

use ldlt_ttt::{
    contract, Action, Game, MatchStatus, RoundStatus, DEFAULT_ROUNDS, MAX_ROUNDS, MIN_ROUNDS,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Interactive,
    Demo,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Options {
    rounds: u8,
    mode: Mode,
}

fn main() {
    let options = match parse_args() {
        Ok(options) => options,
        Err(error) => {
            eprintln!("{error}");
            usage();
            process::exit(2);
        }
    };

    match options.mode {
        Mode::Interactive => run_interactive(options.rounds),
        Mode::Demo => run_demo(options.rounds),
    }
}

fn usage() {
    eprintln!(
        "usage: ttt [--rounds {}..={}] [--demo] [--help|--manual|--contract|--version]",
        MIN_ROUNDS, MAX_ROUNDS
    );
}

fn parse_args() -> Result<Options, String> {
    let mut options = Options {
        rounds: DEFAULT_ROUNDS,
        mode: Mode::Interactive,
    };
    let mut args = env::args().skip(1);

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--rounds" => {
                let value = args
                    .next()
                    .ok_or_else(|| "--rounds requires a value".to_string())?;
                options.rounds = parse_rounds(&value)?;
            }
            "--demo" | "-d" => options.mode = Mode::Demo,
            "--help" | "-h" => {
                print_help();
                process::exit(0);
            }
            "--manual" | "-m" => {
                print!("{}", render_manual());
                process::exit(0);
            }
            "--contract" | "-c" => {
                print!("{}", render_manifest());
                process::exit(0);
            }
            "--version" | "-V" => {
                println!("lodolite-ttt {}", ldlt_ttt::VERSION);
                process::exit(0);
            }
            other => return Err(format!("unknown option: {other}")),
        }
    }

    Ok(options)
}

fn parse_rounds(value: &str) -> Result<u8, String> {
    let rounds: u8 = value
        .parse()
        .map_err(|_| format!("invalid rounds: {value}"))?;
    if !(MIN_ROUNDS..=MAX_ROUNDS).contains(&rounds) {
        return Err(format!(
            "rounds must be {MIN_ROUNDS}..={MAX_ROUNDS}, got {rounds}"
        ));
    }
    Ok(rounds)
}

fn render_help() -> String {
    let mut text = String::new();
    contract::write_help(&mut text).expect("writing to String cannot fail");
    text
}

fn render_manual() -> String {
    let mut text = String::new();
    contract::write_manual(&mut text).expect("writing to String cannot fail");
    text
}

fn render_manifest() -> String {
    let mut text = String::new();
    contract::write_manifest(&mut text).expect("writing to String cannot fail");
    text
}

fn print_help() {
    print!("{}", render_help());
    println!();
    println!("Client options:");
    println!(
        "  --rounds N    start with N rounds ({MIN_ROUNDS}..={MAX_ROUNDS}; default {DEFAULT_ROUNDS})"
    );
    println!("  --demo        run a scripted match");
    println!("  --manual      print the full generated manual");
    println!("  --contract    print the machine-readable contract");
    println!("  --version     print the machine version");
}

fn read_line(prompt: &str) -> Option<String> {
    print!("{prompt}");
    io::stdout().flush().ok()?;
    let mut line = String::new();
    let read = io::stdin().read_line(&mut line).ok()?;
    if read == 0 {
        return None;
    }
    Some(line.trim().to_string())
}

fn prompt_rounds(default: u8) -> Option<u8> {
    loop {
        let line = read_line(&format!(
            "Rounds ({MIN_ROUNDS}..={MAX_ROUNDS}) [{default}]: "
        ))?;
        if line.is_empty() {
            return Some(default);
        }
        match parse_rounds(&line) {
            Ok(rounds) => return Some(rounds),
            Err(error) => println!("{error}"),
        }
    }
}

fn print_board(game: &Game) {
    let mut text = String::new();
    game.round()
        .write_board(&mut text)
        .expect("writing to String cannot fail");
    print!("{text}");
}

fn print_score(game: &Game) {
    let score = game.score();
    if game.status() == MatchStatus::InProgress {
        println!(
            "Round {}/{} — round wins X {} · O {} · draws {}",
            game.round_number(),
            game.rounds(),
            score.x,
            score.o,
            score.draws
        );
    } else {
        println!(
            "Final — round wins X {} · O {} · draws {}",
            score.x, score.o, score.draws
        );
    }
}

fn print_report(game: &Game) {
    let mut text = String::new();
    game.write_report(&mut text)
        .expect("writing to String cannot fail");
    print!("{text}");
}

fn run_interactive(initial_rounds: u8) {
    println!("lodolite-ttt {}", ldlt_ttt::VERSION);
    print_help();
    println!();

    let mut rounds = match prompt_rounds(initial_rounds) {
        Some(rounds) => rounds,
        None => return,
    };

    loop {
        let mut game = match Game::new(rounds) {
            Ok(game) => game,
            Err(error) => {
                eprintln!("{error}");
                return;
            }
        };

        if play_match(&mut game, &mut rounds) {
            break;
        }

        println!();
        print_report(&game);

        let answer = match read_line("\nPlay another match? [Y/n] (f = change rounds): ") {
            Some(answer) => answer.to_ascii_lowercase(),
            None => break,
        };

        match answer.as_str() {
            "n" | "no" | "q" | "quit" => break,
            "f" | "format" => match prompt_rounds(rounds) {
                Some(new_rounds) => rounds = new_rounds,
                None => break,
            },
            _ => {}
        }
    }
}

/// Returns `true` when the user asked to quit.
fn play_match(game: &mut Game, rounds: &mut u8) -> bool {
    println!();
    print_score(game);
    print_board(game);

    loop {
        if game.status() != MatchStatus::InProgress {
            return false;
        }

        let round_over = game.round().status() != RoundStatus::InProgress;
        if round_over {
            println!("\nRound complete — press n for the next round.");
        }

        let prompt = if round_over {
            format!("[R{}/{} complete]> ", game.round_number(), game.rounds())
        } else {
            format!(
                "\n{} [R{}/{}]> ",
                game.round().turn(),
                game.round_number(),
                game.rounds()
            )
        };

        let command = match read_line(&prompt) {
            Some(command) => command.to_ascii_lowercase(),
            None => return true,
        };

        match command.as_str() {
            "" => {}
            "q" | "quit" | "exit" => return true,
            "b" | "board" | "show" => {
                print_board(game);
            }
            "h" | "help" | "?" => {
                println!("{}", render_help());
            }
            "m" | "manual" => {
                println!("{}", render_manual());
            }
            "c" | "contract" => {
                println!("{}", render_manifest());
            }
            "n" | "next" => match game.apply(Action::NextRound) {
                Ok(()) => {
                    println!("new round");
                    print_score(game);
                    print_board(game);
                }
                Err(reject) => println!("rejected: {reject}"),
            },
            "r" | "reset" => {
                game.apply(Action::Reset).expect("reset is always valid");
                println!("new match");
                print_score(game);
                print_board(game);
            }
            "f" | "format" => match prompt_rounds(game.rounds()) {
                Some(new_rounds) => {
                    if let Err(error) = game.reset_with_rounds(new_rounds) {
                        println!("{error}");
                    } else {
                        *rounds = new_rounds;
                        println!("new match, best of {new_rounds}");
                        print_score(game);
                        print_board(game);
                    }
                }
                None => return true,
            },
            _ => {
                let square = command
                    .parse::<u8>()
                    .ok()
                    .and_then(|number| number.checked_sub(1))
                    .filter(|square| *square < ldlt_ttt::BOARD_LEN as u8);

                match square {
                    Some(square) => {
                        let mark = game.round().turn();
                        match game.apply(Action::Place(square)) {
                            Ok(()) => {
                                println!("{} plays {}.", mark, square + 1);
                                print_board(game);
                                if game.status() == MatchStatus::InProgress {
                                    print_score(game);
                                }
                            }
                            Err(reject) => println!("rejected: {reject}"),
                        }
                    }
                    None => {
                        println!("enter 1-9, or h/m/c/b/r/n/f/q");
                    }
                }
            }
        }
    }
}

fn run_demo(rounds: u8) {
    let mut game = match Game::new(rounds) {
        Ok(game) => game,
        Err(error) => {
            eprintln!("{error}");
            process::exit(2);
        }
    };

    println!(
        "lodolite-ttt {} — scripted best-of-{} demo",
        ldlt_ttt::VERSION,
        rounds
    );
    println!();

    // X wins each round with the top row until the match clinches. With a
    // draw-free script this takes `win_target` rounds. The opening player
    // alternates, so X moves second in even-numbered rounds.
    for round in 1..=game.win_target() {
        let moves: &[u8] = if game.round().turn() == ldlt_ttt::Mark::X {
            &[0, 3, 1, 4, 2]
        } else {
            &[3, 0, 4, 1, 8, 2]
        };
        for square in moves {
            game.apply(Action::Place(*square))
                .expect("scripted demo move is legal");
        }
        println!("Round {round}: X wins");
        if game.status() == MatchStatus::InProgress {
            game.apply(Action::NextRound)
                .expect("next round is legal after a finished round");
        }
    }

    println!();
    print_report(&game);
}
