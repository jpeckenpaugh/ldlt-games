//! Deal a deterministic Klondike game, draw, and inspect legal actions.

use ldlt_solitaire::{Action, Config, DrawMode, Game};

fn main() {
    let config = Config::new(42, DrawMode::Three);
    let mut game = Game::new(config);

    println!(
        "seed={} draw={} hash=0x{:016X}",
        game.seed(),
        game.draw_mode().count(),
        game.state_hash()
    );
    for column in 0..7u8 {
        let slots = game.tableau(column).expect("column in range");
        let cards: Vec<String> = slots
            .iter()
            .map(|slot| {
                if slot.is_face_up() {
                    slot.card().to_string()
                } else {
                    format!("[{}]", slot.card())
                }
            })
            .collect();
        println!("column {column}: {cards:?}");
    }
    println!(
        "stock={} waste={} remaining={}",
        game.stock_len(),
        game.waste_len(),
        game.remaining()
    );

    let event = game.apply(Action::Draw).expect("initial draw is legal");
    println!("draw -> {event:?}");
    println!("top waste card: {:?}", game.waste_top());

    for action in game.legal_actions().iter() {
        println!("legal: {action:?}");
    }

    // Invalid actions leave the state untouched.
    assert!(game.apply(Action::Recycle).is_err());
}
