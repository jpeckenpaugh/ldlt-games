//! Rust side of the Lean/Rust conformance oracle for `ldlt-solitaire`.
//!
//! The report format is byte-for-byte identical to `lean/solitaire/Main.lean`.
//! Run `lean/solitaire/check_conformance.sh` to compare both sides.

use ldlt_cards::{Card, Deck};
use ldlt_rng::SplitMix64;
use ldlt_solitaire::{
    Action, Config, DealError, DrawMode, Event, Game, PileRef, Reject, Suit, TableauCard,
};

fn bool_str(value: bool) -> String {
    if value {
        "true".to_string()
    } else {
        "false".to_string()
    }
}

fn hash_hex(value: u64) -> String {
    format!("0x{value:016x}")
}

fn suit_name(suit: Suit) -> &'static str {
    match suit {
        Suit::Clubs => "clubs",
        Suit::Diamonds => "diamonds",
        Suit::Hearts => "hearts",
        Suit::Spades => "spades",
    }
}

fn pile_str(pile: PileRef) -> String {
    match pile {
        PileRef::Stock => "stock".to_string(),
        PileRef::Waste => "waste".to_string(),
        PileRef::Foundation(suit) => format!("foundation:{}", suit_name(suit)),
        PileRef::Tableau(column) => format!("tableau:{column}"),
    }
}

fn action_str(action: Action) -> String {
    match action {
        Action::Draw => "draw".to_string(),
        Action::Recycle => "recycle".to_string(),
        Action::Move { from, to, count } => {
            format!("move:{}:{}:{}", pile_str(from), pile_str(to), count)
        }
    }
}

fn card_str(card: Card) -> String {
    card.index().to_string()
}

fn reject_str(reject: Reject) -> String {
    match reject {
        Reject::GameOver => "game_over".to_string(),
        Reject::StockEmpty => "stock_empty".to_string(),
        Reject::StockNotEmpty => "stock_not_empty".to_string(),
        Reject::WasteEmpty => "waste_empty".to_string(),
        Reject::InvalidTableauColumn(column) => format!("invalid_tableau_column:{column}"),
        Reject::InvalidSource(from) => format!("invalid_source:{}", pile_str(from)),
        Reject::InvalidDestination(to) => format!("invalid_destination:{}", pile_str(to)),
        Reject::InvalidCount { count } => format!("invalid_count:{count}"),
        Reject::SourceEmpty(from) => format!("source_empty:{}", pile_str(from)),
        Reject::NotEnoughCards {
            from,
            count,
            available,
        } => format!(
            "not_enough_cards:{}:{}:{}",
            pile_str(from),
            count,
            available
        ),
        Reject::FaceDownCard { column, index } => {
            format!("face_down_card:{column}:{index}")
        }
        Reject::RunNotDescendingAlternating { column } => {
            format!("run_not_descending_alternating:{column}")
        }
        Reject::EmptyTableauNeedsKing { card } => {
            format!("empty_tableau_needs_king:{}", card_str(card))
        }
        Reject::TableauBuildMismatch { card, onto } => {
            format!(
                "tableau_build_mismatch:{}:{}",
                card_str(card),
                card_str(onto)
            )
        }
        Reject::FoundationSuitMismatch { card, suit } => {
            format!(
                "foundation_suit_mismatch:{}:{}",
                card_str(card),
                suit_name(suit)
            )
        }
        Reject::FoundationNotNext {
            card,
            foundation_top,
        } => format!(
            "foundation_not_next:{}:{}",
            card_str(card),
            match foundation_top {
                None => "none".to_string(),
                Some(top) => format!("some:{}", card_str(top)),
            }
        ),
    }
}

fn event_str(event: Event) -> String {
    match event {
        Event::Drew { count } => format!("drew:{count}"),
        Event::Recycled { count } => format!("recycled:{count}"),
        Event::Moved {
            from,
            to,
            count,
            exposed,
        } => format!(
            "moved:{}:{}:{}:{}",
            pile_str(from),
            pile_str(to),
            count,
            match exposed {
                None => "none".to_string(),
                Some(card) => format!("some:{}", card_str(card)),
            }
        ),
    }
}

fn join_comma(items: &[String]) -> String {
    items.join(",")
}

fn card_list_str(cards: &[Card]) -> String {
    let items: Vec<String> = cards.iter().map(|&card| card_str(card)).collect();
    format!("{}:{}", cards.len(), join_comma(&items))
}

fn column_str(column: &[TableauCard]) -> String {
    let items: Vec<String> = column
        .iter()
        .map(|slot| {
            format!(
                "{}{}",
                card_str(slot.card()),
                if slot.is_face_up() { "u" } else { "d" }
            )
        })
        .collect();
    format!("{}:{}", column.len(), join_comma(&items))
}

fn game_key(game: &Game) -> String {
    format!(
        "seed={}|draw={}|status={}|won={}|remaining={}|hash={}|stock={}|waste={}|fC={}|fD={}|fH={}|fS={}|t0={}|t1={}|t2={}|t3={}|t4={}|t5={}|t6={}",
        game.seed(),
        game.draw_mode().count(),
        if game.is_won() { "won" } else { "in_progress" },
        bool_str(game.is_won()),
        game.remaining(),
        hash_hex(game.state_hash()),
        card_list_str(game.stock()),
        card_list_str(game.waste()),
        card_list_str(game.foundation(Suit::Clubs)),
        card_list_str(game.foundation(Suit::Diamonds)),
        card_list_str(game.foundation(Suit::Hearts)),
        card_list_str(game.foundation(Suit::Spades)),
        column_str(game.tableau(0).unwrap()),
        column_str(game.tableau(1).unwrap()),
        column_str(game.tableau(2).unwrap()),
        column_str(game.tableau(3).unwrap()),
        column_str(game.tableau(4).unwrap()),
        column_str(game.tableau(5).unwrap()),
        column_str(game.tableau(6).unwrap()),
    )
}

fn legal_line(label: &str, game: &Game) -> String {
    let actions = game.legal_actions();
    let items: Vec<String> = actions.iter().map(|&action| action_str(action)).collect();
    format!(
        "legal {label} count={} actions=[{}]",
        actions.len(),
        join_comma(&items)
    )
}

fn step_line(game: &Game, action: Action) -> (String, Game) {
    let mut next = game.clone();
    let before_hash = hash_hex(game.state_hash());
    match next.apply(action) {
        Ok(event) => {
            let line = format!(
                "step {} -> ok {} hash={}",
                action_str(action),
                event_str(event),
                hash_hex(next.state_hash())
            );
            (line, next)
        }
        Err(reject) => {
            let unchanged = next == *game;
            let line = format!(
                "step {} -> err {} unchanged={} hash={}",
                action_str(action),
                reject_str(reject),
                bool_str(unchanged),
                before_hash
            );
            (line, next)
        }
    }
}

fn trace(name: &str, game: &Game, actions: &[Action]) -> Vec<String> {
    let mut lines = Vec::new();
    lines.push(format!("trace {name} start {}", game_key(game)));
    let mut current = game.clone();
    for &action in actions {
        let (line, next) = step_line(&current, action);
        lines.push(line);
        current = next;
    }
    lines
}

fn run_pure(game: &Game, actions: &[Action]) -> Option<Game> {
    let mut current = game.clone();
    for &action in actions {
        current.apply(action).ok()?;
    }
    Some(current)
}

fn config(seed: u64, mode: DrawMode) -> Config {
    Config::new(seed, mode)
}

fn foundation_moves(from: PileRef, suit: Suit, count: usize) -> Vec<Action> {
    (0..count)
        .map(|_| Action::move_cards(from, PileRef::Foundation(suit), 1))
        .collect()
}

fn stock_foundation_round(suit: Suit, rounds: usize) -> Vec<Action> {
    let mut actions = Vec::new();
    for _ in 0..rounds {
        actions.push(Action::Draw);
        actions.push(Action::move_cards(
            PileRef::Waste,
            PileRef::Foundation(suit),
            1,
        ));
    }
    actions
}

fn deck_from_indices(indices: &[u8]) -> [Card; 52] {
    assert_eq!(indices.len(), 52);
    let mut cards = [Card::from_index(0).unwrap(); 52];
    for (slot, &index) in cards.iter_mut().zip(indices.iter()) {
        *slot = Card::from_index(index).unwrap();
    }
    cards
}

const SCRIPTED_WIN_DECK_INDICES: [u8; 52] = [
    50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 51, 37, 36, 35, 34, 33, 32, 24, 23, 11, 10, 9,
    38, 26, 27, 28, 29, 30, 31, 17, 18, 19, 20, 21, 22, 25, 13, 14, 15, 16, 5, 6, 7, 8, 2, 3, 4, 0,
    1, 12,
];

fn scripted_win_deck() -> [Card; 52] {
    deck_from_indices(&SCRIPTED_WIN_DECK_INDICES)
}

fn scripted_win_actions() -> Vec<Action> {
    let mut actions = Vec::new();
    for k in 0..4usize {
        actions.extend(foundation_moves(
            PileRef::Tableau(k as u8),
            Suit::Clubs,
            k + 1,
        ));
    }
    actions.extend(stock_foundation_round(Suit::Clubs, 3));
    actions.extend(foundation_moves(PileRef::Tableau(4), Suit::Diamonds, 5));
    actions.extend(foundation_moves(PileRef::Tableau(5), Suit::Diamonds, 6));
    actions.extend(stock_foundation_round(Suit::Diamonds, 2));
    actions.extend(foundation_moves(PileRef::Tableau(6), Suit::Hearts, 7));
    actions.extend(stock_foundation_round(Suit::Hearts, 6));
    actions.extend(stock_foundation_round(Suit::Spades, 13));
    actions
}

fn drain_deck() -> [Card; 52] {
    let mut indices: Vec<u8> = vec![
        48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 51, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12,
    ];
    indices.extend((0..26u8).map(|i| i + 13));
    indices.extend([49u8, 50u8]);
    assert_eq!(indices.len(), 52);
    deck_from_indices(&indices)
}

fn drain_actions() -> Vec<Action> {
    let mut suits = Vec::new();
    suits.extend(std::iter::repeat_n(Suit::Clubs, 13));
    suits.extend(std::iter::repeat_n(Suit::Spades, 11));
    let mut actions = Vec::new();
    for suit in suits {
        actions.push(Action::Draw);
        actions.push(Action::move_cards(
            PileRef::Waste,
            PileRef::Foundation(suit),
            1,
        ));
    }
    actions
}

fn deal_lines() -> Vec<String> {
    let special = [
        config(0, DrawMode::One),
        config(0, DrawMode::Three),
        config(1, DrawMode::One),
        config(42, DrawMode::Three),
        config(42, DrawMode::One),
        config(123, DrawMode::One),
        config(4_294_967_295, DrawMode::Three),
        config(0xDEAD_BEEF, DrawMode::Three),
        config(u64::MAX, DrawMode::One),
    ];
    special
        .iter()
        .map(|&cfg| {
            format!(
                "deal seed={} draw={} {}",
                cfg.seed,
                cfg.draw_mode.count(),
                game_key(&Game::new(cfg))
            )
        })
        .collect()
}

fn corpus_lines() -> Vec<String> {
    let mut lines = Vec::new();
    for seed in 0..16u64 {
        for mode in [DrawMode::One, DrawMode::Three] {
            let cfg = config(seed, mode);
            let game = Game::new(cfg);
            let top = match game.stock().last() {
                None => "none".to_string(),
                Some(card) => card_str(*card),
            };
            lines.push(format!(
                "corpus seed={} draw={} hash={} stock_top={}",
                seed,
                mode.count(),
                hash_hex(game.state_hash()),
                top
            ));
        }
    }
    lines
}

fn shuffle_lines() -> Vec<String> {
    let special = [
        config(0, DrawMode::One),
        config(0, DrawMode::Three),
        config(1, DrawMode::One),
        config(42, DrawMode::Three),
        config(42, DrawMode::One),
        config(123, DrawMode::One),
        config(4_294_967_295, DrawMode::Three),
        config(0xDEAD_BEEF, DrawMode::Three),
        config(u64::MAX, DrawMode::One),
    ];
    special
        .iter()
        .map(|&cfg| {
            let mut deck = Deck::standard();
            deck.shuffle(&mut SplitMix64::new(cfg.seed));
            let manual = Game::from_deck(cfg, deck).unwrap();
            let seeded = Game::new(cfg);
            let matches = manual == seeded;
            format!(
                "shuffle seed={} draw={} manual_matches_new={} hash={}",
                cfg.seed,
                cfg.draw_mode.count(),
                bool_str(matches),
                hash_hex(seeded.state_hash())
            )
        })
        .collect()
}

fn initial_legal_lines() -> Vec<String> {
    let cases = [
        config(0, DrawMode::One),
        config(1, DrawMode::Three),
        config(42, DrawMode::Three),
        config(123, DrawMode::One),
    ];
    cases
        .iter()
        .map(|&cfg| {
            legal_line(
                &format!("initial seed={} draw={}", cfg.seed, cfg.draw_mode.count()),
                &Game::new(cfg),
            )
        })
        .collect()
}

fn seed0_sequence() -> Vec<String> {
    let game = Game::new(config(0, DrawMode::One));
    let actions = [
        Action::Draw,
        Action::Recycle,
        Action::move_cards(PileRef::Tableau(0), PileRef::Tableau(3), 1),
        Action::move_cards(PileRef::Tableau(4), PileRef::Foundation(Suit::Diamonds), 1),
        Action::move_cards(PileRef::Tableau(4), PileRef::Foundation(Suit::Diamonds), 1),
        Action::move_cards(PileRef::Waste, PileRef::Foundation(Suit::Hearts), 1),
        Action::move_cards(PileRef::Tableau(3), PileRef::Foundation(Suit::Clubs), 1),
        Action::Draw,
    ];
    trace("seed0_draw_and_moves", &game, &actions)
}

fn seed42_sequence() -> Vec<String> {
    let game = Game::new(config(42, DrawMode::Three));
    let actions = [
        Action::Draw,
        Action::move_cards(PileRef::Waste, PileRef::Foundation(Suit::Clubs), 1),
        Action::move_cards(PileRef::Waste, PileRef::Foundation(Suit::Diamonds), 1),
        Action::Draw,
        Action::move_cards(PileRef::Waste, PileRef::Tableau(0), 1),
        Action::Recycle,
    ];
    trace("seed42_three_draw", &game, &actions)
}

fn full_pass_42() -> Vec<String> {
    let game = Game::new(config(42, DrawMode::Three));
    let mut actions: Vec<Action> = std::iter::repeat_n(Action::Draw, 8).collect();
    actions.push(Action::Recycle);
    actions.extend(std::iter::repeat_n(Action::Draw, 8));
    actions.push(Action::Recycle);
    actions.push(Action::Draw);
    trace("seed42_full_pass_recycle", &game, &actions)
}

fn scripted_deck_game() -> Game {
    Game::from_permutation(config(77, DrawMode::One), &scripted_win_deck()).unwrap()
}

fn validation_trace() -> Vec<String> {
    let game = scripted_deck_game();
    let actions = [
        Action::move_cards(PileRef::Tableau(1), PileRef::Foundation(Suit::Hearts), 1),
        Action::move_cards(PileRef::Tableau(1), PileRef::Tableau(0), 1),
        Action::move_cards(PileRef::Tableau(0), PileRef::Foundation(Suit::Clubs), 1),
        Action::move_cards(PileRef::Tableau(0), PileRef::Tableau(1), 1),
        Action::move_cards(PileRef::Foundation(Suit::Diamonds), PileRef::Tableau(1), 1),
        Action::move_cards(PileRef::Tableau(1), PileRef::Tableau(0), 1),
        Action::move_cards(PileRef::Tableau(1), PileRef::Foundation(Suit::Clubs), 1),
        Action::move_cards(PileRef::Tableau(6), PileRef::Foundation(Suit::Clubs), 1),
        Action::move_cards(PileRef::Tableau(2), PileRef::Tableau(0), 2),
        Action::move_cards(PileRef::Tableau(2), PileRef::Foundation(Suit::Clubs), 1),
        Action::move_cards(PileRef::Tableau(4), PileRef::Tableau(0), 6),
        Action::move_cards(PileRef::Tableau(4), PileRef::Foundation(Suit::Diamonds), 2),
        Action::move_cards(PileRef::Tableau(4), PileRef::Tableau(0), 0),
        Action::move_cards(PileRef::Tableau(4), PileRef::Tableau(4), 1),
        Action::move_cards(PileRef::Tableau(4), PileRef::Tableau(7), 1),
        Action::move_cards(PileRef::Stock, PileRef::Waste, 1),
        Action::move_cards(PileRef::Tableau(6), PileRef::Tableau(0), 1),
    ];
    trace("scripted_validation", &game, &actions)
}

fn win_game() -> Game {
    let initial = Game::from_permutation(config(123, DrawMode::One), &scripted_win_deck()).unwrap();
    run_pure(&initial, &scripted_win_actions()).unwrap_or(initial)
}

fn win_lines() -> Vec<String> {
    let initial = Game::from_permutation(config(123, DrawMode::One), &scripted_win_deck()).unwrap();
    let actions = scripted_win_actions();
    let mut lines = trace("scripted_full_win", &initial, &actions);
    let won = win_game();
    lines.push(format!("win_final {}", game_key(&won)));
    lines.push(format!("win_legal_count={}", won.legal_actions().len()));
    let replay = Game::from_permutation(config(123, DrawMode::One), &scripted_win_deck()).unwrap();
    let replay_line = match run_pure(&replay, &actions) {
        Some(final_game) => format!(
            "hash={} matches={}",
            hash_hex(final_game.state_hash()),
            bool_str(final_game == won && final_game.state_hash() == won.state_hash())
        ),
        None => "failed".to_string(),
    };
    lines.push(format!("win_replay {replay_line}"));
    lines.extend(trace(
        "won_game_rejects",
        &won,
        &[
            Action::Draw,
            Action::Recycle,
            Action::move_cards(PileRef::Foundation(Suit::Spades), PileRef::Tableau(0), 1),
        ],
    ));
    lines
}

fn drain_lines() -> Vec<String> {
    let initial = Game::from_permutation(config(9, DrawMode::One), &drain_deck()).unwrap();
    let actions = drain_actions();
    match run_pure(&initial, &actions) {
        None => vec!["drain_failed".to_string()],
        Some(game) => {
            let mut lines = vec![
                "drain_ok=true".to_string(),
                format!("drain_final {}", game_key(&game)),
            ];
            lines.extend(trace(
                "drained_empty_stock_waste",
                &game,
                &[
                    Action::Draw,
                    Action::Recycle,
                    Action::move_cards(PileRef::Waste, PileRef::Foundation(Suit::Clubs), 1),
                    Action::move_cards(PileRef::Tableau(0), PileRef::Tableau(1), 1),
                ],
            ));
            lines
        }
    }
}

fn replay_lines() -> Vec<String> {
    let a = Game::new(config(0, DrawMode::One));
    let b = Game::new(config(0, DrawMode::One));
    let c = Game::new(config(1, DrawMode::One));
    let d = Game::new(config(0, DrawMode::Three));

    let mut draw_a = a.clone();
    assert!(draw_a.apply(Action::Draw).is_ok());
    let mut draw_b = b.clone();
    assert!(draw_b.apply(Action::Draw).is_ok());
    let mut draw_three = Game::new(config(42, DrawMode::Three));
    assert!(draw_three.apply(Action::Draw).is_ok());

    let identity: Vec<Card> = (0..52u8).map(|i| Card::from_index(i).unwrap()).collect();
    let identity_arr: [Card; 52] = identity.clone().try_into().unwrap();
    let mut swapped = identity.clone();
    swapped.swap(48, 50);
    let swapped_arr: [Card; 52] = swapped.try_into().unwrap();
    let hidden_a = Game::from_permutation(config(5, DrawMode::One), &identity_arr).ok();
    let hidden_b = Game::from_permutation(config(5, DrawMode::One), &swapped_arr).ok();
    let hidden_diff = match (hidden_a, hidden_b) {
        (Some(ga), Some(gb)) => state_diff(ga.state_hash(), gb.state_hash()),
        _ => false,
    };
    let identity_deck = Deck::from_cards(&identity).unwrap();
    let from_deck = Game::from_deck(config(5, DrawMode::One), identity_deck).unwrap();
    let from_perm = Game::from_permutation(config(5, DrawMode::One), &identity_arr).unwrap();
    let from_deck_eq = from_deck == from_perm;

    let mut with_dup = identity.clone();
    with_dup[51] = identity[0];
    let with_dup_arr: [Card; 52] = with_dup.try_into().unwrap();
    let duplicate_result = match Game::from_permutation(config(5, DrawMode::One), &with_dup_arr) {
        Ok(_) => "ok".to_string(),
        Err(DealError::DuplicateCard(card)) => format!("duplicate_card:{}", card_str(card)),
        Err(DealError::IncompleteDeck { len }) => format!("incomplete_deck:{len}"),
    };
    let empty_result = match Game::from_deck(config(5, DrawMode::One), Deck::empty()) {
        Ok(_) => "ok".to_string(),
        Err(DealError::DuplicateCard(card)) => format!("duplicate_card:{}", card_str(card)),
        Err(DealError::IncompleteDeck { len }) => format!("incomplete_deck:{len}"),
    };
    let mut short_deck = Deck::standard();
    short_deck.draw();
    let short_result = match Game::from_deck(config(5, DrawMode::One), short_deck) {
        Ok(_) => "ok".to_string(),
        Err(DealError::DuplicateCard(card)) => format!("duplicate_card:{}", card_str(card)),
        Err(DealError::IncompleteDeck { len }) => format!("incomplete_deck:{len}"),
    };

    let mut full_actions: Vec<Action> = std::iter::repeat_n(Action::Draw, 24).collect();
    full_actions.push(Action::Recycle);
    let initial = Game::new(config(0, DrawMode::One));
    let full_pass = match run_pure(&initial, &full_actions) {
        Some(final_game) => final_game.state_hash() == initial.state_hash(),
        None => false,
    };

    vec![
        format!("replay same_seed_equal={}", bool_str(a == b)),
        format!(
            "replay same_seed_hash_equal={}",
            bool_str(a.state_hash() == b.state_hash())
        ),
        format!(
            "replay different_seed_hash_diff={}",
            bool_str(a.state_hash() != c.state_hash())
        ),
        format!(
            "replay different_draw_mode_hash_diff={}",
            bool_str(a.state_hash() != d.state_hash())
        ),
        format!("replay draw_history_equal={}", bool_str(draw_a == draw_b)),
        format!("replay draw1_seed0_hash={}", hash_hex(draw_a.state_hash())),
        format!(
            "replay draw3_seed42_hash={}",
            hash_hex(draw_three.state_hash())
        ),
        format!("replay hidden_card_hash_diff={}", bool_str(hidden_diff)),
        format!(
            "replay from_deck_equals_from_permutation={}",
            bool_str(from_deck_eq)
        ),
        format!("replay draw1_full_pass_restores={}", bool_str(full_pass)),
        format!(
            "validation duplicate={} empty={} short={}",
            duplicate_result, empty_result, short_result
        ),
    ]
}

fn state_diff(a: u64, b: u64) -> bool {
    a != b
}

fn report_lines() -> Vec<String> {
    let mut lines = vec!["solitaire_conformance v1".to_string()];
    lines.extend(deal_lines());
    lines.extend(corpus_lines());
    lines.extend(shuffle_lines());
    lines.extend(initial_legal_lines());
    lines.extend(seed0_sequence());
    lines.extend(seed42_sequence());
    lines.extend(full_pass_42());
    lines.extend(validation_trace());
    lines.extend(win_lines());
    lines.extend(drain_lines());
    lines.extend(replay_lines());
    lines
}

fn main() {
    for line in report_lines() {
        println!("{line}");
    }
}
