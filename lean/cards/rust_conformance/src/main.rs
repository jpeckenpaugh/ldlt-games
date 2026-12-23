//! Rust conformance oracle for `ldlt-cards`.
//!
//! Emits a deterministic report covering card encoding/decoding/display and
//! ordering, `CardSet` algebra/cardinality/iteration/raw bits, standard and
//! euchre decks, `Deck::from_cards` rejections, draw/remove semantics,
//! deterministic SplitMix64 vectors, and seeded Fisher–Yates shuffles.
//! `Main.lean` emits the same bytes from the Lean model; `check_conformance.sh`
//! diffs the two reports.

use ldlt_cards::{Card, CardSet, Deck, DeckError, DECK_CAPACITY};
use ldlt_rng::SplitMix64;

fn bstr(value: bool) -> &'static str {
    if value {
        "true"
    } else {
        "false"
    }
}

fn card(index: u8) -> Card {
    Card::from_index(index).expect("valid card index")
}

fn suit_name(suit: ldlt_cards::Suit) -> &'static str {
    match suit {
        ldlt_cards::Suit::Clubs => "clubs",
        ldlt_cards::Suit::Diamonds => "diamonds",
        ldlt_cards::Suit::Hearts => "hearts",
        ldlt_cards::Suit::Spades => "spades",
    }
}

fn rank_name(rank: ldlt_cards::Rank) -> &'static str {
    match rank {
        ldlt_cards::Rank::Two => "two",
        ldlt_cards::Rank::Three => "three",
        ldlt_cards::Rank::Four => "four",
        ldlt_cards::Rank::Five => "five",
        ldlt_cards::Rank::Six => "six",
        ldlt_cards::Rank::Seven => "seven",
        ldlt_cards::Rank::Eight => "eight",
        ldlt_cards::Rank::Nine => "nine",
        ldlt_cards::Rank::Ten => "ten",
        ldlt_cards::Rank::Jack => "jack",
        ldlt_cards::Rank::Queen => "queen",
        ldlt_cards::Rank::King => "king",
        ldlt_cards::Rank::Ace => "ace",
    }
}

fn color_name(color: ldlt_cards::Color) -> &'static str {
    match color {
        ldlt_cards::Color::Red => "red",
        ldlt_cards::Color::Black => "black",
    }
}

fn indices(cards: &[Card]) -> String {
    cards
        .iter()
        .map(|c| c.index().to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn displays(cards: &[Card]) -> String {
    cards
        .iter()
        .map(|c| c.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn set_indices(set: CardSet) -> String {
    set.into_iter()
        .map(|c| c.index().to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn set_indices_rev(set: CardSet) -> String {
    set.into_iter()
        .rev()
        .map(|c| c.index().to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn dash_list(values: &[Option<Card>]) -> String {
    values
        .iter()
        .map(|value| {
            value
                .map(|c| c.index().to_string())
                .unwrap_or_else(|| "-".to_string())
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn is_perm_indices(original: &[u8], shuffled: &[u8]) -> bool {
    if original.len() != shuffled.len() {
        return false;
    }
    let mut sorted_shuffled = shuffled.to_vec();
    sorted_shuffled.sort_unstable();
    let distinct = {
        let mut deduped = sorted_shuffled.clone();
        deduped.dedup();
        deduped.len() == shuffled.len()
    };
    let mut sorted_original = original.to_vec();
    sorted_original.sort_unstable();
    distinct && sorted_shuffled == sorted_original
}

fn shuffle_line(name: &str, seed: u64, deck: &Deck) {
    let original: Vec<u8> = deck.cards().iter().map(|c| c.index()).collect();
    let mut shuffled = deck.clone();
    let mut rng = SplitMix64::new(seed);
    shuffled.shuffle(&mut rng);
    let result: Vec<u8> = shuffled.cards().iter().map(|c| c.index()).collect();
    let mut sorted = result.clone();
    sorted.sort_unstable();
    let dedup_len = {
        let mut deduped = sorted.clone();
        deduped.dedup();
        deduped.len()
    };
    let distinct = dedup_len == result.len();
    let permutation = is_perm_indices(&original, &result);
    println!(
        "shuffle|deck={}|seed={}|state={:016x}|len={}|distinct={}|permutation={}|indices={}",
        name,
        seed,
        rng.state(),
        result.len(),
        bstr(distinct),
        bstr(permutation),
        result
            .iter()
            .map(|index| index.to_string())
            .collect::<Vec<_>>()
            .join(",")
    );
}

fn from_cards_error_line(case: &str, error: DeckError) {
    match error {
        DeckError::DuplicateCard(c) => {
            println!(
                "from_cards|case={}|result=error|kind=duplicate|card={}|display={}",
                case, c, error
            );
        }
        DeckError::TooManyCards { count } => {
            println!(
                "from_cards|case={}|result=error|kind=too_many|count={}|display={}",
                case, count, error
            );
        }
    }
}

fn main() {
    println!("== cards ==");

    for suit in ldlt_cards::Suit::ALL {
        let decoded = ldlt_cards::Suit::from_index(suit.index()) == Some(suit);
        println!(
            "suit|index={}|name={}|symbol={}|color={}|from_index_roundtrip={}",
            suit.index(),
            suit_name(suit),
            match suit {
                ldlt_cards::Suit::Clubs => 'C',
                ldlt_cards::Suit::Diamonds => 'D',
                ldlt_cards::Suit::Hearts => 'H',
                ldlt_cards::Suit::Spades => 'S',
            },
            color_name(suit.color()),
            bstr(decoded)
        );
    }
    println!(
        "decode|kind=suit|input=4|result={}|input=255|result={}",
        match ldlt_cards::Suit::from_index(4) {
            Some(s) => suit_name(s),
            None => "-",
        },
        match ldlt_cards::Suit::from_index(255) {
            Some(s) => suit_name(s),
            None => "-",
        }
    );

    for rank in ldlt_cards::Rank::ALL {
        let decoded = ldlt_cards::Rank::from_index(rank.index()) == Some(rank);
        let symbol = match rank {
            ldlt_cards::Rank::Two => '2',
            ldlt_cards::Rank::Three => '3',
            ldlt_cards::Rank::Four => '4',
            ldlt_cards::Rank::Five => '5',
            ldlt_cards::Rank::Six => '6',
            ldlt_cards::Rank::Seven => '7',
            ldlt_cards::Rank::Eight => '8',
            ldlt_cards::Rank::Nine => '9',
            ldlt_cards::Rank::Ten => 'T',
            ldlt_cards::Rank::Jack => 'J',
            ldlt_cards::Rank::Queen => 'Q',
            ldlt_cards::Rank::King => 'K',
            ldlt_cards::Rank::Ace => 'A',
        };
        println!(
            "rank|index={}|name={}|symbol={}|from_index_roundtrip={}",
            rank.index(),
            rank_name(rank),
            symbol,
            bstr(decoded)
        );
    }
    println!(
        "decode|kind=rank|input=13|result={}|input=255|result={}",
        match ldlt_cards::Rank::from_index(13) {
            Some(r) => rank_name(r),
            None => "-",
        },
        match ldlt_cards::Rank::from_index(255) {
            Some(r) => rank_name(r),
            None => "-",
        }
    );

    for index in 0..52u8 {
        let c = card(index);
        println!(
            "card|index={}|display={}|rank={}|rank_index={}|suit={}|suit_index={}|color={}|from_index_roundtrip={}",
            c.index(),
            c,
            rank_name(c.rank()),
            c.rank().index(),
            suit_name(c.suit()),
            c.suit().index(),
            color_name(c.color()),
            bstr(Card::from_index(c.index()) == Some(c))
        );
    }
    println!(
        "decode|kind=card|input=52|result={}|input=255|result={}",
        match Card::from_index(52) {
            Some(c) => c.to_string(),
            None => "-".to_string(),
        },
        match Card::from_index(255) {
            Some(c) => c.to_string(),
            None => "-".to_string(),
        }
    );

    let fixture = card(21);
    println!(
        "card_fixture|index={}|display={}|rank={}|suit={}|color={}|encode_eq={}",
        fixture.index(),
        fixture,
        rank_name(fixture.rank()),
        suit_name(fixture.suit()),
        color_name(fixture.color()),
        bstr(Card::new(fixture.rank(), fixture.suit()) == fixture)
    );

    let mut ordered = vec![card(51), card(0), card(37)];
    ordered.sort();
    println!(
        "order|input=51,0,37|sorted={}|canonical={}",
        indices(&ordered),
        bstr(ordered == vec![card(0), card(37), card(51)])
    );

    println!("== cardset ==");
    let empty = CardSet::empty();
    let full = CardSet::full();
    let a = CardSet::from_iter([card(0), card(1), card(2)]);
    let b = CardSet::from_iter([card(2), card(3)]);
    println!(
        "set|name=empty|bits={}|len={}|iter={}|rev={}",
        empty.bits(),
        empty.len(),
        set_indices(empty),
        set_indices_rev(empty)
    );
    println!(
        "set|name=full|bits={}|len={}|iter={}|rev={}",
        full.bits(),
        full.len(),
        set_indices(full),
        set_indices_rev(full)
    );
    println!(
        "set|name=A|bits={}|len={}|iter={}|rev={}",
        a.bits(),
        a.len(),
        set_indices(a),
        set_indices_rev(a)
    );
    println!(
        "set|name=B|bits={}|len={}|iter={}|rev={}",
        b.bits(),
        b.len(),
        set_indices(b),
        set_indices_rev(b)
    );
    let u = a.union(b);
    let inter = a.intersection(b);
    let dab = a.difference(b);
    let dba = b.difference(a);
    let ca = a.complement();
    println!(
        "ops|union|bits={}|len={}|iter={}",
        u.bits(),
        u.len(),
        set_indices(u)
    );
    println!(
        "ops|intersection|bits={}|len={}|iter={}",
        inter.bits(),
        inter.len(),
        set_indices(inter)
    );
    println!(
        "ops|difference_ab|bits={}|len={}|iter={}",
        dab.bits(),
        dab.len(),
        set_indices(dab)
    );
    println!(
        "ops|difference_ba|bits={}|len={}|iter={}",
        dba.bits(),
        dba.len(),
        set_indices(dba)
    );
    println!(
        "ops|complement_A|bits={}|len={}|iter={}",
        ca.bits(),
        ca.len(),
        set_indices(ca)
    );

    let from_max = CardSet::from_bits(u64::MAX);
    let from_high = CardSet::from_bits((1u64 << 60) | (1u64 << 51));
    println!(
        "from_bits|input=18446744073709551615|bits={}|len={}|iter_len={}",
        from_max.bits(),
        from_max.len(),
        from_max.into_iter().len()
    );
    println!(
        "from_bits|input={}|bits={}|len={}|iter={}",
        (1u64 << 60) | (1u64 << 51),
        from_high.bits(),
        from_high.len(),
        set_indices(from_high)
    );

    let mut mutset = CardSet::empty();
    let r1 = mutset.insert(card(51));
    println!(
        "insert|step=insert_AS|returned={}|len={}|contains={}",
        bstr(r1),
        mutset.len(),
        bstr(mutset.contains(card(51)))
    );
    let r2 = mutset.insert(card(51));
    println!(
        "insert|step=insert_AS_again|returned={}|len={}|contains={}",
        bstr(r2),
        mutset.len(),
        bstr(mutset.contains(card(51)))
    );
    let r3 = mutset.remove(card(51));
    println!(
        "insert|step=remove_AS|returned={}|len={}|contains={}",
        bstr(r3),
        mutset.len(),
        bstr(mutset.contains(card(51)))
    );
    let r4 = mutset.remove(card(51));
    println!(
        "insert|step=remove_AS_again|returned={}|len={}|contains={}",
        bstr(r4),
        mutset.len(),
        bstr(mutset.contains(card(51)))
    );

    let iter_set = CardSet::from_iter([card(0), card(7), card(51)]);
    let mut it = iter_set.iter();
    let hint = it.size_hint();
    let n1 = it.next();
    let n2 = it.next_back();
    let l1 = it.len();
    let n3 = it.next();
    let n4 = it.next();
    let n5 = it.next_back();
    let l2 = it.len();
    println!(
        "iter_mix|set={}|hint={},{}|next={}|back={}|len={}|next2={}|next3={}|back2={}|final_len={}",
        set_indices(iter_set),
        hint.0,
        hint.1.unwrap_or(0),
        dash_list(&[n1]),
        dash_list(&[n2]),
        l1,
        dash_list(&[n3]),
        dash_list(&[n4]),
        dash_list(&[n5]),
        l2
    );

    let cset = CardSet::from_iter([card(2)]);
    let laws = [
        ("union_comm", a.union(b) == b.union(a)),
        (
            "union_assoc",
            a.union(b).union(cset) == a.union(b.union(cset)),
        ),
        ("union_idem", a.union(a) == a),
        ("union_empty", empty.union(a) == a),
        ("intersection_comm", a.intersection(b) == b.intersection(a)),
        (
            "intersection_assoc",
            a.intersection(b).intersection(cset) == a.intersection(b.intersection(cset)),
        ),
        ("intersection_idem", a.intersection(a) == a),
        ("intersection_full", full.intersection(a) == a),
        ("complement_involution", ca.complement() == a),
        (
            "difference_eq_intersection_complement",
            a.difference(b) == a.intersection(b.complement()),
        ),
        (
            "union_difference_intersection",
            a.difference(b).union(a.intersection(b)) == a,
        ),
        ("union_complement_full", a.union(ca) == full),
        ("intersection_complement_empty", a.intersection(ca) == empty),
        (
            "len_union_add_intersection",
            u.len() + inter.len() == a.len() + b.len(),
        ),
        ("len_complement_add", ca.len() + a.len() == 52),
        (
            "len_difference_add_intersection",
            dab.len() + inter.len() == a.len(),
        ),
        (
            "de_morgan_union",
            a.union(b).complement() == a.complement().intersection(b.complement()),
        ),
        (
            "de_morgan_intersection",
            a.intersection(b).complement() == a.complement().union(b.complement()),
        ),
    ];
    let law_text = laws
        .iter()
        .map(|(name, value)| format!("{}={}", name, bstr(*value)))
        .collect::<Vec<_>>()
        .join("|");
    println!("laws|{}", law_text);

    println!("== decks ==");
    let standard = Deck::standard();
    let euchre = Deck::euchre();
    let standard_distinct = {
        let mut idx: Vec<u8> = standard.cards().iter().map(|c| c.index()).collect();
        idx.sort_unstable();
        idx.dedup();
        idx.len() == standard.len()
    };
    println!(
        "deck|kind=standard|len={}|capacity={}|full={}|distinct={}|contains_all={}|top={}|indices={}|displays={}",
        standard.len(),
        DECK_CAPACITY,
        bstr(standard.is_full()),
        bstr(standard_distinct),
        bstr((0..52u8).all(|i| standard.contains(card(i)))),
        standard.cards().last().map(|c| c.to_string()).unwrap_or_else(|| "-".to_string()),
        indices(standard.cards()),
        displays(standard.cards())
    );
    let euchre_distinct = {
        let mut idx: Vec<u8> = euchre.cards().iter().map(|c| c.index()).collect();
        idx.sort_unstable();
        idx.dedup();
        idx.len() == euchre.len()
    };
    println!(
        "deck|kind=euchre|len={}|full={}|distinct={}|all_nine_to_ace={}|top={}|indices={}|displays={}",
        euchre.len(),
        bstr(euchre.is_full()),
        bstr(euchre_distinct),
        bstr(euchre
            .cards()
            .iter()
            .all(|c| ldlt_cards::Rank::Nine <= c.rank())),
        euchre.cards().last().map(|c| c.to_string()).unwrap_or_else(|| "-".to_string()),
        indices(euchre.cards()),
        displays(euchre.cards())
    );

    let mut standard_draw = Deck::standard();
    let mut drawn = Vec::new();
    for _ in 0..5 {
        drawn.push(standard_draw.draw());
    }
    println!(
        "draw|deck=standard|draw5={}|len={}|contains_AS={}|top_after={}",
        dash_list(&drawn),
        standard_draw.len(),
        bstr(standard_draw.contains(card(51))),
        standard_draw
            .cards()
            .last()
            .map(|c| c.to_string())
            .unwrap_or_else(|| "-".to_string())
    );

    let mut small_draw = Deck::from_cards(&[card(0), card(1), card(2)]).expect("small deck");
    let d1 = small_draw.draw();
    let d2 = small_draw.draw();
    let d3 = small_draw.draw();
    let d4 = small_draw.draw();
    println!(
        "draw|deck=small|sequence={}|len={}|empty={}",
        dash_list(&[d1, d2, d3, d4]),
        small_draw.len(),
        bstr(small_draw.is_empty())
    );

    let order_cards = [card(51), card(0), card(37)];
    match Deck::from_cards(&order_cards) {
        Ok(mut d) => {
            let draws = [d.draw(), d.draw(), d.draw()];
            println!(
                "from_cards|case=order|result=ok|len=3|indices={}|draws={}",
                indices(&order_cards),
                dash_list(&draws)
            );
        }
        Err(error) => from_cards_error_line("order", error),
    }
    match Deck::from_cards(&[card(51), card(0), card(51)]) {
        Ok(_) => println!("from_cards|case=duplicate|result=ok"),
        Err(error) => from_cards_error_line("duplicate", error),
    }
    match Deck::from_cards(&[card(0), card(51), card(37), card(0)]) {
        Ok(_) => println!("from_cards|case=duplicate_later|result=ok"),
        Err(error) => from_cards_error_line("duplicate_later", error),
    }
    let too_many = vec![card(0); 53];
    match Deck::from_cards(&too_many) {
        Ok(_) => println!("from_cards|case=too_many|result=ok"),
        Err(error) => from_cards_error_line("too_many", error),
    }
    let too_many_dup = vec![card(7); 53];
    match Deck::from_cards(&too_many_dup) {
        Ok(_) => println!("from_cards|case=too_many_precedence|result=ok"),
        Err(error) => from_cards_error_line("too_many_precedence", error),
    }
    let all: Vec<Card> = (0..52u8).map(card).collect();
    match Deck::from_cards(&all) {
        Ok(d) => {
            let distinct = {
                let mut idx: Vec<u8> = d.cards().iter().map(|c| c.index()).collect();
                idx.sort_unstable();
                idx.dedup();
                idx.len() == d.len()
            };
            println!(
                "from_cards|case=full|result=ok|len={}|indices_len={}|distinct={}",
                d.len(),
                indices(d.cards()).split(',').count(),
                bstr(distinct)
            );
        }
        Err(error) => from_cards_error_line("full", error),
    }
    match Deck::from_cards(&[]) {
        Ok(d) => println!(
            "from_cards|case=empty|result=ok|len={}|indices={}",
            d.len(),
            indices(d.cards())
        ),
        Err(error) => from_cards_error_line("empty", error),
    }

    let mut remove_standard = Deck::standard();
    let seven_diamonds = card(18);
    let removed = remove_standard.remove(seven_diamonds);
    println!(
        "remove|deck=standard|card={}|index={}|removed={}|len={}|contains={}|indices={}",
        seven_diamonds,
        seven_diamonds.index(),
        bstr(removed),
        remove_standard.len(),
        bstr(remove_standard.contains(seven_diamonds)),
        indices(remove_standard.cards())
    );
    let mut small_remove = Deck::from_cards(&[card(0), card(1), card(2)]).expect("small deck");
    let rem_mid = small_remove.remove(card(1));
    println!(
        "remove|deck=small|remove={}|removed={}|len={}|remaining={}",
        card(1),
        bstr(rem_mid),
        small_remove.len(),
        displays(small_remove.cards())
    );
    let mut small_absent = Deck::from_cards(&[card(0), card(1), card(2)]).expect("small deck");
    let rem_absent = small_absent.remove(card(51));
    println!(
        "remove|deck=small_absent|remove={}|removed={}|len={}|remaining={}",
        card(51),
        bstr(rem_absent),
        small_absent.len(),
        displays(small_absent.cards())
    );

    println!("== rng ==");
    let mut rng0 = SplitMix64::new(0);
    let v0: Vec<String> = (0..3)
        .map(|_| format!("{:016x}", rng0.next_u64()))
        .collect();
    println!("rng|seed=0|u64={}", v0.join(","));
    let mut rng42 = SplitMix64::new(42);
    let v42: Vec<String> = (0..3)
        .map(|_| format!("{:016x}", rng42.next_u64()))
        .collect();
    println!("rng|seed=42|u64={}", v42.join(","));
    let mut rng_bounded = SplitMix64::new(0);
    let bounded: Vec<String> = (0..10)
        .map(|_| rng_bounded.next_bounded(6).to_string())
        .collect();
    println!(
        "rng|seed=0|bounded6={}|state={:016x}",
        bounded.join(","),
        rng_bounded.state()
    );

    println!("== shuffle ==");
    shuffle_line("standard", 0, &Deck::standard());
    shuffle_line("standard", 1, &Deck::standard());
    shuffle_line("standard", 42, &Deck::standard());
    shuffle_line("standard", 12345, &Deck::standard());
    shuffle_line("standard", 0xCAFE, &Deck::standard());
    shuffle_line("standard", u64::MAX, &Deck::standard());
    shuffle_line("euchre", 0, &Deck::euchre());
    shuffle_line("euchre", 42, &Deck::euchre());
    shuffle_line("euchre", 0x0123_4567_89AB_CDEF, &Deck::euchre());
    let custom_cards = [card(51), card(0), card(18), card(37), card(21), card(46)];
    let custom = Deck::from_cards(&custom_cards).expect("custom deck");
    shuffle_line("custom6", 7, &custom);
    shuffle_line("custom6", 99, &custom);
    shuffle_line("empty", 7, &Deck::empty());
    shuffle_line(
        "singleton",
        7,
        &Deck::from_cards(&[card(51)]).expect("singleton"),
    );
}
