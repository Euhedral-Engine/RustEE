//! Source pins for reservation, prefix consumption, and the callback dispatch.

use super::read_workspace;
use super::rules::{method_sha, unique_item_body};
use super::tokens::{Token, tokens};

pub(super) fn prefix_fill_source_problems(
    path: &str,
    source: &str,
    tokens: &[Token],
) -> Vec<(usize, String)> {
    let methods: &[(&[Token], &str, &str)] = match path {
        "euhedral-data-structures/src/queues/core.rs" => &[
            (
                tokens,
                "sp_fill",
                "200eab05bccf7c4be78a6c6f7bf42c97d9cbb43a948b3cd10e07f3ec6e39efd7",
            ),
            (
                tokens,
                "mp_fill",
                "6653f643e94d553498651a9ca8aa0ef72e7a786cb4a9e5a38382619e40471917",
            ),
            (
                tokens,
                "mp_reserve",
                "abd07feacde8133c25ff3c9d816a39b97795b0345e9a84702d728c741a3b53dd",
            ),
        ],
        "euhedral-data-structures/src/queues/vec_prefix.rs" => &[(
            tokens,
            "take_batch",
            "f13af1ffb890a6bf7b832608cc8fd6e178af2abbcd11ae79f63047b6bf14b914",
        )],
        "euhedral-data-structures/src/queues/queue/spsc.rs" => &[(
            unique_item_body(
                tokens,
                "impl<T, S: SlotStorage<T>> Producer<T, Single, S> {",
            )
            .unwrap_or(&[]),
            "fill",
            "cb6c4096c7c938d9d788d819951c90ce5b64178204be3cdce6f8b66782de5432",
        )],
        "euhedral-data-structures/src/queues/queue/mpmc.rs" => &[(
            unique_item_body(tokens, "impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {")
                .unwrap_or(&[]),
            "fill",
            "cdcddc5bce099e4738681a1c5ef0ef10c59ef1ab58c80b6fddc5d8ceb3617390",
        )],
        _ => return Vec::new(),
    };
    let lines: Vec<_> = source.lines().collect();
    methods
        .iter()
        .filter_map(|(tokens, method, pin)| {
            if method_sha(&lines, tokens, method, None).as_deref() == Some(*pin) {
                None
            } else {
                Some((
                    1,
                    format!("vector prefix fill: {method} differs from the audited source"),
                ))
            }
        })
        .collect()
}

#[test]
fn queue_fill_uses_the_reserved_prefix_and_publishes_each_item() {
    let (_, _, sources) = read_workspace();
    for (name, original, replacement, method) in [
        (
            "core.rs",
            "self.mp_publish_batch(chunk, tail, &mut drain, count);",
            "self.mp_publish_batch(chunk, 0, &mut drain, count);",
            "mp_fill",
        ),
        (
            "core.rs",
            "let count = mp_fill_count(count);",
            "let count = mp_fill_count(count) + 1;",
            "mp_fill",
        ),
        (
            "core.rs",
            "count: INCREMENT,",
            "count: 2 * INCREMENT,",
            "mp_reserve",
        ),
        (
            "core.rs",
            "\n                    let Some(growing) = self.growing() else {",
            "\n                    let growing = self.growing().unwrap(); if false {",
            "mp_reserve",
        ),
        (
            "core.rs",
            "if growing.core().tail.mp_freeze(tail).is_ok() {",
            "if !self.config.is_bounded() { return Reservation::Full; } if growing.core().tail.mp_freeze(tail).is_ok() {",
            "mp_reserve",
        ),
        (
            "core.rs",
            ".mp_try_claim::<SINGLE>(tail, limit, chunk, wanted)",
            ".mp_try_claim::<SINGLE>(tail, limit, chunk, INCREMENT)",
            "mp_reserve",
        ),
        (
            "core.rs",
            "let Some((tail, epoch, chunk)) = self.mp_sample() else {",
            "let _ = self.shared.pool.pop(); let Some((tail, epoch, chunk)) = self.mp_sample() else {",
            "mp_reserve",
        ),
        (
            "vec_prefix.rs",
            "state = publish(index, item, state);",
            "state = publish(0usize, item, state);",
            "take_batch",
        ),
        (
            "vec_prefix.rs",
            "state = publish(index, item, state);",
            "if index != 1 { state = publish(index, item, state); }",
            "take_batch",
        ),
        (
            "queue/spsc.rs",
            "unsafe { self.core.sp_fill(items) }",
            "unsafe { self.core.mp_fill(items) }",
            "fill",
        ),
        (
            "queue/mpmc.rs",
            "unsafe { self.core.mp_fill(items) }",
            "unsafe { self.core.sp_fill(items) }",
            "fill",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{name}");
        let source = sources.iter().find(|source| source.path == path).unwrap();
        assert!(prefix_fill_source_problems(&path, &source.text, &tokens(&source.text)).is_empty());
        assert_eq!(source.text.matches(original).count(), 1);
        let mutant = source.text.replacen(original, replacement, 1);
        let problems = prefix_fill_source_problems(&path, &mutant, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{path}: {problems:?}");
        assert!(problems[0].1.contains(method), "{path}: {problems:?}");
    }
}

#[test]
fn the_shared_and_local_reservations_issue_one_strong_tail_update() {
    use super::rules::cleanup_effect_problems;
    use super::workspace::workspace;
    use std::fs;

    let dir = "euhedral-data-structures/src/queues/sp_access";
    let path = format!("{dir}/native.rs");
    let source = fs::read_to_string(workspace().join(&path)).unwrap();
    let update = "($word).0.compare_exchange($current, $next, Ordering::AcqRel, Ordering::Relaxed, Tracked($view), Tracked($point))";
    assert_eq!(source.matches(update).count(), 1);
    assert!(cleanup_effect_problems(&path, &tokens(&source)).is_empty());
    for alternative in [
        "($word).0.load(Ordering::Acquire, Tracked($view), Tracked($point))".to_owned(),
        update.replace("AcqRel", "Relaxed"),
        update.replace("compare_exchange", "compare_exchange_weak"),
        update.replace("$next", "$current"),
        format!("{update}; {update}"),
    ] {
        let changed = source.replace(update, &alternative);
        assert!(
            cleanup_effect_problems(&path, &tokens(&changed))
                .iter()
                .any(|(_, message)| message.contains("claim_tail_word"))
        );
    }
    for file in ["multi_producer", "shared_claim"] {
        let path = format!("{dir}/native/{file}.rs");
        let source = fs::read_to_string(workspace().join(&path)).unwrap();
        assert!(cleanup_effect_problems(&path, &tokens(&source)).is_empty());
        for changed in [
            source.replace("claim_tail_word!", "other!"),
            source.replace(
                "claim_tail_word!",
                "other.compare_exchange(); claim_tail_word!",
            ),
            format!("macro_rules! claim_tail_word {{ () => {{}} }} {source}"),
        ] {
            assert!(
                cleanup_effect_problems(&path, &tokens(&changed))
                    .iter()
                    .any(|(_, message)| message.contains("claim_tail_word"))
            );
        }
    }
}

#[test]
fn an_ordinary_reservation_uses_its_own_three_reads_and_the_shared_claim() {
    use super::rules::cleanup_effect_problems;
    use super::workspace::workspace;
    use std::fs;

    for (name, method, from, to) in [
        (
            "sp_access/native/shared_sample",
            "mp_read_tail",
            "Ordering::Acquire, Tracked(&mut *view), Tracked(&cursor.0)",
            "Ordering::Relaxed, Tracked(&mut *view), Tracked(&cursor.0)",
        ),
        (
            "sp_access/native/shared_sample",
            "mp_read_epoch",
            "Tracked(&words.0)",
            "Tracked(&cursor.0)",
        ),
        (
            "core/storage/mp_batch",
            "publish_next",
            "tail.wrapping_add(distance)",
            "tail",
        ),
        (
            "core/storage/mp_batch",
            "publish_next",
            "let distance = (index as i64) << SHIFT;",
            "let distance = index as i64;",
        ),
        (
            "core/storage/mp_batch",
            "mp_publish_batch",
            "self.publish_next(chunk, tail, index, item, state)",
            "state",
        ),
        (
            "core/storage/mp_batch",
            "mp_publish_batch",
            "drain.take_batch(count, start, publish)",
            "start",
        ),
        (
            "core/storage/mp_publish",
            "mp_publish_offer",
            "self.mp_publish(chunk, tail, item);",
            "",
        ),
        (
            "core/storage/mp_batch",
            "publish_next",
            "tail.wrapping_add(distance)",
            "tail",
        ),
        (
            "core/storage/mp_batch",
            "publish_next",
            "let distance = (index as i64) << SHIFT;",
            "let distance = index as i64;",
        ),
        (
            "core/storage/mp_batch",
            "mp_publish_batch",
            "self.publish_next(chunk, tail, index, item, state)",
            "state",
        ),
        (
            "core/storage/mp_batch",
            "mp_publish_batch",
            "drain.take_batch(count, start, publish)",
            "start",
        ),
        (
            "core/storage/mp_publish",
            "mp_publish",
            "S::publish_reserved(self, chunk, position, item,",
            "S::publish_reserved(self, chunk, position.wrapping_add(4), item,",
        ),
        (
            "core/storage/mp_sample",
            "mp_read_chunk",
            "pointer = loaded;",
            "other.load(); pointer = loaded;",
        ),
        (
            "core/storage/mp_sample",
            "mp_sample",
            "if tail & RESIZING != 0",
            "if false",
        ),
        (
            "core/storage/mp_sample",
            "mp_try_claim",
            ".mp_claim_shared::<T, S, SINGLE>",
            ".mp_claim::<SINGLE>",
        ),
        (
            "core/storage/mp_sample",
            "mp_try_claim",
            "Ok(_) => Some((chunk, tail, count))",
            "Ok(_) => Some((chunk, limit, count))",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{name}.rs");
        let source = fs::read_to_string(workspace().join(&path)).unwrap();
        assert!(cleanup_effect_problems(&path, &tokens(&source)).is_empty());
        assert_eq!(source.matches(from).count(), 1);
        let changed = source.replace(from, to);
        assert!(
            cleanup_effect_problems(&path, &tokens(&changed))
                .iter()
                .any(|(_, message)| message.contains(method))
        );
    }
}
