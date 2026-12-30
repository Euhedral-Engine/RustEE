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
        "euhedral-data-structures/src/queues/core/assembly/mp_reserve.rs" => &[
            (
                tokens,
                "mp_fill",
                "968a5d15faaf5377421c26a30fa2fb7a81ab78bc7c9b2c1962609c4e33cd2a2c",
            ),
            (
                tokens,
                "mp_reserve",
                "13a5b3d4062282df272fec938c3fc331129508f63353821d8c60f36c7ffe28cf",
            ),
        ],
        "euhedral-data-structures/src/queues/vec_prefix.rs" => &[(
            tokens,
            "take_batch",
            "f13af1ffb890a6bf7b832608cc8fd6e178af2abbcd11ae79f63047b6bf14b914",
        )],
        "euhedral-data-structures/src/queues/partitioned/producers.rs" => &[(
            tokens,
            "offer_counted",
            "d84ebc3ac2ccee9a6a3268fb619c485fced96842466a16716fa6806bc91c7f30",
        )],
        "euhedral-data-structures/src/queues/queue/role_types/multi_producer.rs" => &[
            (
                tokens,
                "offer_guarded",
                "1c0c98adb11a8c013195e5f9dce143cd7156a28a0b1e7978bf26359e0f33bdd8",
            ),
            (
                unique_item_body(
                    tokens,
                    "#[verus_verify] impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {",
                )
                .unwrap_or(&[]),
                "fill",
                "1886b172b74c78f43a43bd57fda5518161cae17f9fef0326a3f2bdd0c0a78277",
            ),
        ],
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
            "partitioned/producers.rs",
            "};\n                    unsigned_multiply_high(seed, self.producers.len() as u64) as usize",
            "};\n                    0usize",
            "offer_counted",
        ),
        (
            "partitioned/producers.rs",
            "held != 1",
            "held == 0",
            "offer_counted",
        ),
        (
            "partitioned/producers.rs",
            "guard.leave_now();",
            "guard.keep();",
            "offer_counted",
        ),
        (
            "queue/role_types/multi_producer.rs",
            "guard.keep();",
            "guard.leave_now();",
            "offer_guarded",
        ),
        (
            "queue/role_types/multi_producer.rs",
            "let reservation = unsafe {",
            "guard.keep(); let reservation = unsafe {",
            "offer_guarded",
        ),
        (
            "queue/role_types/multi_producer.rs",
            "self.core.mp_publish_offer(chunk, tail, item)",
            "self.core.mp_publish_offer(chunk, 0, item)",
            "offer_guarded",
        ),
        (
            "core/assembly/mp_reserve.rs",
            "self.mp_publish_batch(chunk, tail, &mut drain, count);",
            "self.mp_publish_batch(chunk, 0, &mut drain, count);",
            "mp_fill",
        ),
        (
            "core/assembly/mp_reserve.rs",
            "crate::queues::queue_utils::mp_fill_count(count)",
            "crate::queues::queue_utils::mp_fill_count(count) + 1",
            "mp_fill",
        ),
        (
            "core/assembly/mp_reserve.rs",
            "count: INCREMENT,",
            "count: 2 * INCREMENT,",
            "mp_reserve",
        ),
        (
            "core/assembly/mp_reserve.rs",
            "chunk: next_chunk,",
            "chunk: core::ptr::null_mut(),",
            "mp_reserve",
        ),
        (
            "core/assembly/mp_reserve.rs",
            "self.mp_try_claim_branch::<SINGLE>(tail, limit, chunk, wanted)",
            "self.mp_try_claim_branch::<SINGLE>(tail, limit, chunk, INCREMENT)",
            "mp_reserve",
        ),
        (
            "core/assembly/mp_reserve.rs",
            "self.mp_sample()",
            "{ let _ = self.shared.pool.pop(); self.mp_sample() }",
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
            "queue/role_types/multi_producer.rs",
            "self.core.mp_fill(items)",
            "self.core.sp_fill(items)",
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
    use super::workspace::{read_source, workspace};

    let dir = "euhedral-data-structures/src/queues/sp_access";
    let path = format!("{dir}/native.rs");
    let source = read_source(&workspace().join(&path));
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
        let source = read_source(&workspace().join(&path));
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
    use super::workspace::{read_source, workspace};

    for (name, method, from, to) in [
        (
            "sp_access/native/shared_sample",
            "mp_read_tail",
            "Ordering::Acquire, Tracked(&mut *view), Tracked(&state.tail)",
            "Ordering::Relaxed, Tracked(&mut *view), Tracked(&state.tail)",
        ),
        (
            "sp_access/native/shared_sample",
            "mp_read_epoch",
            "Tracked(&state.epoch)",
            "Tracked(&state.tail)",
        ),
        (
            "sp_access/native/shared_sample",
            "mp_read_head",
            "Tracked(&state.head.0)",
            "Tracked(&state.tail)",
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
        let source = read_source(&workspace().join(&path));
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
