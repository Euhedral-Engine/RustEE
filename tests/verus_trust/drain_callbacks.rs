//! The callback contract describes the result of an invocation. A second
//! invocation with the same argument can satisfy that contract as well.
//! Review the actual calls, their control flow and each forwarding route.

use super::rules::close_of;
use super::sha256::sha256;
use super::tokens::{Token, tokens};
use super::workspace::{read_source, workspace};

/// Skip the signature and any braces in a Verus contract. A trait declaration
/// ending in a semicolon has no executable body.
fn body(rest: &[Token]) -> Option<&[Token]> {
    let mut at = 0;
    while let Some(token) = rest.get(at) {
        match token.text.as_str() {
            ";" | "}" | "fn" => return None,
            "(" | "[" => at = close_of(rest, at) + 1,
            "{" => {
                let end = close_of(rest, at);
                let next = rest.get(end + 1).map(|token| token.text.as_str());
                if matches!(
                    next,
                    None | Some(
                        "}" | "#" | "pub" | "impl" | "fn" | "unsafe" | "proof" | "spec" | "const"
                    )
                ) {
                    return rest.get(at..=end);
                }
                at = end + 1;
            }
            _ => at += 1,
        }
    }
    None
}

/// Preserve branch and loop boundaries, arguments, forwarding expressions,
/// and Verus expressions that may contain executable code. Only the explicit
/// proof blocks and proof arguments are erased here.
fn operations(body: &[Token]) -> Vec<&str> {
    let mut kept = Vec::new();
    let mut at = 0;
    while let Some(token) = body.get(at) {
        let next = body.get(at + 1).map(|token| token.text.as_str());
        let block = match (token.text.as_str(), next) {
            ("proof", Some("{")) => Some(at + 1),
            ("proof" | "proof_decl" | "proof_with", Some("!"))
                if body.get(at + 2).is_some_and(|token| token.text == "{") =>
            {
                Some(at + 2)
            }
            _ => None,
        };
        if let Some(open) = block {
            at = close_of(body, open) + 1;
        } else {
            kept.push(token.text.as_str());
            at += 1;
        }
    }
    kept
}

fn routes(source: &[Token]) -> Vec<(&str, Vec<&str>)> {
    source
        .windows(2)
        .enumerate()
        .filter_map(|(index, pair)| {
            let name = pair[1].text.as_str();
            if pair[0].text != "fn"
                || !(name == "drain"
                    || name == "take_partition"
                    || name == "record"
                    || name == "accept"
                    || name.starts_with("drain_")
                    || name.starts_with("sc_drain")
                    || name.starts_with("sc_transfer"))
            {
                return None;
            }
            if index > 0 && matches!(source[index - 1].text.as_str(), "spec" | "proof") {
                return None;
            }
            body(&source[index + 2..]).map(|body| (name, operations(body)))
        })
        .collect()
}

fn fingerprint(source: &str) -> (usize, String) {
    let lexed = tokens(source);
    let calls = routes(&lexed);
    let mut code = String::new();
    for (method, body) in &calls {
        code.push_str(method);
        code.push(' ');
        code.push_str(&body.join(" "));
        code.push('\n');
    }
    (calls.len(), sha256(code.as_bytes()))
}

// Keep each reviewed set of bodies together so that a forwarding change is
// checked even if the final predicate and consumer calls stay unchanged.
const ROUTES: &[(&str, usize, &str)] = &[
    (
        "core/assembly/drain_guard.rs",
        3,
        "c0cb082f180c931f2439e9f006f714feef535d1b931c877d3fec45b55ebc42ed",
    ),
    (
        "core/assembly/single_consumer.rs",
        6,
        "7b6dac423a7c253868c241f6ceff31e08cb9aac44e8c322f9ced48d33fdad216",
    ),
    (
        "queue/spsc.rs",
        6,
        "f5170fd42ade37bbeb7ac492e63bb4d2786341b31d0f68d9faca104be380c52c",
    ),
    (
        "queue/mpmc.rs",
        5,
        "d5c9981f0ef4c17af401e150aee8001e4687e5e35eff201b7e9f920c4a13f58f",
    ),
    (
        "partitioned/targeted.rs",
        4,
        "db70ba0051261965bbe16b411ea8a790d3d04a55c990cc9b7b51a8e947dfcd1a",
    ),
    (
        "partitioned/trusted.rs",
        4,
        "942370683d078022cf3ebde16ad6957cc37b9068298d077e7df6827283c590a5",
    ),
    (
        "partitioned/drains.rs",
        12,
        "a944df3bdcc4b1abc99de0df7cc298885e78434b06652987a5eda846b6432358",
    ),
    (
        "partition_traversal.rs",
        2,
        "46b55701df37d0c384e852d2b3c46abff5c49bbeb7033da59b9dff92e2acb03c",
    ),
];

#[test]
fn a_queue_drain_calls_the_predicate_once_and_delivers_only_accepted_items() {
    let root = workspace().join("euhedral-data-structures/src/queues");
    let mut changed = Vec::new();
    for &(file, count, expected) in ROUTES {
        let source = read_source(&root.join(file));
        let (bodies, actual) = fingerprint(&source);
        if bodies != count || actual != expected {
            changed.push((file, bodies, actual));
        }
    }
    assert!(
        changed.is_empty(),
        "review invocation counts, stop decisions and callback forwarding: {changed:?}"
    );
}

#[test]
fn each_drain_route_preserves_its_actual_callback_invocations() {
    let root = workspace().join("euhedral-data-structures/src/queues");
    let source = read_source(&root.join("core/assembly/single_consumer.rs"));
    let payment = source.find("drain_guard::accept(core, guard,").unwrap();
    let start = source[..payment].rfind("verus_exec_expr!").unwrap();
    let end = source[payment..].find("consume(item);").unwrap() + payment;
    let late = source.replacen(
        &source[start..end + "consume(item);".len()],
        &format!("consume(item); {}", &source[start..end]),
        1,
    );
    assert_ne!(fingerprint(&source), fingerprint(&late));
    for (file, original, changed) in [
        (
            "core/assembly/drain_guard.rs",
            "self.add(1);",
            "self.add(0);",
        ),
        (
            "core/assembly/drain_guard.rs",
            "guard.record(",
            "skip_payment(",
        ),
        (
            "core/assembly/single_consumer.rs",
            "drain_guard::accept(core, guard,",
            "drain_guard::accept(core, &(),",
        ),
        (
            "partitioned/drains.rs",
            "self.drain_with_guard_from_zero(guard,",
            "self.drain_with_guard_from_zero((),",
        ),
        (
            "core/assembly/single_consumer.rs",
            "let stopped = stop(item_ref);",
            "let _ignored = stop(item_ref); let stopped = stop(item_ref);",
        ),
        (
            "core/assembly/single_consumer.rs",
            "let stopped = stop(item_ref);",
            "let stopped = (*stop)(item_ref); let _another = (*stop)(item_ref);",
        ),
        (
            "core/assembly/single_consumer.rs",
            "consume(item);",
            "drop(item);",
        ),
        (
            "core/assembly/single_consumer.rs",
            "if should_stop {",
            "if !should_stop {",
        ),
        (
            "core/assembly/single_consumer.rs",
            "Self::sc_drain_slot_attempt(",
            "Self::skip_slot(",
        ),
        (
            "core/assembly/single_consumer.rs",
            "Self::sc_drain_step(",
            "Self::skip_step(",
        ),
        (
            "core/assembly/single_consumer.rs",
            "let item = pushed.unwrap_err();",
            "let item = pushed.unwrap_err(); inspect(&item);",
        ),
        (
            "core/assembly/single_consumer.rs",
            "inspect(item_ref);",
            "let _ = item_ref;",
        ),
        (
            "core/assembly/single_consumer.rs",
            "Self::sc_transfer_step(",
            "Self::skip_transfer(",
        ),
        (
            "core/assembly/single_consumer.rs",
            "Self::sc_transfer_slot_attempt(",
            "Self::skip_slot(",
        ),
        (
            "queue/spsc.rs",
            "self.core.sc_transfer(sink, &mut inspect, limit)",
            "self.core.sc_transfer(sink, &mut inspect, 0)",
        ),
        (
            "queue/spsc.rs",
            "self.core.sc_drain(guard, consume, stop, limit)",
            "self.core.sc_drain(guard, consume, stop, 0)",
        ),
        (
            "queue/mpmc.rs",
            "Self::drain_while_batch(",
            "Self::skip_batch(",
        ),
        (
            "partitioned/trusted.rs",
            "consumer.drain_while_mut(guard, consume, predicate, limit)",
            "consumer.drain_while_mut(guard, consume, &mut never_stop, limit)",
        ),
        (
            "partitioned/trusted.rs",
            "consumer.drain_while_mut(consume, predicate, limit, has_next_partition)",
            "consumer.drain_while_mut(consume, predicate, limit, false)",
        ),
        (
            "partitioned/targeted.rs",
            "= drain_multi(",
            "= skip_target(",
        ),
        (
            "partitioned/drains.rs",
            "self.drain_selected_from_zero(consume, Some(stop)",
            "self.drain_selected_from_zero(consume, None",
        ),
        (
            "partition_traversal.rs",
            "drain.take_partition(",
            "drain.skip_partition(",
        ),
    ] {
        let source = read_source(&root.join(file));
        let mutated = source.replacen(original, changed, 1);
        assert_ne!(mutated, source, "{file}: missing pattern {original}");
        assert_ne!(
            fingerprint(&mutated),
            fingerprint(&source),
            "{file}: accepted {changed}"
        );
    }
}
