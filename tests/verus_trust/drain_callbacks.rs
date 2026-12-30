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
        "core/assembly/single_consumer.rs",
        6,
        "ef8165d8801753ce1dd44e7beb66b400c07aa8458b895a2c4d9a4a7b18fa8a0b",
    ),
    (
        "queue/spsc.rs",
        6,
        "fb0b351e896b49589ead124ab5f7e3981f2e80ee1a99c468e29e06d895251992",
    ),
    (
        "queue/mpmc.rs",
        5,
        "a99b94e0a2fa185199e20488da1d9567a02d7749942c88839f97aae2c1d98128",
    ),
    (
        "partitioned/targeted.rs",
        4,
        "755ec287029498498a9c8467539842455e10839f877739d95bca8519f56a6374",
    ),
    (
        "partitioned/trusted.rs",
        4,
        "5d3703d998ecac497287b6112c19d2f55a8f72c46796c5afa0f6d6cc3c3fab26",
    ),
    (
        "partitioned/drains.rs",
        10,
        "025c0da1b70f74a2dc7c04aa355dde725fd6e2fe9d82a206a874c4039111b0d4",
    ),
    (
        "partition_traversal.rs",
        2,
        "1a8a6e12da89244e8870350f318b81519d1de3e7930b1f5939b098342ece7c84",
    ),
];

#[test]
fn a_queue_drain_calls_the_predicate_once_and_delivers_only_accepted_items() {
    let root = workspace().join("euhedral-data-structures/src/queues");
    for &(file, count, expected) in ROUTES {
        let source = read_source(&root.join(file));
        let (bodies, actual) = fingerprint(&source);
        assert_eq!(bodies, count, "{file}: drain method coverage changed");
        assert_eq!(
            actual, expected,
            "{file}: review invocation count, stop decisions and callback forwarding"
        );
    }
}

#[test]
fn each_drain_route_preserves_its_actual_callback_invocations() {
    let root = workspace().join("euhedral-data-structures/src/queues");
    for (file, original, changed) in [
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
            "self.core.sc_drain(consume, stop, limit)",
            "self.core.sc_drain(consume, stop, 0)",
        ),
        (
            "queue/mpmc.rs",
            "Self::drain_while_batch(",
            "Self::skip_batch(",
        ),
        (
            "partitioned/trusted.rs",
            "consumer.drain_while_mut(consume, predicate, limit)",
            "consumer.drain_while_mut(consume, &mut never_stop, limit)",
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
