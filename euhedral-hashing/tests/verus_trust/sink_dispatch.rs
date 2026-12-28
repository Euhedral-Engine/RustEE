//! A native transfer must use the same destination operation as the verified transfer.

use super::rules::{
    close_of, unconditional_item_start, unconditional_module_item, unique_item_body,
};
use super::tokens::{Token, tokens};
use super::workspace::{read_source, workspace};

const BRIDGE: &str = "euhedral-data-structures/src/queues/queue/sink/trait_def.rs";
const PRODUCER: &str = "euhedral-data-structures/src/queues/queue/role_types/multi_producer.rs";

fn item<'a>(source: &'a [Token], head: &str) -> &'a [Token] {
    let declaration = tokens(head);
    let start = unconditional_item_start(source, &declaration)
        .unwrap_or_else(|| panic!("expected exactly one top-level `{head}`"));
    let open = start + declaration.len() - 1;
    &source[open + 1..close_of(source, open)]
}

// Only the verified adapters need extra statements for proof arguments and receipts.
fn forwards(mut body: &[Token], expected: &str) -> bool {
    let expected = tokens(expected);
    let mut calls = expected.iter();
    while let [first, rest @ ..] = body {
        if let [bang, open, ..] = rest
            && matches!(first.text.as_str(), "proof" | "proof_decl" | "proof_with")
            && bang.text == "!"
            && open.text == "{"
        {
            body = &body[close_of(body, 2) + 1..];
        } else if calls.next().is_some_and(|token| token.text == first.text) {
            body = rest;
        } else {
            return false;
        }
    }
    calls.next().is_none()
}

#[test]
fn built_in_sinks_send_the_item_to_the_verified_operation() {
    let source = tokens(&read_source(&workspace().join(BRIDGE)));
    let ordinary = "#[cfg(not(verus_keep_ghost))]";
    assert!(unconditional_module_item(
        &source,
        &format!("{ordinary} pub trait Sink<T> {{"),
        "fn push(&mut self, item: T) -> Result<(), T>; }"
    ));
    let checked = "#[cfg(verus_keep_ghost)] #[verus_verify]";
    let public = item(
        &source,
        &format!("{checked} pub trait Sink<T>: SinkPush<T> {{"),
    );
    let dispatch = unique_item_body(public, "fn push(&mut self, item: T) -> Result<(), T> {")
        .expect("the checked Sink trait must provide its push operation");
    assert!(forwards(
        dispatch,
        "verus_exec_expr! { self.push_with_view(item, Tracked(view)) } }"
    ));
    assert!(unconditional_module_item(
        &source,
        &format!("{checked} impl<T, K: SinkPush<T>> Sink<T> for K {{"),
        "}"
    ));

    let generic = "<T, S: SlotStorage<T>>";
    for (params, sink, native, verified) in [
        (
            "<T>",
            "Vec<T>",
            "push_vec(self, item)",
            "push_vec(self, item)",
        ),
        (
            "<T>",
            "VecDeque<T>",
            "push_vec_deque(self, item)",
            "push_vec_deque(self, item)",
        ),
        (
            "<T>",
            "PlainQueue<T>",
            "self.offer(item)",
            "self.offer(item)",
        ),
        (
            generic,
            "Producer<T, Single, S>",
            "self.offer(item)",
            "self.offer(item)",
        ),
        (
            generic,
            "Producer<T, Multi, S>",
            "self.offer(item)",
            "self.push_mp_sink(item)",
        ),
    ] {
        let head = format!("{ordinary} impl{params} Sink<T> for {sink} {{");
        let body =
            format!("#[inline] fn push(&mut self, item: T) -> Result<(), T> {{ {native} }} }}");
        assert!(
            unconditional_module_item(&source, &head, &body),
            "native push for {sink}"
        );

        let head = format!("{checked} impl{params} SinkPush<T> for {sink} {{");
        let body = format!(
            "#[inline] fn push_with_view(&mut self, item: T, view: Tracked<&mut ViewSeen>)
            -> Result<(), T> {{ {verified} }}"
        );
        assert!(
            forwards(item(&source, &head), &body),
            "checked push for {sink}"
        );
    }

    // The extra Multi adapter records the result of this same offer in the proof ledger.
    let producer = tokens(&read_source(&workspace().join(PRODUCER)));
    let body = unique_item_body(
        &producer,
        "fn push_mp_sink(&mut self, item: T) -> Result<(), T> {",
    )
    .expect("the multi-producer sink must use the checked adapter");
    assert!(forwards(
        body,
        "let result = { self.offer(item) }; result }"
    ));
}
