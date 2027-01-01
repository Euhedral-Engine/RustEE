//! Check native queue dispatch and audit the cleanup paths.

use super::rules::{
    method_sha, required_effects, unconditional_item_start, unconditional_private_module,
    unique_item_body, unique_item_start,
};
use super::tokens::{Token, tokens};
use super::workspace::Source;

const SLOT: &str = "euhedral-core/src/generics/downstream_slot.rs";
const QUEUE: &str = "euhedral-core/src/ingest/queue.rs";

const OFFER: &str = "euhedral-core/src/ingest/verus/queue.rs";

pub(super) fn allows_offer_prophecy(path: &str, body: &[Token], start: usize) -> bool {
    if path != OFFER {
        return false;
    }
    let prefix = tokens(
        "verus! {
        type Receipt<T> = (Ghost<usize>, Tracked<Option<Published<T>>>, Tracked<Settlement>);",
    );
    let declaration = tokens(
        "#[verifier::prophetic]
        pub(super) open spec fn offered<T: CompactPointer>(
            before_offer: impl FnOnce(), count: &ClosableCount, writer: &Writer<T>,
            destination: Destination, frame: T, result: Result<(), T>,
        ) -> bool {",
    );
    unconditional_item_start(body, &prefix).is_some_and(|at| start == at + prefix.len())
        && unique_item_start(body, &declaration) == Some(start)
}

type Dispatch = (&'static str, &'static [(&'static str, &'static str)]);

const DISPATCH: &[Dispatch] = &[
    (
        "impl QueueSource {",
        &[
            (
                "set_owner",
                r#"assert!( self.owner.set(owner).is_ok(), "the queue already has an owner" );"#,
            ),
            ("owner", "self.owner.get().and_then(Weak::upgrade)"),
            ("partitions", "self.queue.partitions()"),
            ("offer", "self.publish(frame, Destination::Random)"),
            (
                "offer_seeded",
                "self.publish(frame, Destination::Seed(seed))",
            ),
            (
                "offer_to",
                "if partition >= self.partitions() { return Err(frame); } self.publish(frame, Destination::Partition(partition))",
            ),
            ("size", "self.queue.size_long()"),
            (
                "demand",
                "demand::outstanding(&self.demand, self.downstream.is_complete())",
            ),
            ("add_demand", "demand::adjust::<true>(&self.demand, demand)"),
            (
                "close",
                "self.close_unfired(); self.downstream.fire_completion();",
            ),
            (
                "close_unfired",
                "transfer::close_publication(&self.entries, &self.demand, || self.downstream.complete());",
            ),
            ("fire_completion", "self.downstream.fire_completion();"),
            (
                "complete_owner",
                "transfer::complete_owner(self.owner(), |owner| owner.complete(self), || self.close());",
            ),
            ("finish", "self.finish.store(true, Ordering::Release);"),
            (
                "end_if_drained",
                "finish_if_empty( &self.entries, self.finish.load(Ordering::Acquire), self.ending, delivered, )",
            ),
            ("try_hold", "self.consumer.try_claim()"),
            (
                "clear",
                "let panicked = self.apply_clear(true); self.drain_requests(false); if let Some(panic) = panicked { panic::resume_unwind(panic); }",
            ),
        ],
    ),
    (
        "impl Drop for PullDrainGuard<'_> {",
        &[(
            "drop",
            "if let Some(queue) = self.queue.take() { transfer::release_drain(self.removed, queue); let _ = panic::catch_unwind(AssertUnwindSafe(|| self.source.drain_finished())); }",
        )],
    ),
    (
        "impl Drop for QueueSource {",
        &[(
            "drop",
            "transfer::remove_queued(self.consumer.get_mut(), drop);",
        )],
    ),
    (
        "impl LatticeSource for QueueSource {",
        &[
            (
                "add_downstream",
                "self.downstream.attach(self.clone(), downstream);",
            ),
            (
                "pull",
                "self.pull_generic( &mut |frame| consumer(frame), &mut |frame| stop(frame), demand, )",
            ),
            ("request", "self.request_direct(demand);"),
            ("complete", "self.complete_owner();"),
            ("is_complete", "self.downstream.is_complete()"),
            ("on_complete", "self.downstream.on_complete(callback)"),
            (
                "fast_source_erased",
                "self.this .upgrade() .map(|source| Box::new(source) as Box<dyn Any>)",
            ),
        ],
    ),
    (
        "impl FrameSink for QueueSource {",
        &[("offer", "QueueSource::offer(self, frame)")],
    ),
    (
        "impl Default for QueueIngestSink {",
        &[("default", "Self::new()")],
    ),
    (
        "impl QueueIngestSink {",
        &[
            ("new", "Self::with_partitions(NonZeroUsize::MIN)"),
            (
                "with_partitions",
                "Self { source: QueueSource::new(partitions, DEFAULT_CHUNK, Ending::Gracefully), }",
            ),
            ("partitions", "self.source.partitions()"),
            ("offer", "self.source.offer(frame)"),
            ("offer_seeded", "self.source.offer_seeded(seed, frame)"),
            ("offer_to", "self.source.offer_to(partition, frame)"),
            ("clear", "self.source.clear();"),
            ("size", "self.source.size()"),
            ("demand", "self.source.demand()"),
            ("complete_gracefully", "self.source.finish();"),
        ],
    ),
    (
        "impl IngestSink for QueueIngestSink {",
        &[
            ("delegate", "self.source.clone()"),
            (
                "complete",
                "let _cold = HotScope::leave(); self.source.close();",
            ),
            ("is_complete", "self.source.is_complete()"),
        ],
    ),
];

// The drain loops include panic cleanup and test hooks. Audit each complete method.
const AUDITED: &[(&str, &str, &str)] = &[
    (
        "impl QueueSource {",
        "new",
        "229e182bdc5f382f6718f53885e0075abe1992e55e0e9cdbff36f20a5f9df151",
    ),
    (
        "impl QueueSource {",
        "publish",
        "cbfe54080060b19aed0c8f33ec2b53f2dcc81a968de4fd0f76467f5556b32e46",
    ),
    (
        "impl QueueSource {",
        "drain_finished",
        "263c620e6b3058c6165942de4acd10a54376ab58cbaa6496f13411b1fe2e478f",
    ),
    (
        "impl QueueSource {",
        "discard_queued",
        "dd7ebaa0c275482b0ccdf692ce954a457870fe1fef313219c8a1e1ecfc291a21",
    ),
    (
        "impl QueueSource {",
        "drain_catching",
        "830391b6e3b1db346900570e0d6207e688c1af6e929fce0d072de6051fb847ac",
    ),
    (
        "impl QueueSource {",
        "apply_clear",
        "7173faec8639b2ed1d329db0cfdbf212d9355e0640388064778b857b4e4ffa3d",
    ),
    (
        "impl QueueSource {",
        "drain_requests",
        "61cdc728bb48b24c8ce238b0706d7eb4263bed93ad19486b38e78feb98a0b651",
    ),
    (
        "impl QueueSource {",
        "pull_generic",
        "1da49340592cf03155cb073d7364ea1148bccde9b026ff4ab43a2f03a6ef016a",
    ),
    (
        "impl QueueSource {",
        "request_direct",
        "b4b2a9e31588a36f40398cf7e53c023c473f956877c428e4487be6629c5a3ede",
    ),
    (
        "impl Drop for RequestDrainGuard<'_, '_> {",
        "drop",
        "0ba683e3827f232d61718aa1d59b943d67165d3d34073fbac0eef4cb5470c129",
    ),
];

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let mut issues = Vec::new();
    let Some(slot) = sources.iter().find(|source| source.path == SLOT) else {
        return vec![format!("missing {SLOT}")];
    };
    let downstream = tokens(&slot.text);
    let hook = tokens("use euhedral_data_structures::sync::{Callback, CompletionHook};");
    if unconditional_item_start(&downstream, &hook).is_none() {
        issues.push(format!("{SLOT}: missing completion hook"));
    }
    let implementation = unique_item_body(&downstream, "impl DownstreamSlot {").unwrap_or_default();
    let completion = [
        ("on_complete", "self.hook.register(callback)"),
        (
            "fire_completion",
            "contain_completion_panic(|| {
            self.hook.fire();
        });",
        ),
        ("is_complete", "self.publication.is_complete()"),
        (
            "complete",
            "let Some(notify) = self.publication.finish() else {
            return false;
        };
        if notify {
            if let Some(receiver) = unsafe { (*self.receiver.get()).as_ref() } {
                contain_completion_panic(|| receiver.on_complete());
            }
        }
        true",
        ),
    ];
    for (_, problem) in required_effects(implementation, &completion, "queue completion") {
        issues.push(format!("{SLOT}: {problem}"));
    }
    if !sources.iter().any(|source| {
        source.path == "euhedral-core/src/ingest/mod.rs"
            && unconditional_private_module(&tokens(&source.text), "pub mod queue;")
    }) {
        issues.push("missing queue adapter".to_owned());
    }
    let Some(source) = sources.iter().find(|source| source.path == QUEUE) else {
        return vec![format!("missing {QUEUE}")];
    };
    let body = tokens(&source.text);
    for child in ["demand", "transfer", "signal"] {
        let path = format!("euhedral-core/src/ingest/queue/{child}.rs");
        if !unconditional_private_module(&body, &format!("mod {child};"))
            || !sources
                .iter()
                .any(|source| source.path == path && source.text.starts_with("// verus: proven\n"))
        {
            issues.push(format!("{QUEUE}: missing live checked module {child}"));
        }
    }
    for declaration in [
        "use crate::frames::FrameBox;",
        "use crate::generics::{AbstractExecutor, DownstreamSlot, FastReceiverKind, FrameSink, LatticeReceiver, LatticeSource,};",
        "use signal::DrainSignal;",
        "use transfer::{Destination, deliver, finish_if_empty, publish_counted};",
        "type FrameProducer = transfer::Writer<FrameBox>;",
        "type Consumer = transfer::Reader<FrameBox>;",
    ] {
        if unconditional_item_start(&body, &tokens(declaration)).is_none() {
            issues.push(format!("{QUEUE}: missing {declaration}"));
        }
    }
    let fields = unique_item_body(&body, "pub(crate) struct QueueSource {").unwrap_or_default();
    let chain = tokens("published_after_close: DrainSignal<true>,");
    if unique_item_start(fields, &chain).is_none() {
        issues.push(format!("{QUEUE}: missing chained publication signal"));
    }
    for (head, methods) in DISPATCH {
        let implementation = unique_item_body(&body, head).unwrap_or_default();
        for (_, problem) in required_effects(implementation, methods, head) {
            issues.push(format!("{QUEUE}: {problem}"));
        }
    }
    let lines: Vec<_> = source.text.lines().collect();
    for (head, name, digest) in AUDITED {
        let implementation = unique_item_body(&body, head).unwrap_or_default();
        if method_sha(&lines, implementation, name, None).as_deref() != Some(*digest) {
            issues.push(format!(
                "{QUEUE}: {head} {name} differs from its audited implementation"
            ));
        }
    }
    issues
}

#[test]
fn queue_adapters_keep_the_checked_arguments_and_cleanup() {
    let (_, _, mut sources) = super::read_workspace();
    let initial = problems(&sources);
    assert!(initial.is_empty(), "{initial:?}");
    let index = sources.iter().position(|s| s.path == QUEUE).unwrap();
    let original = sources[index].text.clone();
    for (before, after) in [
        (
            "published_after_close: DrainSignal<true>,",
            "published_after_close: DrainSignal,",
        ),
        ("mod transfer;", "#[cfg(test)] mod transfer;"),
        ("use crate::generics::{", "use crate::alternate::{"),
        ("|frame| executor.run(frame)", "|frame| drop(frame)"),
        ("transfer::Writer<FrameBox>", "OtherWriter"),
        ("Destination::Seed(seed)", "Destination::Random"),
        ("partition >= self.partitions()", "false"),
        ("self.source.offer(frame)", "Ok(())"),
        ("owner.drain_finished(self);", "return;"),
        ("demand::adjust::<true>", "demand::adjust::<false>"),
        (
            "transfer::stop_before_handoff(frame, self.downstream.is_complete(), &mut *stop)",
            "stop(frame)",
        ),
        ("queue,\n                            &pushed,", "queue,"),
        ("&removed,\n            consumer,", "consumer,"),
        ("demand::settle(&self.demand, &pushed);", ""),
        (
            "request_pending.exchange(false)",
            "request_pending.exchange(true)",
        ),
        ("self.drain_requests(true)", "self.drain_requests(false)"),
        (
            "self.clear_requested.exchange(false)",
            "self.clear_requested.exchange(true)",
        ),
        (
            "published_after_close.exchange(true)",
            "published_after_close.exchange(false)",
        ),
        ("demand::settle(&self.source.demand, self.pushed);", ""),
        (
            "transfer::remove_counted(consumer, &removed, deliver, limit);",
            "",
        ),
        ("removed.leave_now();", ""),
        ("self.source.finish();", "self.source.close();"),
    ] {
        sources[index].text = original.replacen(before, after, 1);
        assert!(!problems(&sources).is_empty(), "{before}");
    }
}

#[test]
fn queue_completion_keeps_registration_and_receiver_notification_separate() {
    let (_, _, mut sources) = super::read_workspace();
    let initial = problems(&sources);
    assert!(initial.is_empty(), "{initial:?}");
    let index = sources.iter().position(|s| s.path == SLOT).unwrap();
    let original = sources[index].text.clone();
    for (before, after) in [
        ("self.hook.register(callback)", "Ok(())"),
        ("self.hook.fire();", ""),
        ("self.publication.is_complete()", "false"),
        ("self.publication.finish()", "Some(true)"),
        ("if notify {", "if true {"),
        ("contain_completion_panic(|| receiver.on_complete());", ""),
    ] {
        sources[index].text = original.replace(before, after);
        assert!(!problems(&sources).is_empty(), "{before}");
    }
}

#[test]
fn signal_history_resources_are_confined_to_signal_proofs() {
    let signal = "euhedral-core/src/ingest/queue/signal.rs";
    let history = "euhedral-core/src/ingest/queue/verus/history.rs";
    let transfer = "euhedral-core/src/ingest/queue/transfer.rs";
    for (name, permitted) in [
        ("algebra::Resource", &[signal][..]),
        ("algebra::ResourceAlgebra", &[signal, history][..]),
        ("exclusive::ExclusiveRA", &[signal, history][..]),
        ("algebra::Resource::assume_new", &[][..]),
        ("exclusive::*", &[][..]),
    ] {
        let import = tokens(&format!("use vstd::resource::{name};"));
        for path in [signal, history, transfer] {
            let problems =
                super::rules::proven_problems(path, &import, path == history, true, None);
            assert_eq!(
                problems.is_empty(),
                permitted.contains(&path),
                "{path}: {name}"
            );
        }
    }
}

#[test]
fn only_the_counted_offer_witness_can_observe_future_budgets() {
    let text = super::workspace::read_source(&super::workspace::workspace().join(OFFER));
    let rejected = |path: &str, text: &str| {
        super::rules::proven_problems(path, &tokens(text), true, true, None)
            .iter()
            .any(|(_, issue)| issue.contains("prophetic"))
    };
    assert!(!rejected(OFFER, &text));
    assert!(rejected(QUEUE, &text));
    for (before, after) in [
        ("spec fn offered", "spec fn alternate"),
        ("before_offer: impl FnOnce()", "before_offer: impl Fn()"),
        (
            "#[verifier::prophetic]",
            "#[cfg(test)] #[verifier::prophetic]",
        ),
        (
            "pub(super) proof fn settlement",
            "#[verifier::prophetic] pub(super) proof fn settlement",
        ),
    ] {
        assert!(
            rejected(OFFER, &text.replacen(before, after, 1)),
            "{before}"
        );
    }
}
