//! Check native queue dispatch and audit the cleanup paths.

use super::rules::{
    method_sha, required_effects, unconditional_item_start, unconditional_private_module,
    unique_item_body,
};
use super::tokens::tokens;
use super::workspace::Source;

const QUEUE: &str = "euhedral-core/src/ingest/queue.rs";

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
                "take_demand",
                "demand::adjust::<false>(&self.demand, delivered)",
            ),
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
                "self.clear_requested.store(true, Ordering::SeqCst); let panicked = self.apply_clear(); self.drain_requests(); if let Some(panic) = panicked { panic::resume_unwind(panic); }",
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
        "063d12ecb3e771aa5e2d80968e3d0c61c5f2358af629d7c15953ff3b7e283295",
    ),
    (
        "impl QueueSource {",
        "publish",
        "c4eb3454a103ee9e5eaaba1081b5d1ba5790c8454928142bc99baeb8c044075d",
    ),
    (
        "impl QueueSource {",
        "drain_finished",
        "5577a083b390f0ed55bb2012f7bfe625f98dc60328f55e527887dbc38dc850a1",
    ),
    (
        "impl QueueSource {",
        "discard_queued",
        "c8e4e69955c8b11e7dedcd574760c5f824f33acafae7e4c074f01839fb7e73b4",
    ),
    (
        "impl QueueSource {",
        "drain_catching",
        "0b33a9b1ee171a4bb6b841c0a894ebbf298479a7c03ffd780ac54e3a295fbe6a",
    ),
    (
        "impl QueueSource {",
        "apply_clear",
        "a82508e1baa2ce2567a7aca21db31bcbbd9d988c947ab8e2fdd11826d83c2501",
    ),
    (
        "impl QueueSource {",
        "drain_requests",
        "adf32b42d16f27bf3867f7931f771d1fecf87f068c3e2c1ee0fdb318fa3992c2",
    ),
    (
        "impl QueueSource {",
        "pull_generic",
        "2b080e5875304a8dd3e8b42e88b4b6d2c3ddd9d5d9c469bf926f29b3ff0c371c",
    ),
    (
        "impl QueueSource {",
        "request_direct",
        "eca9a52e846ecfa5f65b30ba87b09127142c74483baffcf9aed0b3dc32f4dc40",
    ),
    (
        "impl Drop for RequestDrainGuard<'_> {",
        "drop",
        "9473bf3930fd794c2095c86fa5c296eb40a941227af56fd24852bab31134be50",
    ),
];

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let mut issues = Vec::new();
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
    for child in ["demand", "transfer"] {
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
        "use transfer::{Destination, deliver, finish_if_empty, publish_counted};",
        "type FrameProducer = transfer::Writer<FrameBox>;",
        "type Consumer = transfer::Reader<FrameBox>;",
    ] {
        if unconditional_item_start(&body, &tokens(declaration)).is_none() {
            issues.push(format!("{QUEUE}: missing {declaration}"));
        }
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
        ("mod transfer;", "#[cfg(test)] mod transfer;"),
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
        ("pushed.add(1);", "pushed.add(2);"),
        ("self.take_demand(delivered);", "self.take_demand(0);"),
        ("transfer::release_drain(self.pushed, consumer);", ""),
        ("transfer::remove_queued(consumer, deliver);", ""),
        ("self.source.finish();", "self.source.close();"),
    ] {
        sources[index].text = original.replacen(before, after, 1);
        assert!(!problems(&sources).is_empty(), "{before}");
    }
}
