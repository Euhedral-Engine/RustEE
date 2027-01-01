//! The public runner may only use the checked admission, submission and outcome protocols.

use super::rules::{
    required_effects, unconditional_item_start, unconditional_module_item,
    unconditional_private_module, unique_item_body, unsafe_impl_count,
};
use super::sha256::sha256;
use super::tokens::tokens;
use super::workspace::Source;

const RUNNER: &str = "euhedral-core/src/ingest/pipeline_runner.rs";
const METHODS: &[(&str, &str)] = &[
    ("clear", "self.outcome.reset();"),
    (
        "finish",
        "let claimed = self.outcome.publish(outcome); debug_assert!(claimed, \"a chain ends once\"); self.home.clone().recycle(self);",
    ),
    ("is_set", "self.outcome.is_set().0"),
    ("take", "self.outcome.take().0"),
    (
        "reusable_slot",
        "while let Some(mut slot) = slots.take() { if let Some(unshared) = Arc::get_mut(&mut slot) { unshared.clear(); return slot; } } Arc::new(OutcomeSlot { outcome: outcome::Slot::new().0, home: slots.recycler(), })",
    ),
    (
        "chain_finished",
        "self.admission.chain_finished(|| self.end());",
    ),
    (
        "end",
        "self.source.close_unfired(); self.cancel_queued(&self.source); self.source.fire_completion();",
    ),
    (
        "kill",
        "let (closed, cancelled, last) = self.admission.cancel( &self.kill_switch, AtomicBool::store, || panic::catch_unwind(AssertUnwindSafe(|| self.source.close_unfired())), &self.cancellation_ready, || { panic::catch_unwind(AssertUnwindSafe(|| { self.source.discard_queued(::core::mem::drop) })) }, ); let finished = panic::catch_unwind(AssertUnwindSafe(|| { if last { self.end(); } })); if let Err(panic) = closed.and(cancelled).and(finished) { panic::resume_unwind(panic); }",
    ),
    (
        "cancel_queued",
        "self.cancellation_ready.discard_if_ready(|| source.discard_queued(::core::mem::drop));",
    ),
    ("drain_finished", "self.cancel_queued(source);"),
    (
        "new",
        "Self::with_partitions(builder, consumer, consume_in_parallel, NonZeroUsize::MIN)",
    ),
    (
        "with_partitions",
        "let source = QueueSource::new(partitions, DEFAULT_CHUNK, Ending::Gracefully); let shared = Arc::new(Shared { source: source.clone(), kill_switch: Arc::new(AtomicBool::new(false)), admission: Admission::new().0, cancellation_ready: Cancellation::new().0, }); let owner: Arc<dyn Owner> = shared.clone(); source.set_owner(Arc::downgrade(&owner)); let sink: Arc<dyn FrameSink> = source; let kill_switch = shared.kill_switch.clone(); let manager = builder.compose(sink, consumer, !consume_in_parallel, kill_switch); let finished = shared.clone(); let completion: Arc<dyn Fn() + Send + Sync> = Arc::new(move || finished.chain_finished()); PipelineRunner { manager, slots: SinglePool::new(), shared, completion, }",
    ),
    ("partitions", "self.shared.source.partitions()"),
    (
        "run",
        "self.start(data, (), |_| None, |source, root| source.offer(root))",
    ),
    (
        "run_seeded",
        "self.start( data, (), |_| None, |source, root| source.offer_seeded(seed, root), )",
    ),
    (
        "run_on",
        "let data = self.check_partition(partition, data)?; self.start( data, (), |_| None, |source, root| source.offer_to(partition, root), ) .map_err(PartitionAdmissionError::AdmissionClosed)",
    ),
    (
        "submit",
        "let outcome = self.slot(); self.start( data, outcome, |slot| Some(Arc::clone(slot)), |source, root| source.offer(root), )",
    ),
    (
        "submit_seeded",
        "let outcome = self.slot(); self.start( data, outcome, |slot| Some(Arc::clone(slot)), |source, root| source.offer_seeded(seed, root), )",
    ),
    (
        "submit_on",
        "let data = self.check_partition(partition, data)?; let outcome = self.slot(); self.start( data, outcome, |slot| Some(Arc::clone(slot)), |source, root| source.offer_to(partition, root), ) .map_err(PartitionAdmissionError::AdmissionClosed)",
    ),
    ("slot", "reusable_slot(&mut self.slots)"),
    (
        "check_partition",
        "let partitions = self.partitions(); submission::partition(partition, partitions, data).map_err(|input| { PartitionAdmissionError::InvalidPartition { partition, partitions, input, } })",
    ),
    (
        "start",
        "submission::start( &self.shared.admission, data, handle, |input, handle| { let mut root = self.manager.get_or_create(input); root.report_to(report(&handle), self.completion.clone()); (root.into_box(), handle) }, |root| offer(&self.shared.source, root), ::core::mem::drop, ) .map_err(AdmissionClosed)",
    ),
    (
        "control",
        "PipelineControl { shared: self.shared.clone(), }",
    ),
    ("size", "self.shared.source.size()"),
    ("demand", "self.shared.source.demand()"),
    ("delegate", "self.shared.source.clone()"),
];

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let mut issues = Vec::new();
    let contents = |path: &str| {
        sources
            .iter()
            .find(|s| s.path == path)
            .map(|s| tokens(&s.text))
            .unwrap_or_default()
    };
    let parent = contents("euhedral-core/src/ingest/mod.rs");
    if !unconditional_private_module(&parent, "pub mod pipeline_runner;")
        || unconditional_item_start(
            &parent,
            &tokens(
                "pub use pipeline_runner::{
            AdmissionClosed, OutcomeSlot, PartitionAdmissionError, PipelineControl, PipelineRunner,
        };",
            ),
        )
        .is_none()
    {
        issues.push("missing pipeline exports".to_owned());
    }
    // The checked cancellation path must invoke the supplied store on this switch before closing.
    let admission = "euhedral-core/src/ingest/pipeline_runner/admission.rs";
    if !sources.iter().any(|s| {
        s.path == admission
            && sha256(s.text.as_bytes())
                == "ced07d786fda865694e079a38e9809879028352242d5c338c14a7f70fa05d50d"
    }) {
        issues.push(format!(
            "{admission}: cancellation differs from its reviewed dispatch"
        ));
    }
    let body = contents(RUNNER);
    for module in ["admission", "submission", "outcome", "cancellation"] {
        let path = format!("euhedral-core/src/ingest/pipeline_runner/{module}.rs");
        if !unconditional_private_module(&body, &format!("mod {module};"))
            || !sources
                .iter()
                .any(|s| s.path == path && s.text.starts_with("// verus: proven\n"))
        {
            issues.push(format!("{RUNNER}: missing live {module}"));
        }
    }
    for source in sources.iter().filter(|s| {
        s.path == RUNNER
            || s.path == "euhedral-core/src/ingest/cell.rs"
            || s.path == "euhedral-core/src/ingest/access.rs"
            || s.path
                .starts_with("euhedral-core/src/ingest/pipeline_runner/")
    }) {
        let slot = source.path.ends_with("/outcome.rs");
        let code = tokens(&source.text);
        if unsafe_impl_count(&code) != usize::from(slot)
            || (slot
                && !unconditional_module_item(
                    &code,
                    "unsafe impl<T: Send> Sync for Slot<T> {",
                    "}",
                ))
        {
            issues.push(format!(
                "{}: invalid pipeline Sync implementation",
                source.path
            ));
        }
    }
    for binding in [
        "use super::cell;",
        "use super::queue::{DEFAULT_CHUNK, Ending, Owner, QueueSource};",
        "use admission::Admission;",
        "use cancellation::Cancellation;",
        "use std::sync::atomic::AtomicBool;",
        "use std::sync::Arc;",
        "use crate::frames::{Chain, FrameBox, Outcome, PipelineBuilder, PipelineFrame};",
    ] {
        if unconditional_item_start(&body, &tokens(binding)).is_none() {
            issues.push(format!("{RUNNER}: missing {binding}"));
        }
    }
    for (line, problem) in required_effects(&body, METHODS, "pipeline adapter") {
        issues.push(format!("{RUNNER}:{line}: {problem}"));
    }
    for (head, methods) in [
        (
            "impl Shared {",
            &[(
                "complete_gracefully",
                "self.admission.graceful(|| self.end());",
            )][..],
        ),
        (
            "impl Owner for Shared {",
            &[("complete", "self.kill();")][..],
        ),
        (
            "impl PipelineControl {",
            &[
                ("complete_gracefully", "self.shared.complete_gracefully();"),
                ("complete", "self.shared.kill();"),
                ("is_complete", "self.shared.source.is_complete()"),
            ][..],
        ),
        (
            "impl<I: Send + 'static, C: Chain<Input = I>> IngestSink for PipelineRunner<I, C> {",
            &[
                ("complete", "self.shared.kill();"),
                ("is_complete", "self.shared.source.is_complete()"),
            ][..],
        ),
        (
            "impl<I: Send + 'static, C: Chain<Input = I>> PipelineRunner<I, C> {",
            &[("complete_gracefully", "self.shared.complete_gracefully();")][..],
        ),
    ] {
        let Some(scope) = unique_item_body(&body, head) else {
            issues.push(format!("{RUNNER}: missing {head}"));
            continue;
        };
        for (line, problem) in required_effects(scope, methods, head) {
            issues.push(format!("{RUNNER}:{line}: {problem}"));
        }
    }
    issues
}

#[test]
fn pipeline_dispatch_preserves_ownership_and_close_order() {
    let (_, _, mut sources) = super::read_workspace();
    let initial = problems(&sources);
    assert!(initial.is_empty(), "{initial:?}");
    for (module, before, after) in [
        (
            "pipeline_runner",
            "mod outcome;",
            "#[cfg(test)] mod outcome;",
        ),
        ("pipeline_runner", "Arc::get_mut", "Arc::make_mut"),
        (
            "pipeline_runner",
            "self.outcome.publish(outcome)",
            "drop(outcome)",
        ),
        ("pipeline_runner", "self.outcome.take().0", "None"),
        ("pipeline_runner", "seed, root", "0, root"),
        (
            "pipeline_runner",
            "offer_to(partition, root)",
            "offer_to(0, root)",
        ),
        ("pipeline_runner", "Some(Arc::clone(slot))", "None"),
        ("pipeline_runner", "if last", "if !last"),
        ("pipeline_runner", "&self.kill_switch,", "&other,"),
        ("pipeline_runner", "AtomicBool::store,", "other::store,"),
        (
            "pipeline_runner/admission",
            "kill(switch, true, Ordering::SeqCst);",
            "kill(switch, true, Ordering::Release);",
        ),
        (
            "pipeline_runner/admission",
            "kill(switch, true, Ordering::SeqCst);",
            "kill(other, true, Ordering::SeqCst);",
        ),
        (
            "pipeline_runner/admission",
            "kill(switch, true, Ordering::SeqCst);",
            "kill(switch, false, Ordering::SeqCst);",
        ),
        ("pipeline_runner/admission", "out.2@ == entry,", ""),
        (
            "pipeline_runner/admission",
            "use euhedral_weak_memory::atomic_weak::std_bool::AtomicBool;",
            "use other::AtomicBool;",
        ),
        (
            "pipeline_runner",
            "let finished = shared.clone();",
            "let finished = Arc::downgrade(&shared);",
        ),
        (
            "pipeline_runner",
            "self.shared.kill()",
            "self.shared.complete_gracefully()",
        ),
        ("pipeline_runner", "discard_if_ready", "skip"),
        (
            "pipeline_runner",
            "self.shared.complete_gracefully()",
            "self.shared.kill()",
        ),
        (
            "pipeline_runner/outcome",
            "unsafe impl<T: Send>",
            "unsafe impl<T>",
        ),
        (
            "cell",
            "use vstd::prelude::*;",
            "unsafe impl Sync for Bad {}",
        ),
    ] {
        let path = format!("euhedral-core/src/ingest/{module}.rs");
        let index = sources.iter().position(|s| s.path == path).unwrap();
        let original = sources[index].text.clone();
        assert!(original.contains(before), "{path}: {before}");
        sources[index].text = original.replacen(before, after, 1);
        assert!(!problems(&sources).is_empty(), "{module}: {before}");
        sources[index].text = original;
    }
}

#[test]
fn pipeline_retry_and_balance_are_scoped_to_admission() {
    use super::{check_retry, names};

    let path = "euhedral-core/src/ingest/pipeline_runner/admission.rs";
    let retry = "impl Admission { #[verifier::exec_allows_no_decreases_clause] pub(super) fn try_enter() {} }";
    assert!(check_retry(path, retry).is_empty());
    for other in [
        retry.replace("try_enter", "finish"),
        retry.replace("Admission", "Another"),
    ] {
        assert!(names(&check_retry(path, &other), "unchecked code"));
    }
    assert!(names(&check_retry(RUNNER, retry), "unchecked code"));
    for import in [
        "use vstd::resource::algebra::Resource;",
        "use vstd::resource::algebra::ResourceAlgebra;",
    ] {
        assert!(check_retry(path, import).is_empty());
        assert!(names(&check_retry(RUNNER, import), "vstd name"));
    }
}

#[test]
fn pipeline_disposal_rejects_an_alias_that_forgets_the_frame() {
    let (_, _, mut sources) = super::read_workspace();
    assert!(problems(&sources).is_empty());
    let runner = sources.iter_mut().find(|s| s.path == RUNNER).unwrap();
    runner.text = format!(
        "use std::mem::forget as drop;\n{}",
        runner.text.replace("::core::mem::drop", "drop")
    );
    let issues = problems(&sources);
    for method in ["start", "kill", "cancel_queued"] {
        let target = format!("pipeline adapter: {method} ");
        assert!(
            issues.iter().any(|issue| issue.contains(&target)),
            "{method}: {issues:?}"
        );
    }
}
