//! Keep native dispatch tied to the exact checked ingest operations.

use super::rules::{
    method_sha, required_effects, unconditional_item_start, unconditional_module_item,
    unconditional_private_module, unique_item_body, unique_item_start, unsafe_impl_count,
};
use super::sha256::sha256;
use super::tokens::{Token, tokens};
use super::workspace::Source;

const OFFER: &str = "euhedral-core/src/ingest/verus/queue.rs";
const CHAIN: &str = "euhedral-core/src/ingest/pipeline_runner/verus/chain.rs";

pub(super) fn allows_handoff_prophecy(path: &str, body: &[Token], start: usize) -> bool {
    let head = tokens("verus! {");
    let Some(root) = unconditional_item_start(body, &head) else {
        return false;
    };
    let Some(items) = unique_item_body(body, "verus! {") else {
        return false;
    };
    let at = |signature: &str| {
        unconditional_item_start(items, &tokens(signature))
            .is_some_and(|index| start == root + head.len() + index)
    };
    match path {
        OFFER => at("#[verifier::prophetic]
        pub(super) open spec fn offered<T: CompactPointer>(
            before_offer: impl FnOnce(), count: &ClosableCount, writer: &Writer<T>,
            destination: Destination, frame: T, result: Result<(), T>, attempt: Attempt<T>,
        ) -> bool {"),
        CHAIN => at("#[verifier::prophetic]
        spec fn frame_step<F, O, R, C>(
            frame: F, stage: usize, stages: usize, cancelled: bool, filtered: bool,
            stopped: O, dropped: O, success: O,
            step: impl FnOnce(F), decide: impl FnOnce(F) -> (F, Movement<O, R, C>),
            abandon: impl FnOnce(F), advance: impl FnOnce(F, Route<R, C>), park: impl FnOnce(F, ()),
            terminal: impl FnOnce(F, O), decision: Transition,
            switch: &PAtomicWeakBool, history: &AtomicPointsTo<bool>, reading: &&mut ViewSeen,
            sampled: (bool, Ghost<Option<SwitchRead>>),
            next: usize, route: impl Fn(usize) -> (bool, Option<R>), ordered: bool, target: Option<R>,
            prior: impl FnOnce() -> Option<R>, default: impl FnOnce() -> R, policy: Option<R>,
            cpu: impl FnOnce() -> Option<C>, origin: Option<C>, id: u64, base: u64, seed: u64,
            mix: impl FnOnce(u64) -> u64, mixed: u64, hash: u64,
        ) -> bool {") || at("#[verifier::prophetic]
        spec fn routed<F, R, C>(
            frame: F, advance: impl FnOnce(F, Route<R, C>), stage: usize, next: usize,
            route: impl Fn(usize) -> (bool, Option<R>), ordered: bool, target: Option<R>,
            default: impl FnOnce() -> R, policy: Option<R>, cpu: impl FnOnce() -> Option<C>, origin: Option<C>,
            id: u64, base: u64, seed: u64, mix: impl FnOnce(u64) -> u64, mixed: u64, hash: u64,
        ) -> bool {"),
        _ => false,
    }
}

type Adapter = (
    &'static str,
    &'static [&'static str],
    &'static [(&'static str, &'static str)],
);

const HOSTS: &[Adapter] = &[
    ("single_use", &["slot"], &[
        ("wrap", "Arc::new_cyclic(|this: &Weak<Self>| Self { slot: Slot::shared(frame), downstream: DownstreamSlot::new(), this: this.clone(), })"),
        ("pull_generic", "self.slot.pull(&mut slot::concurrent(), demand, |frame| self.test_stop(frame, stop), |frame| self.deliver(frame, consumer), self.callbacks(),).0"),
        ("test_stop", r#"let mut guard = StopGuard { source: self, frame: Some(frame), };
            let stopped = stop(guard.frame.as_ref().expect("held until disarmed"));
            (guard.frame.take().expect("held until disarmed"), stopped)"#),
        ("deliver", "let mut guard = CompleteOnUnwind { source: self, armed: true, }; consume(frame); guard.armed = false;"),
        ("callbacks", "(|| { self.downstream.complete(); }, |frame, held| self.dispose(frame, held), || self.downstream.fire_completion(),)"),
        ("finish", "self.slot.complete(&mut slot::concurrent(), held, self.callbacks());"),
        ("dispose", "Slot::dispose(frame, held, |frame| catch_unwind(AssertUnwindSafe(|| drop(frame))),
            |_| self.finish(true), |_| self.downstream.fire_completion(), |dropped| {
            if let Err(payload) = dropped {
                if !panicking() { resume_unwind(payload); }
                if let Err(secondary) = catch_unwind(AssertUnwindSafe(|| drop(payload))) { forget(secondary); }
            } },);"),
        ("request_direct", "self.slot.request(&mut slot::concurrent(), demand, || self.downstream.fast_receiver(), |receiver, frame| self.deliver(frame, |frame| receiver.push(frame)), self.callbacks(),);"),
        ("pull", "self.pull_generic(&mut |frame| consumer(frame), &mut |frame| stop(frame), demand,)"),
        ("fast_source_erased", "self.this.upgrade().map(|source| Box::new(source) as Box<dyn Any>)"),
        ("request", "self.request_direct(demand);"),
        ("complete", "self.finish(false);"),
        ("add_downstream", "self.downstream.attach(self.clone(), downstream);"),
        ("is_complete", "self.slot.is_closed(&slot::concurrent()).0"),
        ("on_complete", "self.downstream.on_complete(callback)"),
    ]),
    ("dead_letter", &["dispatch"], &[
        ("new", "Self { sink, handler: Arc::new(handler), }"),
        ("send", "drop(self.try_send(frame, reason));"),
        ("try_send", r#"dispatch::try_send(frame, reason, FrameBox::is_alive, |frame, reason| self.wrap(frame, reason),
            |wrapper| self.sink.offer(wrapper), |mut wrapper| {
                wrapper.downcast_mut::<DeadLetterFrame>().and_then(|body| body.letter.take()).map(|(frame, _)| frame)
                    .expect("the wrapper made above holds its letter")
            },)"#),
        ("wrap", "let mut header = FrameHeader::with_kill_switch(0, Some(Arc::new(AtomicBool::new(false))));
            header.set_routing_hash(frame.header().routing_hash());
            FrameBox::new(header, DeadLetterFrame { letter: Some((frame, reason)), handler: self.handler.clone(), },)"),
        ("dispose", r#"if let Err(payload) = catch_unwind(AssertUnwindSafe(move || drop(frame))) {
            log::error!("frame Drop panicked during give_up");
            let _ = catch_unwind(AssertUnwindSafe(move || drop(payload)));
        }"#),
        ("give_up", "dispatch::give_up(frame, reason, dead_letters, FrameBox::is_alive, DeadLetterHandle::try_send, dispose,);"),
        ("execute", "dispatch::execute(&mut self.letter, FrameBox::is_alive, |frame, reason| { (self.handler)(frame, reason); }); Ok(())"),
    ]),
    ("array", &["batch"], &[
        ("new", r#"let frames: Vec<_> = frames.into_iter().collect();
            let chunk = batch::chunk(frames.len(), DEFAULT_CHUNK);
            let source = QueueSource::new(NonZeroUsize::MIN, chunk, Ending::Exhausted);
            let (result, _) = batch::publish(frames, |partition, frame| source.offer_to(partition, frame), || source.finish(),);
            if result.is_err() { unreachable!("a new queue takes every frame"); }
            Self { source }"#),
        ("remaining", "self.source.size()"),
        ("complete", "self.source.close();"),
        ("delegate", "self.source.clone()"),
        ("is_complete", "self.source.is_complete()"),
    ]),
];

// Pin whole methods because a callback postcondition cannot count calls or order them.
const SINGLE_USE_DISPATCH: &[(&str, &str)] = &[
    (
        "pull",
        "5363e057f3416c69e935b5b4202170637a51d7b9833fe4abf655cdc275ae7fad",
    ),
    (
        "request",
        "f93d4f33810078c53c160da563b15f059aa6716962d5594a96e074cba35f7994",
    ),
    (
        "dispose",
        "8185e3212952cb34993e45afea49f0ef2d26f315064663a8047b438289d4d1a4",
    ),
    (
        "complete",
        "9c85b0b6d5e0b838dd743780bd4a30154572dab8bf0dd86a8595d05e3ba1c5af",
    ),
    (
        "close",
        "f5b9eb03d90f2b3a09f166b08cf57651db129d0b61f89ba09dc703fa7c88777c",
    ),
    (
        "notify_holder",
        "b662e58310dc5757b47176402a4133539daf7f3c1494f6fbcbee9fe0734e2ff6",
    ),
    (
        "arrive",
        "c91ba2066dc0d678d50eea222b93fe5323b1807d3f221f54d20ae343728fdc37",
    ),
    (
        "restore",
        "ffb8e6abcd68bab903045bdf367651becb3339da65a562f3a829ce607522d3b4",
    ),
];

// Bind the full adapters, including attributes and imports, to the clients' exact witnesses.
const BINDINGS: &[(&str, &str)] = &[
    (
        "src/ingest/mod.rs",
        "6a0c20b2279123b8e2f41e4c5931f4241488fd14e8115965d77797e3287ebef6",
    ),
    (
        "src/ingest/array.rs",
        "a1f3fee626c02b46d83d4150a0ed7b3d0046689a4fbab61d5dfc060f721a5d5c",
    ),
    (
        "src/ingest/dead_letter.rs",
        "77c11ad9a3f197e9d375c27679a98d32b91e459dc27bf3d157329122b3ee4d28",
    ),
    (
        "src/ingest/pipeline_runner.rs",
        "afcc024c0cdfb4fab9ce6001f5c5a46cea2e298525af26b3e23b6d083b38389a",
    ),
    (
        "src/ingest/queue.rs",
        "5079bfe5b918322f9d756631cad82de86a7be299d7690a126e6b6d98b4e6b307",
    ),
    (
        "src/ingest/single_use.rs",
        "aba7fbc42871aa422d2d448d7109d64ec9da22878af7e85b9778ea980536cdc5",
    ),
    (
        "src/ingest/verus/array.rs",
        "d0599414094cbdd4bc529ff28e0050acf706b43178970609fc7ee56882081b18",
    ),
    (
        "src/ingest/verus/dead_letter.rs",
        "836a8d252dae8a2d990ec85410db731e27db8a28a6674451df32fda59d591e4a",
    ),
    (
        "src/ingest/verus/queue.rs",
        "b7b087894ad3f2dc70379134b18a1e39753b515e6e8b33208d079bf97dbc339a",
    ),
    (
        "src/ingest/verus/single_use.rs",
        "3b2d0582bba38df9395234aa3d90820035fa320a8de600932c146a23f2ac7d29",
    ),
    (
        "src/ingest/pipeline_runner/verus/chain.rs",
        "861d95b63ca2ec78ffd595cd0669c6ed71a26357496a9a35cd0acea6d3b3b7d4",
    ),
    (
        "tests/unit/ingest/pipeline_runner/submission.rs",
        "dda7d62685155e225c20c7c7a0b470014bf81f7bb9b296629b17f9436751867a",
    ),
];

fn check_bindings(sources: &[Source], issues: &mut Vec<String>) {
    for (file, digest) in BINDINGS {
        let path = format!("euhedral-core/{file}");
        if !sources
            .iter()
            .any(|source| source.path == path && sha256(source.text.as_bytes()) == *digest)
        {
            issues.push(format!(
                "{path}:1: ingest dispatch or proof differs from its reviewed bindings"
            ));
        }
    }
    for source in sources {
        let Some(file) = source.path.strip_prefix("euhedral-core/") else {
            continue;
        };
        if (file.starts_with("src/ingest/verus/")
            || file.starts_with("src/ingest/pipeline_runner/verus/"))
            && !BINDINGS.iter().any(|(name, _)| file == *name)
        {
            issues.push(format!("{}:1: unbound ingest proof client", source.path));
        }
    }
}

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let mut issues = Vec::new();
    check_bindings(sources, &mut issues);
    for source in sources.iter().filter(|source| {
        source.path == "euhedral-core/src/ingest/single_use.rs"
            || source
                .path
                .starts_with("euhedral-core/src/ingest/single_use/")
    }) {
        let body = tokens(&source.text);
        let slot = source.path == "euhedral-core/src/ingest/single_use/slot.rs";
        if slot {
            let lines: Vec<_> = source.text.lines().collect();
            for &(name, digest) in SINGLE_USE_DISPATCH {
                if method_sha(&lines, &body, name, Some(",")).as_deref() != Some(digest) {
                    issues.push(format!(
                        "{}: {name} differs from audited dispatch",
                        source.path
                    ));
                }
            }
        }
        if unsafe_impl_count(&body) != usize::from(slot)
            || (slot
                && !unconditional_module_item(
                    &body,
                    "unsafe impl<T: Send> Sync for Slot<T> {",
                    "}",
                ))
        {
            issues.push(format!(
                "{}: only Slot<T: Send> may implement Sync unsafely",
                source.path
            ));
        }
    }
    let root = sources
        .iter()
        .find(|source| source.path == "euhedral-core/src/lib.rs")
        .map(|source| tokens(&source.text))
        .unwrap_or_default();
    if unique_item_start(
        &root,
        &tokens("; #[cfg(not(verus_keep_ghost))] pub mod ingest;"),
    )
    .is_none()
    {
        issues.push("missing public core ingest module".to_owned());
    }
    let parent = sources
        .iter()
        .find(|source| source.path == "euhedral-core/src/ingest/mod.rs")
        .map(|source| tokens(&source.text))
        .unwrap_or_default();
    for export in [
        "pub use array::ArrayIngestSink;",
        "pub use dead_letter::{DeadLetterHandle, DeadLetterReason, give_up};",
        "pub use single_use::SingleUseSource;",
    ] {
        if unconditional_item_start(&parent, &tokens(export)).is_none() {
            issues.push(format!("missing ingest export {export}"));
        }
    }
    for (host, children, methods) in HOSTS {
        if !unconditional_private_module(&parent, &format!("pub mod {host};")) {
            issues.push(format!("missing public ingest module {host}"));
        }
        let path = format!("euhedral-core/src/ingest/{host}.rs");
        let Some(source) = sources.iter().find(|source| source.path == path) else {
            issues.push(format!("{path}: missing runtime adapter"));
            continue;
        };
        let body = tokens(&source.text);
        let bindings: &[&str] = match *host {
            "single_use" => &[
                "use slot::Slot;",
                "use std::mem::forget;",
                "use crate::frames::FrameBox;",
                "use crate::generics::{DownstreamSlot, LatticeReceiver, LatticeSource};",
            ],
            "array" => &[
                "use super::queue::{DEFAULT_CHUNK, Ending, QueueSource};",
                "use crate::frames::FrameBox;",
            ],
            "dead_letter" => &[
                "use crate::frames::{Frame, FrameBox, FrameError, FrameHeader};",
                "use crate::ingest::QueueIngestSink;",
            ],
            _ => unreachable!(),
        };
        for binding in bindings {
            if unconditional_item_start(&body, &tokens(binding)).is_none() {
                issues.push(format!("{path}: missing binding {binding}"));
            }
        }
        if *host == "single_use" {
            if unconditional_item_start(&body, &tokens("use super::cell;")).is_none()
                || !unconditional_private_module(&parent, "mod access;")
                || !unconditional_private_module(&parent, "mod cell;")
            {
                issues.push(format!("{path}: missing access permission"));
            }
            for (guard, cleanup) in [
                (
                    "StopGuard",
                    "fn drop(&mut self) {
                    if let Some(frame) = self.frame.take() {
                        let _ = catch_unwind(AssertUnwindSafe(|| self.source.dispose(frame, true)));
                    }
                } }",
                ),
                (
                    "CompleteOnUnwind",
                    "fn drop(&mut self) {
                    if self.armed {
                        let _ = catch_unwind(AssertUnwindSafe(|| { self.source.finish(true); }));
                    }
                } }",
                ),
            ] {
                let head = format!("impl Drop for {guard}<'_> {{");
                if !unconditional_module_item(&body, &head, cleanup) {
                    issues.push(format!("{path}: missing {guard} cleanup"));
                }
            }
        }
        for child in *children {
            if !unconditional_private_module(&body, &format!("mod {child};")) {
                issues.push(format!("{path}: missing live {child} module"));
            }
            let checked = format!("euhedral-core/src/ingest/{host}/{child}.rs");
            if !sources.iter().any(|source| {
                source.path == checked && source.text.starts_with("// verus: proven\n")
            }) {
                issues.push(format!("{path}: missing checked operation {checked}"));
            }
        }
        for (line, problem) in required_effects(&body, methods, "ingest adapter") {
            issues.push(format!("{path}:{line}: {problem}"));
        }
    }
    issues
}

#[test]
fn ingest_clients_keep_their_dispatch_arguments_and_receipts() {
    let (_, _, mut sources) = super::read_workspace();
    let initial = problems(&sources);
    assert!(initial.is_empty(), "{initial:?}");
    let array = "src/ingest/verus/array.rs";
    let letter = "src/ingest/verus/dead_letter.rs";
    let queue = "src/ingest/verus/queue.rs";
    let single = "src/ingest/verus/single_use.rs";
    let chain = "src/ingest/pipeline_runner/verus/chain.rs";
    for (file, before, after) in [
        (
            "src/ingest/mod.rs",
            "pub use queue::{",
            "pub use alternate::{",
        ),
        (
            "src/ingest/queue.rs",
            "impl QueueSource {",
            "#[cfg(test)] impl QueueSource {",
        ),
        (
            "src/ingest/single_use.rs",
            "receiver.push(frame)",
            "drop(frame)",
        ),
        (
            "src/ingest/array.rs",
            "batch::publish(",
            "alternate::publish(",
        ),
        (
            "src/ingest/dead_letter.rs",
            "self.sink.offer(wrapper)",
            "Ok(())",
        ),
        (
            "src/ingest/pipeline_runner.rs",
            "fn kill(&self)",
            "#[cfg(test)] fn kill(&self)",
        ),
        (array, "Destination::Partition(0)", "Destination::Random"),
        (
            array,
            "publications[i - 1].slot_position() < publications[i].slot_position()",
            "true",
        ),
        (array, "a.5.1@ == Some(publications[k])", "true"),
        (array, "mut_ref_future(prior.2)", "mut_ref_current(prior.2)"),
        (
            letter,
            "call_ensures(sample_liveness,",
            "call_ensures(other,",
        ),
        (letter, "wrapper == w && result == reply", "true"),
        (letter, "sent == reply.is_ok()", "true"),
        (letter, "a.5.1@.unwrap().item() == Some(w)", "true"),
        (
            letter,
            "reply == Err(w) && a.5.1@.is_none() && recover.ensures((w,), frame)",
            "true",
        ),
        (letter, "mut_ref_future(*letter).is_none()", "true"),
        (queue, "r.item() == Some(frame)", "true"),
        (queue, "call_ensures(consume, (f,), ())", "true"),
        (queue, "batch.stopped matches Some(f)", "false"),
        (queue, "call_ensures(stop, (&f,), true)", "false"),
        (queue, "removed.id() == count.id()", "true"),
        (queue, "p == attempt.5.0@ as int", "true"),
        (queue, "Some(*publication) == attempt.5.1@", "true"),
        (
            queue,
            "attempt.5.2@.1.instance_id() == removed.id()",
            "true",
        ),
        (
            queue,
            "batches[p].mp[j].published_view() == mut_ref_future(attempt.3)@",
            "true",
        ),
        (queue, "Tracked(*credits)", "Tracked(other)"),
        (
            queue,
            "session.dequeued_matches_offer(",
            "session.alternate(",
        ),
        (queue, "handle.id() == removed.handle_id()", "true"),
        (queue, "Tracked(prefixes)", "Tracked(None)"),
        (
            queue,
            "taken.position() == publication.slot_position()",
            "true",
        ),
        (
            queue,
            "batches[p].after.contains(publication.completed_at())",
            "true",
        ),
        (
            queue,
            "call_requires(_VERUS_VERIFIED_publish_counted, args)",
            "true",
        ),
        (single, "order::acquired(", "order::alternate("),
        (single, "push.ensures((receiver, frame), ())", "true"),
        (single, "fire.ensures((), ())", "true"),
        (
            "src/ingest/single_use/slot.rs",
            "callbacks.2.ensures((), ())",
            "true",
        ),
        (chain, "Ordering::SeqCst", "Ordering::Release"),
        (chain, "Ordering::Acquire", "Ordering::Relaxed"),
        (
            chain,
            "call_ensures(step_transfer::dispatch,",
            "call_ensures(other::dispatch,",
        ),
        (
            chain,
            "call_ensures(_VERUS_VERIFIED_deliver,",
            "call_ensures(other::deliver,",
        ),
        (chain, "step.requires((frame,))", "true"),
        (chain, "route.ensures((next,), (ordered, target))", "true"),
        (chain, "route.requires(((n - 1) as usize,))", "true"),
        (
            chain,
            "mut_ref_current(*reading)@.contains(out.2@[p].mp[j].published_view())",
            "mut_ref_current(*reading)@.contains(out.2@[p].after)",
        ),
        (
            chain,
            "mut_ref_current(*reading)@.contains(r.completed_at())",
            "true",
        ),
        (
            chain,
            "mut_ref_future(*reading)@.contains(r.completed_at())",
            "true",
        ),
        (chain, "removed.id() == count.id()", "true"),
        (
            chain,
            "counted_frame_reaches_the_consumer(before, count, producer, destination, root, outcome, attempt,",
            "published_frame_reaches_the_consumer(root,",
        ),
        (
            chain,
            "prefixes[p].item(publication.1@.unwrap().slot_position()) == Some(f)",
            "true",
        ),
        (
            chain,
            "call_ensures(consume, (f,), ()) ==> frame_step(f,",
            "true ==> frame_step(f,",
        ),
        (chain, "gate.active(entry@) && slot.fresh(grant@)", "true"),
        (
            chain,
            "advance.ensures((frame, (hash,",
            "advance.ensures((frame, (id,",
        ),
        (
            chain,
            "producer, Destination::Random, before",
            "producer, destination, before",
        ),
        (
            chain,
            "cancelled, None, Some(gate)",
            "cancelled, None, None",
        ),
        (chain, "Slot::_VERUS_VERIFIED_take", "other::take"),
        (chain, "finished.1.2@ == entry@", "true"),
        (chain, "finished.1.2@ == receipt.0@", "true"),
        (
            "tests/unit/ingest/pipeline_runner/submission.rs",
            "reporter.same_result(",
            "alternate(",
        ),
    ] {
        let path = format!("euhedral-core/{file}");
        let index = sources.iter().position(|s| s.path == path).unwrap();
        let original = sources[index].text.clone();
        assert!(original.contains(before), "{path}: {before}");
        sources[index].text = original.replacen(before, after, 1);
        assert!(
            problems(&sources)
                .iter()
                .any(|issue| issue.starts_with(&path)),
            "{path}: {before}"
        );
        sources[index].text = original;
    }
    let path = "euhedral-core/src/ingest/verus/extra.rs";
    sources.push(Source {
        path: path.to_owned(),
        member: "euhedral-core".to_owned(),
        text: "// verus: proven\nproof fn other() {}".to_owned(),
    });
    assert!(
        problems(&sources)
            .iter()
            .any(|issue| issue.starts_with(path))
    );
}

fn rejects_prophecy(path: &str, text: &str, ghost_only: bool) -> bool {
    super::rules::proven_problems(path, &tokens(text), ghost_only, true, None)
        .iter()
        .any(|(_, issue)| issue.contains("prophetic"))
}

#[test]
fn only_the_counted_offer_witness_can_observe_future_budgets() {
    let text = super::workspace::read_source(&super::workspace::workspace().join(OFFER));
    assert!(!rejects_prophecy(OFFER, &text, true));
    assert!(rejects_prophecy(
        "euhedral-core/src/ingest/queue.rs",
        &text,
        true
    ));
    assert!(rejects_prophecy(CHAIN, &text, true));
    assert!(rejects_prophecy(OFFER, &text, false));
    for (before, after) in [
        ("spec fn offered", "spec fn alternate"),
        ("attempt: Attempt<T>", "attempt: Ghost<T>"),
        ("verus! {", "#[cfg(test)] verus! {"),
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
            rejects_prophecy(OFFER, &text.replacen(before, after, 1), true),
            "{before}"
        );
    }
}

#[test]
fn only_the_verified_step_and_route_specs_can_observe_pipeline_callbacks() {
    let text = super::workspace::read_source(&super::workspace::workspace().join(CHAIN));
    assert!(!rejects_prophecy(CHAIN, &text, true));
    assert!(rejects_prophecy(CHAIN, &text, false));
    assert!(rejects_prophecy(OFFER, &text, true));
    for (before, after) in [
        ("spec fn frame_step", "spec fn alternate"),
        ("spec fn routed", "spec fn alternate"),
        ("frame: F, stage: usize", "frame: F, stage: u64"),
        (
            "frame: F, advance: impl FnOnce",
            "frame: F, advance: impl Fn",
        ),
        ("verus! {", "#[cfg(test)] verus! {"),
        (
            "#[verifier::prophetic]",
            "#[cfg(test)] #[verifier::prophetic]",
        ),
        (
            "spec fn advancing",
            "#[verifier::prophetic] spec fn advancing",
        ),
    ] {
        assert!(text.contains(before), "{before}");
        assert!(
            rejects_prophecy(CHAIN, &text.replacen(before, after, 1), true),
            "{before}"
        );
    }
}
