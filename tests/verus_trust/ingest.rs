//! Keep native dispatch tied to the exact checked ingest operations.

use super::rules::{
    required_effects, unconditional_item_start, unconditional_module_item,
    unconditional_private_module, unique_item_start, unsafe_impl_count,
};
use super::tokens::tokens;
use super::workspace::Source;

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

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let mut issues = Vec::new();
    for source in sources.iter().filter(|source| {
        source.path == "euhedral-core/src/ingest/single_use.rs"
            || source
                .path
                .starts_with("euhedral-core/src/ingest/single_use/")
    }) {
        let body = tokens(&source.text);
        let slot = source.path == "euhedral-core/src/ingest/single_use/slot.rs";
        if slot {
            // Pin callback order across the erased cursor and unwind boundaries.
            for sequence in [
                "deliver(frame); assert(deliver.ensures((self.original(),), ()));",
                "send(target.unwrap(), held.unwrap()); assert(send.ensures((target.unwrap(), self.original()), ()));",
                "notify(); assert(notify.ensures((), ())); dispose(untaken.unwrap(), false);",
                "notify(); assert(notify.ensures((), ())); self.arrive(Tracked(&mut *cursor), Ghost(false), fire)",
                "if held { self.arrive(Tracked(witness.borrow_mut()), Ghost(true), fire); } result",
                "ready = value == ARRIVED;",
                "if ready { fire(); } ready",
                "{ let dropped = release(frame); if held { finish(&dropped); } else { fire(&dropped); } resume(dropped);",
            ] {
                if unique_item_start(&body, &tokens(sequence)).is_none() {
                    issues.push(format!(
                        "{}: missing single-use dispatch {sequence}",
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
