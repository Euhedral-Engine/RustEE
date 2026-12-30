use super::*;
use crate::flow_control::testing::TestReceiver;
use crate::frames::{Frame, FrameHeader};
use crate::ingest::IngestSink;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
/// What happened to the probe frames that share it.
#[derive(Default)]
struct Counts {
    lifecycle: AtomicUsize,
    dropped: AtomicUsize,
}

impl Counts {
    fn lifecycle(&self) -> usize {
        self.lifecycle.load(Ordering::SeqCst)
    }

    fn dropped(&self) -> usize {
        self.dropped.load(Ordering::SeqCst)
    }
}

struct Probe {
    counts: Arc<Counts>,
}

impl Frame for Probe {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.counts.lifecycle.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn do_finally(frame: crate::frames::TypedFrame<Self>) {
        frame.counts.lifecycle.fetch_add(1, Ordering::SeqCst);
    }

    fn do_finally_with_error(frame: crate::frames::TypedFrame<Self>, _error: FrameError) {
        frame.counts.lifecycle.fetch_add(1, Ordering::SeqCst);
    }

    fn recycle(frame: crate::frames::TypedFrame<Self>) {
        frame.counts.lifecycle.fetch_add(1, Ordering::SeqCst);
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        self.counts.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

fn probe(id: usize, counts: &Arc<Counts>, switch: Option<&Arc<AtomicBool>>) -> FrameBox {
    FrameBox::new(
        FrameHeader::with_kill_switch(id as u64, switch.cloned()),
        Probe {
            counts: counts.clone(),
        },
    )
}

#[derive(Default)]
struct Seen {
    calls: AtomicUsize,
    reason: AtomicUsize,
}

impl Seen {
    fn calls(&self) -> usize {
        self.calls.load(Ordering::SeqCst)
    }
}

fn reason_code(reason: DeadLetterReason) -> usize {
    match reason {
        DeadLetterReason::SourceDropped => 1,
        DeadLetterReason::SourceCompleted => 2,
        DeadLetterReason::QueryPanicked => 3,
    }
}

/// A sink with a receiver attached, so a pull hands frames out.
fn new_sink() -> Arc<QueueIngestSink> {
    let sink = Arc::new(QueueIngestSink::new());
    sink.delegate().add_downstream(TestReceiver::new());
    sink
}

fn handle_for(sink: &Arc<QueueIngestSink>, seen: &Arc<Seen>) -> DeadLetterHandle {
    let seen = seen.clone();
    DeadLetterHandle::new(sink.clone(), move |frame, reason| {
        assert!(frame.downcast_ref::<Probe>().is_some());
        seen.reason.store(reason_code(reason), Ordering::SeqCst);
        seen.calls.fetch_add(1, Ordering::SeqCst);
    })
}

/// The wrappers a worker's `pull` would take.
fn pull_all(sink: &QueueIngestSink) -> Vec<FrameBox> {
    let mut taken = Vec::new();
    sink.delegate()
        .pull(&mut |frame| taken.push(frame), &mut |_| false, u64::MAX);
    taken
}

/// Runs the wrappers through [`DefaultExecutor`](crate::impls::DefaultExecutor).
fn run(wrappers: Vec<FrameBox>) {
    use crate::generics::AbstractExecutor;
    use crate::impls::DefaultExecutor;

    let executor = DefaultExecutor::new();
    for wrapper in wrappers {
        executor.run(wrapper);
    }
}

#[test]
fn a_dead_frame_is_dropped_at_send() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    let switch = Arc::new(AtomicBool::new(true));
    handle.send(
        probe(0, &counts, Some(&switch)),
        DeadLetterReason::SourceDropped,
    );
    assert_eq!(counts.dropped(), 1);
    assert_eq!(sink.size(), 0);
    assert_eq!(seen.calls(), 0);
    assert_eq!(counts.lifecycle(), 0);
}

#[test]
fn try_send_after_the_sink_completed_hands_the_frame_back_untouched() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    sink.complete();
    let back = handle
        .try_send(probe(0, &counts, None), DeadLetterReason::SourceCompleted)
        .expect_err("a completed sink refuses");
    assert_eq!(
        (counts.dropped(), counts.lifecycle(), seen.calls()),
        (0, 0, 0)
    );
    assert!(back.downcast_ref::<Probe>().is_some());
    drop(back);
    assert_eq!(counts.dropped(), 1);
}

#[test]
fn an_alive_frame_reaches_the_handler_with_its_reason() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    handle.send(probe(0, &counts, None), DeadLetterReason::SourceCompleted);
    assert_eq!(seen.calls(), 0);

    run(pull_all(&sink));

    assert_eq!(seen.calls(), 1);
    assert_eq!(
        seen.reason.load(Ordering::SeqCst),
        reason_code(DeadLetterReason::SourceCompleted)
    );
    assert_eq!(counts.dropped(), 1);
    assert_eq!(counts.lifecycle(), 0);
}

#[test]
fn a_wrapper_takes_the_routing_hash_of_its_frame_and_is_unordered() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    let inner = probe(7, &counts, None);
    let expected = inner.header().routing_hash();
    assert_ne!(expected, 0);
    handle.send(inner, DeadLetterReason::SourceDropped);
    let wrappers = pull_all(&sink);
    assert_eq!(wrappers.len(), 1);
    assert_eq!(wrappers[0].header().routing_hash(), expected);
    assert!(!wrappers[0].header().is_ordered());
}

#[test]
fn a_frame_killed_after_send_is_dropped_without_the_handler() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    let switch = Arc::new(AtomicBool::new(false));
    handle.send(
        probe(0, &counts, Some(&switch)),
        DeadLetterReason::SourceDropped,
    );
    switch.store(true, Ordering::SeqCst);

    run(pull_all(&sink));

    assert_eq!(seen.calls(), 0);
    assert_eq!(counts.dropped(), 1);
    assert_eq!(counts.lifecycle(), 0);
}

#[test]
fn a_killed_wrapper_drops_its_frame_without_the_handler_and_leaves_the_frames_switch() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    let switch = Arc::new(AtomicBool::new(false));
    handle.send(
        probe(0, &counts, Some(&switch)),
        DeadLetterReason::SourceDropped,
    );
    let wrappers = pull_all(&sink);
    assert_eq!(wrappers.len(), 1);
    wrappers[0]
        .header()
        .kill_switch()
        .unwrap()
        .store(true, Ordering::Release);
    assert!(!wrappers[0].is_alive());

    run(wrappers);

    assert_eq!(seen.calls(), 0);
    assert_eq!(counts.dropped(), 1);
    assert_eq!(counts.lifecycle(), 0);
    assert!(
        !switch.load(Ordering::SeqCst),
        "the frame's switch is untouched"
    );
}

#[test]
fn a_send_after_completion_drops_the_frame() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    sink.complete();
    handle.send(probe(0, &counts, None), DeadLetterReason::SourceDropped);
    assert_eq!(counts.dropped(), 1);
    assert_eq!(sink.size(), 0);
    assert_eq!(seen.calls(), 0);
    assert_eq!(counts.lifecycle(), 0);
}

#[test]
fn clear_drops_queued_letters_without_the_handler() {
    let (counts, seen, sink) = (Arc::default(), Arc::<Seen>::default(), new_sink());
    let handle = handle_for(&sink, &seen);
    for id in 0..2 {
        handle.send(probe(id, &counts, None), DeadLetterReason::SourceDropped);
    }
    assert_eq!(counts.dropped(), 0);
    sink.clear();
    assert_eq!(counts.dropped(), 2);
    assert_eq!(seen.calls(), 0);
    assert_eq!(counts.lifecycle(), 0);
}

#[test]
fn dropping_the_sink_drops_queued_letters_without_the_handler() {
    let (counts, seen) = (Arc::default(), Arc::<Seen>::default());
    let sink = Arc::new(QueueIngestSink::new());
    let handle = handle_for(&sink, &seen);
    for id in 0..2 {
        handle.send(probe(id, &counts, None), DeadLetterReason::SourceDropped);
    }
    drop(sink);
    assert_eq!(counts.dropped(), 0, "the handle still holds the sink");
    drop(handle);
    assert_eq!(counts.dropped(), 2);
    assert_eq!(seen.calls(), 0);
    assert_eq!(counts.lifecycle(), 0);
}
