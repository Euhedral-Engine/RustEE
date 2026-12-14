//! Public-API tests for `euhedral_core::ingest::give_up`.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::ingest::{
    DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink, give_up,
};

#[derive(Default)]
struct Counts {
    execute: AtomicUsize,
    do_finally: AtomicUsize,
    do_finally_with_error: AtomicUsize,
    recycle: AtomicUsize,
    dropped: AtomicUsize,
}

impl Counts {
    fn lifecycle_calls(&self) -> usize {
        self.execute.load(Ordering::SeqCst)
            + self.do_finally.load(Ordering::SeqCst)
            + self.do_finally_with_error.load(Ordering::SeqCst)
            + self.recycle.load(Ordering::SeqCst)
    }

    fn dropped(&self) -> usize {
        self.dropped.load(Ordering::SeqCst)
    }
}

struct ProbeFrame {
    id: usize,
    counts: Arc<Counts>,
}

impl Frame for ProbeFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.counts.execute.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.counts.do_finally.fetch_add(1, Ordering::SeqCst);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame
            .counts
            .do_finally_with_error
            .fetch_add(1, Ordering::SeqCst);
    }

    fn recycle(frame: TypedFrame<Self>) {
        frame.counts.recycle.fetch_add(1, Ordering::SeqCst);
    }
}

impl Drop for ProbeFrame {
    fn drop(&mut self) {
        self.counts.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

struct PanicOnDropPayload;

impl Drop for PanicOnDropPayload {
    fn drop(&mut self) {
        panic!("panic payload drop panicked");
    }
}

struct PanicOnDropFrame {
    counts: Arc<Counts>,
    panic_in_payload: bool,
}

impl Frame for PanicOnDropFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.counts.execute.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.counts.do_finally.fetch_add(1, Ordering::SeqCst);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame
            .counts
            .do_finally_with_error
            .fetch_add(1, Ordering::SeqCst);
    }
}

impl Drop for PanicOnDropFrame {
    fn drop(&mut self) {
        self.counts.dropped.fetch_add(1, Ordering::SeqCst);
        if self.panic_in_payload {
            std::panic::panic_any(PanicOnDropPayload);
        }
        panic!("frame drop panicked");
    }
}

#[derive(Default)]
struct NoopReceiver;

impl LatticeTerminal for NoopReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for NoopReceiver {
    fn push(&self, _frame: FrameBox) {}
    fn on_complete(&self) {}
    fn on_error(&self, _error: Failure) {}
}

fn new_sink() -> Arc<QueueIngestSink> {
    let sink = Arc::new(QueueIngestSink::new());
    sink.delegate().add_downstream(Arc::new(NoopReceiver));
    sink
}

fn pull_and_run(sink: &QueueIngestSink) {
    let mut wrappers = Vec::new();
    sink.delegate()
        .pull(&mut |frame| wrappers.push(frame), &mut |_| false, u64::MAX);
    for mut wrapper in wrappers {
        if wrapper.is_alive() {
            wrapper.execute().expect("dead-letter wrapper executes");
        }
        wrapper.do_finally();
    }
}

fn reason_code(reason: DeadLetterReason) -> usize {
    match reason {
        DeadLetterReason::SourceDropped => 1,
        DeadLetterReason::SourceCompleted => 2,
        DeadLetterReason::QueryPanicked => 3,
        _ => 99,
    }
}

fn probe(id: usize, counts: &Arc<Counts>, switch: Option<Arc<AtomicBool>>) -> FrameBox {
    FrameBox::new(
        FrameHeader::with_kill_switch(id as u64, switch),
        ProbeFrame {
            id,
            counts: counts.clone(),
        },
    )
}

#[test]
fn give_up_alive_frame_with_handle_delivers_reason_without_finalization() {
    for reason in [
        DeadLetterReason::SourceDropped,
        DeadLetterReason::SourceCompleted,
    ] {
        let counts = Arc::new(Counts::default());
        let seen_calls = Arc::new(AtomicUsize::new(0));
        let seen_id = Arc::new(AtomicUsize::new(usize::MAX));
        let seen_reason = Arc::new(AtomicUsize::new(0));
        let sink = new_sink();

        let handle = {
            let seen_calls = seen_calls.clone();
            let seen_id = seen_id.clone();
            let seen_reason = seen_reason.clone();
            DeadLetterHandle::new(sink.clone(), move |frame, why| {
                let probe = frame.downcast_ref::<ProbeFrame>().expect("probe frame");
                seen_id.store(probe.id, Ordering::SeqCst);
                seen_reason.store(reason_code(why), Ordering::SeqCst);
                seen_calls.fetch_add(1, Ordering::SeqCst);
            })
        };

        give_up(probe(42, &counts, None), Some(&handle), reason);
        assert_eq!(seen_calls.load(Ordering::SeqCst), 0);
        assert_eq!(counts.dropped(), 0);
        assert_eq!(counts.lifecycle_calls(), 0);

        pull_and_run(&sink);

        assert_eq!(seen_calls.load(Ordering::SeqCst), 1);
        assert_eq!(seen_id.load(Ordering::SeqCst), 42);
        assert_eq!(seen_reason.load(Ordering::SeqCst), reason_code(reason));
        assert_eq!(counts.dropped(), 1);
        assert_eq!(counts.lifecycle_calls(), 0);
    }
}

#[test]
fn give_up_dead_frame_with_handle_drops_plainly_and_skips_handler() {
    let counts = Arc::new(Counts::default());
    let seen_calls = Arc::new(AtomicUsize::new(0));
    let sink = new_sink();
    let handle = {
        let seen_calls = seen_calls.clone();
        DeadLetterHandle::new(sink.clone(), move |_frame, _why| {
            seen_calls.fetch_add(1, Ordering::SeqCst);
        })
    };

    let killed = Arc::new(AtomicBool::new(true));
    give_up(
        probe(1, &counts, Some(killed)),
        Some(&handle),
        DeadLetterReason::SourceDropped,
    );

    assert_eq!(counts.dropped(), 1);
    assert_eq!(counts.lifecycle_calls(), 0);
    assert_eq!(sink.size(), 0);
    pull_and_run(&sink);
    assert_eq!(seen_calls.load(Ordering::SeqCst), 0);
}

#[test]
fn give_up_alive_frame_without_handle_drops_plainly_without_finalization() {
    let counts = Arc::new(Counts::default());
    give_up(
        probe(7, &counts, None),
        None,
        DeadLetterReason::SourceDropped,
    );
    assert_eq!(counts.dropped(), 1);
    assert_eq!(counts.lifecycle_calls(), 0);
}

#[test]
fn give_up_alive_frame_with_completed_dead_letter_sink_drops_plainly() {
    let counts = Arc::new(Counts::default());
    let seen_calls = Arc::new(AtomicUsize::new(0));
    let sink = new_sink();
    let handle = {
        let seen_calls = seen_calls.clone();
        DeadLetterHandle::new(sink.clone(), move |_frame, _why| {
            seen_calls.fetch_add(1, Ordering::SeqCst);
        })
    };
    sink.complete();

    give_up(
        probe(9, &counts, None),
        Some(&handle),
        DeadLetterReason::SourceCompleted,
    );

    assert_eq!(counts.dropped(), 1);
    assert_eq!(counts.lifecycle_calls(), 0);
    assert_eq!(seen_calls.load(Ordering::SeqCst), 0);
}

#[test]
fn give_up_catches_panicking_drop_and_panicking_payload_across_paths() {
    let counts = Arc::new(Counts::default());

    // Path 1: None dead-letter handle.
    let frame = FrameBox::new(
        FrameHeader::new(1),
        PanicOnDropFrame {
            counts: counts.clone(),
            panic_in_payload: false,
        },
    );
    give_up(frame, None, DeadLetterReason::SourceDropped);
    assert_eq!(counts.dropped(), 1);
    assert_eq!(counts.lifecycle_calls(), 0);

    // Path 2: Dead frame with live handle, whose panic payload itself panics on drop.
    let sink = new_sink();
    let seen_calls = Arc::new(AtomicUsize::new(0));
    let handle = {
        let seen_calls = seen_calls.clone();
        DeadLetterHandle::new(sink.clone(), move |_frame, _why| {
            seen_calls.fetch_add(1, Ordering::SeqCst);
        })
    };
    let killed = Arc::new(AtomicBool::new(true));
    let frame = FrameBox::new(
        FrameHeader::with_kill_switch(2, Some(killed)),
        PanicOnDropFrame {
            counts: counts.clone(),
            panic_in_payload: true,
        },
    );
    give_up(frame, Some(&handle), DeadLetterReason::SourceDropped);
    assert_eq!(counts.dropped(), 2);
    assert_eq!(counts.lifecycle_calls(), 0);
    assert_eq!(seen_calls.load(Ordering::SeqCst), 0);

    // Path 3: Alive frame refused by a completed dead-letter sink.
    sink.complete();
    let frame = FrameBox::new(
        FrameHeader::new(3),
        PanicOnDropFrame {
            counts: counts.clone(),
            panic_in_payload: false,
        },
    );
    give_up(frame, Some(&handle), DeadLetterReason::SourceCompleted);
    assert_eq!(counts.dropped(), 3);
    assert_eq!(counts.lifecycle_calls(), 0);
    assert_eq!(seen_calls.load(Ordering::SeqCst), 0);
}
