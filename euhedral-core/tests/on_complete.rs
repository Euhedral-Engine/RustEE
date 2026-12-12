//! Public-API tests for `LatticeSource::on_complete` on the core's sources.
#![cfg(not(loom))]

use euhedral_core::flow_control::LatticeHotSource;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::ingest::{IngestSink, QueueIngestSink, SingleUseSource};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Unit;

impl Frame for Unit {}

fn frame(id: u64) -> FrameBox {
    FrameBox::new(FrameHeader::new(id), Unit)
}

/// A callback that counts its runs.
fn counting(count: &Arc<AtomicUsize>) -> Box<dyn FnOnce() + Send> {
    let count = count.clone();
    Box::new(move || {
        count.fetch_add(1, Ordering::SeqCst);
    })
}

/// A receiver that counts how often it was told the source completed.
#[derive(Default)]
struct Told(AtomicUsize);

impl LatticeTerminal for Told {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Told {
    fn push(&self, _frame: FrameBox) {}
    fn on_complete(&self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
    fn on_error(&self, _error: Failure) {}
}

/// Stands in for the worker that pulls a source by hand.
fn pull_all(source: &dyn LatticeSource) -> u64 {
    source.pull(&mut drop, &mut |_| false, u64::MAX)
}

#[test]
fn queue_source_graceful_completion_fires_once_after_the_queue_drains() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    source.clone().add_downstream(Arc::new(Told::default()));
    let fired = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&fired));
    assert!(sink.offer(frame(1)).is_ok());
    sink.complete_gracefully();
    assert_eq!(fired.load(Ordering::SeqCst), 0, "a frame is still queued");
    assert_eq!(pull_all(&*source), 1);
    assert_eq!(
        pull_all(&*source),
        0,
        "the visit that finds it empty ends it"
    );
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    sink.complete();
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn queue_source_forced_completion_fires_once_with_frames_left_queued() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    let fired = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&fired));
    assert!(sink.offer(frame(1)).is_ok());
    sink.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    sink.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn queue_source_registered_after_completion_fires_at_once() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    sink.complete();
    let fired = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&fired));
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

#[test]
fn queue_source_later_registration_replaces_the_earlier_one() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    let first = Arc::new(AtomicUsize::new(0));
    let second = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&first));
    source.on_complete(counting(&second));
    sink.complete();
    assert_eq!(first.load(Ordering::SeqCst), 0);
    assert_eq!(second.load(Ordering::SeqCst), 1);
}

#[test]
fn single_use_source_fires_once_when_its_frame_is_taken() {
    let source = SingleUseSource::wrap(frame(1));
    source.clone().add_downstream(Arc::new(Told::default()));
    let fired = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&fired));
    assert_eq!(fired.load(Ordering::SeqCst), 0, "the frame is still there");
    assert_eq!(pull_all(&*source), 1);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn single_use_source_forced_completion_fires_once_and_late_registration_at_once() {
    let source = SingleUseSource::wrap(frame(1));
    let fired = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&fired));
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    source.on_complete(counting(&fired));
    assert_eq!(fired.load(Ordering::SeqCst), 2, "registered after: at once");
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 2);
}

#[test]
fn hot_source_fires_once_at_completion_with_or_without_a_receiver() {
    let source = Arc::new(LatticeHotSource::new());
    let fired = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&fired));
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
    source.on_complete(counting(&fired));
    assert_eq!(fired.load(Ordering::SeqCst), 2, "registered after: at once");
}

#[test]
fn hot_source_with_a_receiver_fires_after_the_receiver_is_told() {
    let source = Arc::new(LatticeHotSource::new());
    let receiver = Arc::new(Told::default());
    source.clone().add_downstream(receiver.clone());
    let seen = Arc::new(AtomicUsize::new(usize::MAX));
    let (told, record) = (receiver.clone(), seen.clone());
    source.on_complete(Box::new(move || {
        record.store(told.0.load(Ordering::SeqCst), Ordering::SeqCst);
    }));
    source.complete();
    assert_eq!(
        seen.load(Ordering::SeqCst),
        1,
        "the receiver was told first"
    );
}

/// A source with no completion to report keeps the stub.
struct Stubbed;

impl LatticeSource for Stubbed {
    fn add_downstream(self: Arc<Self>, _downstream: Arc<dyn LatticeReceiver>) {}
    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }
    fn request(&self, _demand: u64) {}
    fn complete(&self) {}
    fn is_complete(&self) -> bool {
        false
    }
}

#[test]
fn the_stub_drops_the_callback_without_running_it() {
    let source = Stubbed;
    let fired = Arc::new(AtomicUsize::new(0));
    source.on_complete(counting(&fired));
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    assert_eq!(Arc::strong_count(&fired), 1, "the callback was dropped");
}
