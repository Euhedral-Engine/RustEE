//! Public-API tests for `LatticeSource::on_complete` on the core's sources.
#![cfg(not(loom))]

use euhedral_core::flow_control::LatticeHotSource;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::ingest::{IngestSink, QueueIngestSink, SingleUseSource};
use euhedral_data_structures::sync::Callback;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

/// A payload that counts how many of its frames were released.
struct Unit(Option<Arc<AtomicUsize>>);

impl Frame for Unit {}

impl Drop for Unit {
    fn drop(&mut self) {
        if let Some(released) = &self.0 {
            released.fetch_add(1, Ordering::SeqCst);
        }
    }
}

/// A frame that bumps `released` when it is released.
fn tracked(id: u64, released: &Arc<AtomicUsize>) -> FrameBox {
    FrameBox::new(FrameHeader::new(id), Unit(Some(released.clone())))
}

/// A callback that records how many frames had been released when it ran.
fn seeing(released: &Arc<AtomicUsize>, seen: &Arc<AtomicUsize>) -> Callback {
    let (released, seen) = (released.clone(), seen.clone());
    Box::new(move || seen.store(released.load(Ordering::SeqCst), Ordering::SeqCst))
}

/// A callback that counts its runs.
fn counting(count: &Arc<AtomicUsize>) -> Callback {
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
    let (released, seen) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(9)));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());
    assert!(sink.offer(tracked(1, &released)).is_ok());
    sink.complete_gracefully();
    assert_eq!(seen.load(Ordering::SeqCst), 9, "a frame is still queued");
    assert_eq!(pull_all(&*source), 1);
    assert_eq!(
        pull_all(&*source),
        0,
        "the visit that finds it empty ends it"
    );
    assert_eq!(seen.load(Ordering::SeqCst), 1, "the frame was handed on");
    assert_eq!(sink.size(), 0);
    sink.complete();
    source.complete();
    assert_eq!(released.load(Ordering::SeqCst), 1);
}

#[test]
fn queue_source_registered_after_completion_fires_at_once() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    sink.complete();
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

#[test]
fn queue_source_forced_completion_fires_with_the_frames_left_queued() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    let (released, seen) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(9)));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());
    assert!(sink.offer(tracked(1, &released)).is_ok());
    sink.complete();
    assert_eq!(seen.load(Ordering::SeqCst), 0, "a forced fire leaves them");
}

#[test]
fn a_second_registration_is_refused_and_hands_the_callback_back() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    let (first, second) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
    assert!(source.on_complete(counting(&first)).is_ok());
    let refused = source.on_complete(counting(&second));
    let callback = refused.expect_err("one registration at a time");
    assert_eq!(
        Arc::strong_count(&second),
        2,
        "the callback came back unrun"
    );
    sink.complete();
    assert_eq!(first.load(Ordering::SeqCst), 1);
    assert_eq!(second.load(Ordering::SeqCst), 0);
    callback();
    assert_eq!(second.load(Ordering::SeqCst), 1);
}

#[test]
fn single_use_source_graceful_fire_follows_the_taken_frame() {
    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(tracked(1, &released));
    source.clone().add_downstream(Arc::new(Told::default()));
    let seen = Arc::new(AtomicUsize::new(9));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());
    assert_eq!(seen.load(Ordering::SeqCst), 9, "the frame is still there");
    assert_eq!(pull_all(&*source), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 1, "it was taken and dropped");
    source.complete();
    assert_eq!(released.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn single_use_source_forced_fire_follows_the_cancel_of_the_untaken_frame() {
    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(tracked(1, &released));
    let seen = Arc::new(AtomicUsize::new(9));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());
    source.complete();
    assert_eq!(seen.load(Ordering::SeqCst), 1, "released before the fire");
    let late = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&late)).is_ok());
    assert_eq!(late.load(Ordering::SeqCst), 1, "registered after: at once");
}

#[test]
fn hot_source_fires_once_at_completion_with_or_without_a_receiver() {
    let source = Arc::new(LatticeHotSource::new());
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
    let late = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&late)).is_ok());
    assert_eq!(late.load(Ordering::SeqCst), 1, "registered after: at once");
}

#[test]
fn hot_source_reopened_waits_for_the_next_completion() {
    let source = Arc::new(LatticeHotSource::new());
    source.complete();
    source.clone().add_downstream(Arc::new(Told::default()));
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 0, "live again: not yet");
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

struct Panicking;

impl LatticeTerminal for Panicking {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Panicking {
    fn push(&self, _frame: FrameBox) {}
    fn on_complete(&self) {
        panic!("receiver failed");
    }
    fn on_error(&self, _error: Failure) {}
}

#[test]
fn a_receiver_that_panics_in_on_complete_still_gets_the_callback_run() {
    let source = Arc::new(LatticeHotSource::new());
    source.clone().add_downstream(Arc::new(Panicking));
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&fired)).is_ok());
    let outcome = panic::catch_unwind(AssertUnwindSafe(|| source.complete()));
    assert!(outcome.is_err());
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

#[test]
fn hot_source_fires_before_the_receiver_is_told() {
    let source = Arc::new(LatticeHotSource::new());
    let receiver = Arc::new(Told::default());
    source.clone().add_downstream(receiver.clone());
    let seen = Arc::new(AtomicUsize::new(usize::MAX));
    let (told, record) = (receiver.clone(), seen.clone());
    assert!(
        source
            .on_complete(Box::new(move || {
                record.store(told.0.load(Ordering::SeqCst), Ordering::SeqCst);
            }))
            .is_ok()
    );
    source.complete();
    assert_eq!(seen.load(Ordering::SeqCst), 0, "the receiver was not told");
    assert_eq!(receiver.0.load(Ordering::SeqCst), 1);
}

/// A receiver that reopens the source it was told is complete.
struct Reopening {
    source: OnceLock<Arc<LatticeHotSource>>,
    next: Arc<Told>,
}

impl LatticeTerminal for Reopening {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Reopening {
    fn push(&self, _frame: FrameBox) {}
    fn on_complete(&self) {
        self.source
            .get()
            .expect("set before the completion")
            .clone()
            .add_downstream(self.next.clone());
    }
    fn on_error(&self, _error: Failure) {}
}

#[test]
fn a_receiver_that_reopens_the_source_from_on_complete_leaves_it_live_and_waiting() {
    let source = Arc::new(LatticeHotSource::new());
    let next = Arc::new(Told::default());
    let reopening = Arc::new(Reopening {
        source: OnceLock::new(),
        next: next.clone(),
    });
    assert!(reopening.source.set(source.clone()).is_ok());
    source.clone().add_downstream(reopening);
    let first = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&first)).is_ok());
    source.complete();
    assert_eq!(first.load(Ordering::SeqCst), 1);
    assert!(!source.is_complete(), "the reopen took");
    let second = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&second)).is_ok());
    assert_eq!(second.load(Ordering::SeqCst), 0, "live: waits for the next");
    source.complete();
    assert_eq!(second.load(Ordering::SeqCst), 1);
    assert_eq!(first.load(Ordering::SeqCst), 1, "never twice");
    assert_eq!(next.0.load(Ordering::SeqCst), 1);
}

#[test]
fn single_use_source_runs_the_callback_after_the_release_when_the_receiver_panics() {
    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(tracked(1, &released));
    source.clone().add_downstream(Arc::new(Panicking));
    let (seen, runs) = (Arc::new(AtomicUsize::new(9)), Arc::new(AtomicUsize::new(0)));
    let (count, record) = (runs.clone(), seeing(&released, &seen));
    assert!(
        source
            .on_complete(Box::new(move || {
                record();
                count.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );
    let outcome = panic::catch_unwind(AssertUnwindSafe(|| source.complete()));
    assert!(outcome.is_err(), "the panic goes on");
    assert_eq!(runs.load(Ordering::SeqCst), 1, "exactly once");
    assert_eq!(
        seen.load(Ordering::SeqCst),
        1,
        "the untaken frame went first"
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
fn the_stub_refuses_and_hands_the_callback_back_unrun() {
    let source = Stubbed;
    let fired = Arc::new(AtomicUsize::new(0));
    let callback = source
        .on_complete(counting(&fired))
        .expect_err("the stub registers nothing");
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    callback();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "it is the same callback");
}
