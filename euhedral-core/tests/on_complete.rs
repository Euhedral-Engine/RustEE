//! Public-API tests for `LatticeSource::on_complete` on the core's sources.
#![cfg(not(loom))]

use euhedral_core::flow_control::LatticeHotSource;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameHeader};
use euhedral_core::generics::{DownstreamSlot, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::ingest::{IngestSink, QueueIngestSink, SingleUseSource};
use euhedral_data_structures::sync::Callback;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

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
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

#[test]
fn a_panicking_callback_leaves_the_hot_source_retired_and_the_receiver_told() {
    let source = Arc::new(LatticeHotSource::new());
    let receiver = Arc::new(Told::default());
    source.clone().add_downstream(receiver.clone());
    assert!(
        source
            .on_complete(Box::new(|| panic!("callback failed")))
            .is_ok()
    );
    source.complete();
    assert_eq!(
        receiver.0.load(Ordering::SeqCst),
        1,
        "the receiver was told"
    );
    assert!(source.is_complete());
    source.complete();
    assert_eq!(receiver.0.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn queue_source_closes_publication_before_the_callback_when_the_receiver_panics() {
    let sink = Arc::new(QueueIngestSink::new());
    let source = sink.delegate();
    source.clone().add_downstream(Arc::new(Panicking));
    let refused = Arc::new(AtomicUsize::new(0));
    let (late, count) = (sink.clone(), refused.clone());
    assert!(
        source
            .on_complete(Box::new(move || {
                let released = Arc::new(AtomicUsize::new(0));
                if late.offer(tracked(1, &released)).is_err() {
                    count.fetch_add(1, Ordering::SeqCst);
                }
            }))
            .is_ok()
    );
    sink.complete();
    assert_eq!(refused.load(Ordering::SeqCst), 1, "closed before it ran");
}

#[test]
fn hot_source_fires_after_the_receiver_is_told() {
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
    assert_eq!(seen.load(Ordering::SeqCst), 1, "the receiver was told");
}

#[test]
fn complete_and_fire_with_a_panicking_receiver_returns_true_and_fires_once() {
    let slot = DownstreamSlot::new();
    let source: Arc<dyn LatticeSource> = Arc::new(LatticeHotSource::new());
    slot.attach(source, Arc::new(Panicking));
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(slot.on_complete(counting(&fired)).is_ok());
    assert!(slot.complete_and_fire(), "this call completed it");
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    assert!(!slot.complete_and_fire(), "the second call did not");
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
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
    source.complete();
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

struct Completing<F>(F);

impl<F: Fn() + Send + Sync + 'static> LatticeTerminal for Completing<F> {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}

impl<F: Fn() + Send + Sync + 'static> LatticeReceiver for Completing<F> {
    fn push(&self, _: FrameBox) {}
    fn on_complete(&self) {
        (self.0)();
    }
    fn on_error(&self, _: Failure) {}
}

#[test]
fn single_use_source_reentrant_completion_fires_after_disposal() {
    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(tracked(1, &released));
    let seen = Arc::new(AtomicUsize::new(9));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());
    let weak = Arc::downgrade(&source);
    let notified = Arc::new(AtomicUsize::new(0));
    let runs = notified.clone();
    source.clone().add_downstream(Arc::new(Completing(move || {
        runs.fetch_add(1, Ordering::SeqCst);
        weak.upgrade().unwrap().complete();
    })));
    source.complete();
    assert_eq!(notified.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 1);
}

#[test]
fn single_use_source_waits_for_the_held_frame_after_notifying_the_receiver() {
    for stopped in [true, false] {
        let released = Arc::new(AtomicUsize::new(0));
        let source = SingleUseSource::wrap(tracked(1, &released));
        let receiver = Arc::new(Told::default());
        source.clone().add_downstream(receiver.clone());
        let seen = Arc::new(AtomicUsize::new(9));
        assert!(source.on_complete(seeing(&released, &seen)).is_ok());
        let count = source.pull(
            &mut |frame| {
                assert_eq!(seen.load(Ordering::SeqCst), 9);
                drop(frame);
            },
            &mut |_| {
                source.complete();
                source.complete();
                assert_eq!(receiver.0.load(Ordering::SeqCst), 1);
                assert_eq!(seen.load(Ordering::SeqCst), 9);
                stopped
            },
            1,
        );
        assert_eq!(count, u64::from(!stopped));
        assert_eq!(seen.load(Ordering::SeqCst), 1);
    }
}

#[test]
fn single_use_source_fires_after_a_holder_releases_during_receiver_notification() {
    use std::sync::mpsc::sync_channel;
    use std::thread;
    use std::time::Duration;

    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(tracked(1, &released));
    let seen = Arc::new(AtomicUsize::new(9));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());
    let (notify, notification) = sync_channel(0);
    source.clone().add_downstream(Arc::new(Completing(move || {
        let _ = notify.send(());
        let _ = notify.send(());
    })));
    thread::scope(|scope| {
        let wait = Duration::from_secs(30);
        let closer = source.clone();
        // Dropping the receiver also releases a blocked sender on test failure.
        let gate = notification;
        let mut closer = Some(closer);
        let mut stop = |_: &FrameBox| {
            let source = closer.take().unwrap();
            scope.spawn(move || source.complete());
            gate.recv_timeout(wait).expect("receiver was not notified");
            true
        };
        assert_eq!(source.pull(&mut |_| unreachable!(), &mut stop, 1), 0);
        assert_eq!(released.load(Ordering::SeqCst), 1);
        assert_eq!(seen.load(Ordering::SeqCst), 9);
        gate.recv_timeout(wait)
            .expect("receiver did not finish notification");
    });
    assert_eq!(seen.load(Ordering::SeqCst), 1);
}

#[test]
fn single_use_source_fires_once_after_a_panicking_disposal_and_preserves_the_original_panic() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    struct PanickingDrop(Arc<AtomicUsize>);
    impl Frame for PanickingDrop {}
    impl Drop for PanickingDrop {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
            panic!("drop failed");
        }
    }

    struct CloseOnDrop(Arc<SingleUseSource>);
    impl Drop for CloseOnDrop {
        fn drop(&mut self) {
            self.0.complete();
        }
    }

    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(FrameBox::new(
        FrameHeader::new(1),
        PanickingDrop(released.clone()),
    ));
    let seen = Arc::new(AtomicUsize::new(9));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());
    let original = catch_unwind(AssertUnwindSafe(|| {
        let _guard = CloseOnDrop(source);
        panic!("original panic");
    }))
    .unwrap_err();
    assert_eq!(original.downcast_ref::<&str>(), Some(&"original panic"));
    assert_eq!(seen.load(Ordering::SeqCst), 1);

    for (held, panic_in_stop) in [(false, false), (true, false), (true, true)] {
        let released = Arc::new(AtomicUsize::new(0));
        let source = SingleUseSource::wrap(FrameBox::new(
            FrameHeader::new(1),
            PanickingDrop(released.clone()),
        ));
        let seen = Arc::new(AtomicUsize::new(9));
        let runs = Arc::new(AtomicUsize::new(0));
        let record = seeing(&released, &seen);
        let count = counting(&runs);
        assert!(
            source
                .on_complete(Box::new(move || {
                    record();
                    count();
                }))
                .is_ok()
        );
        let panic = catch_unwind(AssertUnwindSafe(|| {
            if held {
                source.pull(
                    &mut |_| unreachable!(),
                    &mut |_| {
                        source.complete();
                        if panic_in_stop {
                            panic!("stop failed");
                        }
                        true
                    },
                    1,
                );
            } else {
                source.complete();
            }
        }))
        .unwrap_err();
        let expected = if panic_in_stop {
            "stop failed"
        } else {
            "drop failed"
        };
        assert_eq!(panic.downcast_ref::<&str>(), Some(&expected));
        assert_eq!(seen.load(Ordering::SeqCst), 1);
        source.complete();
        assert_eq!(runs.load(Ordering::SeqCst), 1);
    }
}

#[test]
fn single_use_source_fires_independently_of_a_receiver_attaching_during_release() {
    use std::sync::mpsc::sync_channel;
    use std::thread;
    use std::time::Duration;

    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(tracked(1, &released));
    let seen = Arc::new(AtomicUsize::new(9));
    assert!(source.on_complete(seeing(&released, &seen)).is_ok());

    thread::scope(|scope| {
        let (notify, gate) = sync_channel(0);
        let wait = Duration::from_secs(30);
        let receiver = Arc::new(Completing(move || {
            let _ = notify.send(());
            let _ = notify.send(());
        }));
        let mut stop = |_: &FrameBox| {
            source.complete();
            let attaching = source.clone();
            let receiver = receiver.clone();
            scope.spawn(move || attaching.add_downstream(receiver));
            gate.recv_timeout(wait)
                .expect("attachment did not notify the receiver");
            assert_eq!(seen.load(Ordering::SeqCst), 9);
            true
        };
        assert_eq!(source.pull(&mut |_| unreachable!(), &mut stop, 1), 0);
        assert_eq!(seen.load(Ordering::SeqCst), 1);
        gate.recv_timeout(wait)
            .expect("receiver did not finish notification");
    });
}

#[test]
fn single_use_source_notifies_a_late_receiver_after_the_callback_fired() {
    let released = Arc::new(AtomicUsize::new(0));
    let source = SingleUseSource::wrap(tracked(1, &released));
    let runs = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&runs)).is_ok());
    source.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    let receiver = Arc::new(Told::default());
    source.add_downstream(receiver.clone());
    assert_eq!(receiver.0.load(Ordering::SeqCst), 1);
    assert_eq!(runs.load(Ordering::SeqCst), 1);
}
