use super::*;
use crate::flow_control::testing::{LifecycleCounts, LifecycleFrame, TestReceiver, frame};
use crate::frames::{Failure, FrameHeader};
use crate::generics::LatticeTerminal;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

#[test]
fn a_request_pushes_the_frame_once_and_completes() {
    let source = SingleUseSource::wrap(frame(7));
    let receiver = TestReceiver::new();
    source.request(1);
    source.clone().add_downstream(receiver.clone());
    assert!(receiver.upstream.lock().unwrap().is_some());
    source.request(0);
    assert!(receiver.received().is_empty());
    source.request(1);
    source.request(1);
    assert_eq!(receiver.received(), [7]);
    assert!(source.is_complete());
    assert!(receiver.is_completed());
}

#[test]
fn a_pull_takes_the_frame_unless_stopped() {
    let source = SingleUseSource::wrap(frame(7));
    let mut pulled = Vec::new();
    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 0), 0);
    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| true, 1), 0);
    assert!(!source.is_complete());
    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 1);
    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 0);
    assert_eq!(pulled.len(), 1);
    assert!(source.is_complete());
}

#[test]
fn completing_first_drops_the_frame_plainly_and_completes_late_receivers() {
    let counts = Arc::new(LifecycleCounts::default());
    let source = SingleUseSource::wrap(LifecycleFrame::new(3, &counts));
    source.complete();
    assert!(source.is_complete());
    counts.assert_plainly_dropped(1);

    let killed_counts = Arc::new(LifecycleCounts::default());
    let killed = SingleUseSource::wrap(LifecycleFrame::killed(4, &killed_counts));
    killed.complete();
    killed_counts.assert_plainly_dropped(1);

    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    assert!(receiver.is_completed());
    source.request(1);
    assert!(receiver.received().is_empty());
}

#[test]
fn one_downstream_only() {
    let source = SingleUseSource::wrap(frame(1));
    source.clone().add_downstream(TestReceiver::new());
    let second = TestReceiver::new();
    source.clone().add_downstream(second.clone());
    assert_eq!(second.errors().len(), 1);
}

#[test]
fn a_frame_is_delivered_or_dropped_exactly_once() {
    use std::sync::Barrier;

    #[derive(Default)]
    struct Holding {
        kept: Mutex<Vec<FrameBox>>,
        completed: AtomicBool,
    }
    impl LatticeTerminal for Holding {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for Holding {
        fn push(&self, frame: FrameBox) {
            self.kept.lock().unwrap().push(frame);
        }
        fn on_complete(&self) {
            self.completed.store(true, Ordering::Release);
        }
        fn on_error(&self, _error: Failure) {}
    }

    const ROUNDS: u64 = if cfg!(miri) { 20 } else { 10_000 };
    let counts = Arc::new(LifecycleCounts::default());
    let dropped_ids = Arc::new(Mutex::new(Vec::new()));
    let barrier = Barrier::new(2);
    let sources: Vec<_> = (0..ROUNDS)
        .map(|id| {
            let source =
                SingleUseSource::wrap(LifecycleFrame::with_dropped_ids(id, &counts, &dropped_ids));
            let receiver = Arc::new(Holding::default());
            source.clone().add_downstream(receiver.clone());
            (source, receiver)
        })
        .collect();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            barrier.wait();
            for (source, _) in &sources {
                source.complete();
            }
        });
        barrier.wait();
        for (source, _) in &sources {
            source.request(1);
        }
    });
    let mut delivered = 0;
    let mut seen = dropped_ids.lock().unwrap().clone();
    for (source, receiver) in &sources {
        assert!(source.is_complete());
        assert!(receiver.completed.load(Ordering::Acquire));
        let kept = receiver.kept.lock().unwrap();
        assert!(kept.len() <= 1);
        delivered += kept.len();
        seen.extend(kept.iter().map(|frame| frame.header().id_hash()));
    }
    seen.sort_unstable();
    assert_eq!(seen, (0..ROUNDS).collect::<Vec<_>>());
    let plain_dropped = dropped_ids.lock().unwrap().len();
    assert_eq!(delivered + plain_dropped, ROUNDS as usize);
    counts.assert_plainly_dropped(plain_dropped);
    drop(sources);
    counts.assert_plainly_dropped(ROUNDS as usize);
}

#[test]
fn a_completed_source_delivers_nothing_to_a_later_pull() {
    let source = SingleUseSource::wrap(frame(7));
    source.complete();
    let mut pulled = Vec::new();
    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 0);
    assert!(pulled.is_empty());
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    source.request(1);
    assert!(receiver.received().is_empty());
}

#[test]
fn a_pull_that_stops_gives_the_frame_back_and_a_racing_complete_still_drops_it() {
    use std::sync::Barrier;
    const ROUNDS: u64 = if cfg!(miri) { 10 } else { 5_000 };
    for id in 0..ROUNDS {
        let counts = Arc::new(LifecycleCounts::default());
        let source = SingleUseSource::wrap(LifecycleFrame::new(id, &counts));
        let barrier = Barrier::new(2);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                barrier.wait();
                source.complete();
            });
            barrier.wait();
            // The stop condition always matches, so the pull never delivers.
            assert_eq!(source.pull(&mut |_| unreachable!(), &mut |_| true, 1), 0);
        });
        counts.assert_plainly_dropped(1);
        drop(source);
        counts.assert_plainly_dropped(1);
    }
}

#[test]
fn a_source_dropped_with_its_frame_drops_it_plainly() {
    let counts = Arc::new(LifecycleCounts::default());
    drop(SingleUseSource::wrap(LifecycleFrame::new(5, &counts)));
    counts.assert_plainly_dropped(1);
}

#[test]
fn a_panicking_stop_condition_drops_the_frame_plainly_and_completes_the_source() {
    let counts = Arc::new(LifecycleCounts::default());
    let source = SingleUseSource::wrap(LifecycleFrame::new(4, &counts));
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    let pulled = catch_unwind(AssertUnwindSafe(|| {
        source.pull(&mut |_| unreachable!(), &mut |_| panic!("stop failed"), 1)
    }));
    assert!(pulled.is_err());
    counts.assert_plainly_dropped(1);
    assert!(source.is_complete() && receiver.is_completed());
    assert_eq!(source.pull(&mut |_| unreachable!(), &mut |_| false, 1), 0);
}

#[test]
fn a_panicking_consumer_still_completes_the_source() {
    let source = SingleUseSource::wrap(frame(1));
    let pulled = catch_unwind(AssertUnwindSafe(|| {
        source.pull(&mut |_| panic!("consumer failed"), &mut |_| false, 1)
    }));
    assert!(pulled.is_err());
    assert!(source.is_complete());
}

#[test]
fn a_panicking_receiver_on_request_still_completes_the_source() {
    struct PanickingReceiver {
        completed: AtomicBool,
        panic_on_complete: bool,
    }

    impl LatticeTerminal for PanickingReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for PanickingReceiver {
        fn push(&self, _frame: FrameBox) {
            panic!("receiver push failed");
        }
        fn on_complete(&self) {
            self.completed.store(true, Ordering::Release);
            if self.panic_on_complete {
                panic!("on_complete failed");
            }
        }
        fn on_error(&self, _error: Failure) {}
    }

    let source = SingleUseSource::wrap(frame(9));
    let receiver = Arc::new(PanickingReceiver {
        completed: AtomicBool::new(false),
        panic_on_complete: false,
    });
    source.clone().add_downstream(receiver.clone());
    let requested = catch_unwind(AssertUnwindSafe(|| {
        source.request(1);
    }));
    assert!(requested.is_err());
    assert!(source.is_complete());
    assert!(receiver.completed.load(Ordering::Acquire));

    // Even if `on_complete` also panics during unwind, the guard catches it instead of
    // aborting the process.
    let source = SingleUseSource::wrap(frame(10));
    let receiver = Arc::new(PanickingReceiver {
        completed: AtomicBool::new(false),
        panic_on_complete: true,
    });
    source.clone().add_downstream(receiver.clone());
    let requested = catch_unwind(AssertUnwindSafe(|| {
        source.request(1);
    }));
    assert!(requested.is_err());
    assert!(source.is_complete());
    assert!(receiver.completed.load(Ordering::Acquire));
}

#[test]
fn panicking_stop_with_panicking_drop_and_on_complete_does_not_abort() {
    struct PanickingDropFrame {
        dropped: Arc<AtomicBool>,
    }

    impl crate::frames::Frame for PanickingDropFrame {}

    impl Drop for PanickingDropFrame {
        fn drop(&mut self) {
            self.dropped.store(true, Ordering::Release);
            panic!("drop failed");
        }
    }

    struct PanickingCompleteReceiver {
        completed: AtomicBool,
    }

    impl LatticeTerminal for PanickingCompleteReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for PanickingCompleteReceiver {
        fn push(&self, _frame: FrameBox) {}
        fn on_complete(&self) {
            self.completed.store(true, Ordering::Release);
            panic!("on_complete failed");
        }
        fn on_error(&self, _error: Failure) {}
    }

    let dropped = Arc::new(AtomicBool::new(false));
    let source = SingleUseSource::wrap(FrameBox::new(
        FrameHeader::new(11),
        PanickingDropFrame {
            dropped: dropped.clone(),
        },
    ));
    let receiver = Arc::new(PanickingCompleteReceiver {
        completed: AtomicBool::new(false),
    });
    source.clone().add_downstream(receiver.clone());

    let pulled = catch_unwind(AssertUnwindSafe(|| {
        source.pull(&mut |_| unreachable!(), &mut |_| panic!("stop failed"), 1)
    }));
    assert!(pulled.is_err());
    assert!(dropped.load(Ordering::Acquire));
    assert!(source.is_complete());
    assert!(receiver.completed.load(Ordering::Acquire));
}

#[test]
fn completion_notifies_the_receiver_with_the_frame_unavailable() {
    struct Reentrant {
        source: Weak<SingleUseSource>,
        observed_closed: AtomicBool,
    }

    impl LatticeTerminal for Reentrant {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Reentrant {
        fn push(&self, _: FrameBox) {}
        fn on_error(&self, _: Failure) {}
        fn on_complete(&self) {
            let source = self.source.upgrade().unwrap();
            if source.is_complete() && source.pull(&mut |_| {}, &mut |_| false, 1) == 0 {
                self.observed_closed.store(true, Ordering::Relaxed);
            }
        }
    }

    let source = SingleUseSource::wrap(frame(7));
    let receiver = Arc::new(Reentrant {
        source: Arc::downgrade(&source),
        observed_closed: AtomicBool::new(false),
    });
    source.clone().add_downstream(receiver.clone());
    source.complete();
    assert!(receiver.observed_closed.load(Ordering::Relaxed));
}

#[test]
fn a_stopped_pull_disposes_the_frame_if_completion_claimed_it_during_stop() {
    let counts = Arc::new(LifecycleCounts::default());
    let source = SingleUseSource::wrap(LifecycleFrame::new(5, &counts));
    let mut stop = |_: &FrameBox| {
        source.complete();
        true
    };
    assert_eq!(source.pull(&mut |_| unreachable!(), &mut stop, 1), 0);
    counts.assert_plainly_dropped(1);
    assert_eq!(source.pull(&mut |_| unreachable!(), &mut |_| false, 1), 0);
}

#[test]
fn a_second_completion_reports_closed_before_the_first_notifies_the_receiver() {
    let source = SingleUseSource::wrap(frame(7));
    source.slot.close(
        &mut super::slot::concurrent(),
        || {
            source.complete();
            assert!(source.is_complete());
            assert!(source.downstream.complete());
        },
        |frame, held| source.dispose(frame, held),
        || unreachable!(),
    );
}

#[test]
fn delivery_alone_reports_completion_only_after_the_consumer_returns() {
    let source = SingleUseSource::wrap(frame(7));
    assert_eq!(
        source.pull(&mut |_| assert!(!source.is_complete()), &mut |_| false, 1),
        1
    );
    assert!(source.is_complete());
}

#[test]
fn a_panicking_payload_during_disposal_preserves_the_original_stop_panic() {
    use crate::frames::Frame;
    use std::panic::panic_any;

    static PAYLOAD_DROPPED: AtomicBool = AtomicBool::new(false);
    struct Recursive;
    impl Drop for Recursive {
        fn drop(&mut self) {
            PAYLOAD_DROPPED.store(true, Ordering::Relaxed);
            panic_any(Recursive);
        }
    }

    struct FailingFrame;
    impl Frame for FailingFrame {}
    impl Drop for FailingFrame {
        fn drop(&mut self) {
            panic_any(Recursive);
        }
    }

    let source = SingleUseSource::wrap(FrameBox::new(FrameHeader::new(11), FailingFrame));
    let panic = catch_unwind(AssertUnwindSafe(|| {
        source.pull(&mut |_| unreachable!(), &mut |_| panic!("stop failed"), 1)
    }))
    .unwrap_err();
    assert!(PAYLOAD_DROPPED.load(Ordering::Relaxed));
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"stop failed"));
    assert!(source.is_complete());
}
