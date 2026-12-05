use super::*;
use crate::flow_control::testing::{Fate, Fates, TestReceiver, Tracked, frame};
use crate::frames::{Failure, FrameHeader};
use crate::generics::LatticeTerminal;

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
fn completing_first_cancels_the_frame_and_completes_late_receivers() {
    let fates = Fates::default();
    let source = SingleUseSource::wrap(Tracked::new(3, &fates));
    source.complete();
    assert!(source.is_complete());
    assert_eq!(
        *fates.lock().unwrap(),
        [(3, Fate::Failed(FrameError::Cancelled.to_string()))]
    );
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
fn a_frame_is_delivered_or_cancelled_exactly_once() {
    use std::sync::Barrier;
    const ROUNDS: u64 = if cfg!(miri) { 20 } else { 10_000 };
    let fates = Fates::default();
    let barrier = Barrier::new(2);
    let sources: Vec<_> = (0..ROUNDS)
        .map(|id| {
            let source = SingleUseSource::wrap(Tracked::new(id, &fates));
            let receiver = TestReceiver::new();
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
    let mut cancelled = 0;
    for (id, (source, receiver)) in sources.iter().enumerate() {
        assert!(source.is_complete());
        assert!(receiver.is_completed());
        let delivered = receiver.received().len();
        let fated = fates
            .lock()
            .unwrap()
            .iter()
            .filter(|(fated, _)| *fated == id as u64)
            .count();
        // Delivered frames are the receiver's to finish: `TestReceiver` drops them unfinished.
        assert_eq!(delivered + fated, 1, "round {id}");
        cancelled += fated;
    }
    assert!(cancelled <= ROUNDS as usize);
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
fn a_pull_that_stops_gives_the_frame_back_and_a_racing_complete_still_cancels_it() {
    use std::sync::Barrier;
    const ROUNDS: u64 = if cfg!(miri) { 10 } else { 5_000 };
    for id in 0..ROUNDS {
        let fates = Fates::default();
        let source = SingleUseSource::wrap(Tracked::new(id, &fates));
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
        assert_eq!(
            *fates.lock().unwrap(),
            [(id, Fate::Failed(FrameError::Cancelled.to_string()))],
            "round {id}: cancelled exactly once"
        );
    }
}

#[test]
fn a_source_dropped_with_its_frame_cancels_it() {
    let fates = Fates::default();
    drop(SingleUseSource::wrap(Tracked::new(5, &fates)));
    assert_eq!(
        *fates.lock().unwrap(),
        [(5, Fate::Failed(FrameError::Cancelled.to_string()))]
    );
}

#[test]
fn a_panicking_stop_condition_cancels_the_frame_and_completes_the_source() {
    let fates = Fates::default();
    let source = SingleUseSource::wrap(Tracked::new(4, &fates));
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    let pulled = catch_unwind(AssertUnwindSafe(|| {
        source.pull(&mut |_| unreachable!(), &mut |_| panic!("stop failed"), 1)
    }));
    assert!(pulled.is_err());
    assert_eq!(
        *fates.lock().unwrap(),
        [(4, Fate::Failed(FrameError::Cancelled.to_string()))],
        "the frame ended once"
    );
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
fn panicking_stop_with_panicking_finalizer_and_on_complete_does_not_abort() {
    struct PanickingFrame {
        finalized: Arc<AtomicBool>,
    }

    impl crate::frames::Frame for PanickingFrame {
        fn do_finally_with_error(frame: crate::frames::TypedFrame<Self>, _error: FrameError) {
            frame.finalized.store(true, Ordering::Release);
            panic!("finalizer failed");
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

    let finalized = Arc::new(AtomicBool::new(false));
    let source = SingleUseSource::wrap(FrameBox::new(
        FrameHeader::new(11),
        PanickingFrame {
            finalized: finalized.clone(),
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
    assert!(finalized.load(Ordering::Acquire));
    assert!(source.is_complete());
    assert!(receiver.completed.load(Ordering::Acquire));
}
