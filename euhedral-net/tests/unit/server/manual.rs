use super::super::StopBarrier;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::LatticeSource;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use std::sync::Weak;
use std::sync::atomic::{AtomicBool, AtomicUsize};

use crate::station::timeout_tests::Capture;

use super::*;

#[test]
fn an_attached_source_retires_after_ordinary_stop_and_last_handle_drop() {
    let driver = ServerDriver::new(AsyncIo::unattached(AsyncIoOptions::default()).unwrap());
    let barrier = StopBarrier::with_driver(0, true);
    driver.add(barrier.clone());
    let source = Arc::new(AttachedDriver {
        driver: driver.clone(),
        barrier: barrier.clone(),
        downstream: DownstreamSlot::new(),
        state: AtomicU8::new(ATTACHED),
    });
    let (_, producer, _) = MpscQueue::with_pool_and_handles(16, 2);
    source
        .clone()
        .add_downstream(Arc::new(Capture { producer }));
    assert!(barrier.begin_stop());
    barrier.intake_done();
    barrier.component_done();
    source.request(1);
    assert!(!source.is_complete());

    barrier.mark_handle_dropped();
    source.request(1);
    assert!(source.is_complete());
    assert!(driver.io.is_complete());
}

struct DropProbe {
    dropped: Arc<AtomicUsize>,
    executed: Arc<AtomicUsize>,
}

impl Frame for DropProbe {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.executed.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }
}

impl Drop for DropProbe {
    fn drop(&mut self) {
        self.dropped.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn hard_closing_inside_a_pull_releases_its_peeked_callback() {
    let barrier = StopBarrier::new(0);
    let dropped = Arc::new(AtomicUsize::new(0));
    let executed = Arc::new(AtomicUsize::new(0));
    let probe = || {
        FrameBox::new(
            FrameHeader::new(0),
            DropProbe {
                dropped: dropped.clone(),
                executed: executed.clone(),
            },
        )
    };
    barrier.register_intake_waiter(probe());
    barrier.register_waiter(probe());
    assert!(barrier.begin_stop());
    barrier.release_start_sentinel();

    assert_eq!(
        barrier.pull(
            &mut |_| panic!("the stop predicate kept the frame"),
            &mut |_| {
                barrier.complete();
                barrier.register_intake_waiter(probe());
                true
            },
            1,
        ),
        0
    );

    assert!(barrier.is_complete());
    assert!(barrier.is_intake_closed());
    assert_eq!(dropped.load(Ordering::Relaxed), 3);
    assert_eq!(executed.load(Ordering::Relaxed), 0);
}

#[test]
fn hard_closing_the_relay_releases_peeked_and_late_frames() {
    use euhedral_core::flow_control::LatticeHotSource;

    let driver = ServerDriver::new(AsyncIo::unattached(AsyncIoOptions::default()).unwrap());
    let barrier = StopBarrier::with_driver(0, true);
    let source = Arc::new(AttachedDriver {
        driver: driver.clone(),
        barrier,
        downstream: DownstreamSlot::new(),
        state: AtomicU8::new(ATTACHED),
    });
    let feeder = Arc::new(LatticeHotSource::new());
    driver.add(feeder.clone());
    let dropped = Arc::new(AtomicUsize::new(0));
    let executed = Arc::new(AtomicUsize::new(0));
    let probe = || {
        FrameBox::new(
            FrameHeader::new(0),
            DropProbe {
                dropped: dropped.clone(),
                executed: executed.clone(),
            },
        )
    };
    feeder.accept(probe());
    feeder.accept(probe());

    assert_eq!(
        source.pull(
            &mut |_| panic!("the stop predicate kept the frame"),
            &mut |_| {
                source.complete();
                feeder.accept(probe());
                true
            },
            1,
        ),
        0
    );

    assert!(source.is_complete());
    assert_eq!(dropped.load(Ordering::Relaxed), 3);
    assert_eq!(executed.load(Ordering::Relaxed), 0);
}

struct ReenterClose {
    source: Weak<AttachedDriver>,
    premature: Arc<AtomicBool>,
}

impl Frame for ReenterClose {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        Ok(())
    }
}

impl Drop for ReenterClose {
    fn drop(&mut self) {
        let source = self.source.upgrade().unwrap();
        source.complete();
        self.premature
            .store(source.is_complete(), Ordering::Relaxed);
    }
}

#[test]
fn reentrant_completion_waits_for_the_hard_close_owner_to_finish() {
    let driver = ServerDriver::new(AsyncIo::unattached(AsyncIoOptions::default()).unwrap());
    let barrier = StopBarrier::with_driver(0, true);
    let source = Arc::new(AttachedDriver {
        driver,
        barrier: barrier.clone(),
        downstream: DownstreamSlot::new(),
        state: AtomicU8::new(ATTACHED),
    });
    let premature = Arc::new(AtomicBool::new(true));
    barrier.register_intake_waiter(FrameBox::new(
        FrameHeader::new(0),
        ReenterClose {
            source: Arc::downgrade(&source),
            premature: premature.clone(),
        },
    ));

    source.complete();

    assert!(!premature.load(Ordering::Relaxed));
    assert!(source.is_complete());
}
