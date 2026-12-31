use super::super::{HttpServerDetach, SocketHandoff, StopBarrier, StopPolicy};
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell};
use euhedral_data_structures::queues::MpscQueue;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use std::net::TcpListener;
use std::sync::Weak;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::time::{Duration, Instant};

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

struct RetirementObserver {
    completion: SourceCell<Option<HttpServerDetach>>,
    reclaimed_in_notification: AtomicBool,
}

impl LatticeTerminal for RetirementObserver {
    fn add_upstream(&self, _source: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for RetirementObserver {
    fn push(&self, _frame: FrameBox) {}

    fn on_error(&self, _error: Failure) {}

    fn on_complete(&self) {
        let reclaimed = self
            .completion
            .enter()
            .as_mut()
            .unwrap()
            .try_take()
            .is_some();
        self.reclaimed_in_notification
            .store(reclaimed, Ordering::Relaxed);
    }
}

#[test]
fn reclaiming_a_legacy_listener_waits_for_downstream_retirement() {
    for hard_close in [false, true] {
        let barrier = StopBarrier::new(0);
        let sockets = Arc::new(SocketHandoff::default());
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let peer = TcpStream::connect(addr).unwrap();
        let (client, _) = listener.accept().unwrap();
        sockets.save_accepted_tcp(client);
        sockets.save_tcp(listener);
        assert!(barrier.begin_detach(&sockets, StopPolicy::default(), Instant::now()));

        let observer = Arc::new(RetirementObserver {
            completion: SourceCell::new(Some(HttpServerDetach {
                barrier: barrier.clone(),
                sockets,
                expected_tcp: true,
                expected_udp: false,
            })),
            reclaimed_in_notification: AtomicBool::new(true),
        });
        barrier.clone().add_downstream(observer.clone());
        if hard_close {
            barrier.complete();
        } else {
            barrier.release_start_sentinel();
        }

        let mut completion = observer.completion.enter().take().unwrap();
        assert!(!observer.reclaimed_in_notification.load(Ordering::Relaxed));
        assert_eq!(completion.is_failed(), hard_close);
        if hard_close {
            assert!(completion.try_take().is_none());
            peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
            assert_eq!(
                peer.peek(&mut [0])
                    .expect("hard close never released the accepted client"),
                0
            );
            drop(completion);
        } else {
            let mut reclaimed = completion.try_take().unwrap();
            let saved = reclaimed.take_accepted_tcp().unwrap();
            assert_eq!(saved.peer_addr().unwrap(), peer.local_addr().unwrap());
            assert_eq!(reclaimed.tcp.unwrap().local_addr().unwrap(), addr);
        }
    }
}
