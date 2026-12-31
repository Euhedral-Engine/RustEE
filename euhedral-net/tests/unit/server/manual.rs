use super::super::{HttpServerDetach, SocketHandoff, StopBarrier, StopPolicy};
use euhedral_core::flow_control::LatticeHotSource;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell};
use euhedral_data_structures::queues::MpscQueue;
use euhedral_graph::clock::Clock;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use std::net::TcpListener;
use std::sync::Weak;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::time::{Duration, Instant};

use crate::server::test_support::NoService;
use crate::server::{EuhedralHttpServer, HttpServerConfig};
use crate::station::timeout_tests::Capture;

use super::*;

fn attached(driver: Arc<ServerDriver>, barrier: Arc<StopBarrier>) -> Arc<AttachedDriver> {
    let source = Arc::new(AttachedDriver::fixed(driver, barrier));
    source.state.store(ATTACHED, Ordering::Release);
    source
}

#[test]
fn an_attached_source_retires_after_ordinary_stop_and_last_handle_drop() {
    let driver = ServerDriver::new(AsyncIo::unattached(AsyncIoOptions::default()).unwrap());
    let barrier = StopBarrier::with_driver(0, true);
    driver.add(barrier.clone());
    let source = attached(driver.clone(), barrier.clone());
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
    let driver = ServerDriver::new(AsyncIo::unattached(AsyncIoOptions::default()).unwrap());
    let barrier = StopBarrier::with_driver(0, true);
    let source = attached(driver.clone(), barrier);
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
    let source = attached(driver, barrier.clone());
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

fn live_source() -> (Arc<AttachedDriver>, Arc<LatticeHotSource>) {
    let driver = ServerDriver::new(AsyncIo::unattached(AsyncIoOptions::default()).unwrap());
    let feeder = Arc::new(LatticeHotSource::new());
    driver.add(feeder.clone());
    let source = Arc::new(AttachedDriver::live(
        driver,
        StopBarrier::with_driver(0, true),
    ));
    source.state.store(ATTACHED, Ordering::Release);
    (source, feeder)
}

struct HeldFrame {
    source: Weak<AttachedDriver>,
    executed: Arc<AtomicUsize>,
    finished: Arc<AtomicUsize>,
}

impl Frame for HeldFrame {
    fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
        self.executed
            .fetch_add(header.id_hash() as usize, Ordering::Relaxed);
        Err(FrameError::failed("test failure"))
    }

    fn do_finally(frame: TypedFrame<Self>) {
        assert!(!frame.is_alive());
        assert!(frame.source.upgrade().unwrap().reclaim().is_none());
        frame
            .finished
            .fetch_add(frame.header().id_hash() as usize, Ordering::Relaxed);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _: FrameError) {
        assert!(frame.source.upgrade().unwrap().reclaim().is_none());
        frame
            .finished
            .fetch_add(frame.header().id_hash() as usize, Ordering::Relaxed);
    }
}

#[test]
fn live_detach_waits_for_pulled_and_staged_frames_through_both_finalizers() {
    let (source, feeder) = live_source();
    let (_, producer, mut staged) = MpscQueue::with_pool_and_handles(16, 2);
    source
        .clone()
        .add_downstream(Arc::new(Capture { producer }));
    let executed = Arc::new(AtomicUsize::new(0));
    let finished = Arc::new(AtomicUsize::new(0));
    let frame = |id| {
        FrameBox::new(
            FrameHeader::with_kill_switch(id, Some(Arc::new(AtomicBool::new(false)))),
            HeldFrame {
                source: Arc::downgrade(&source),
                executed: executed.clone(),
                finished: finished.clone(),
            },
        )
    };
    feeder.accept(frame(1));
    let mut direct = None;
    assert_eq!(source.pull(&mut |f| direct = Some(f), &mut |_| false, 1), 1);
    let mut direct = direct.unwrap();
    direct.kill();
    feeder.accept(frame(2));
    source.request(1);
    let pushed = staged.poll().unwrap();
    assert!(pushed.header().is_ordered());
    assert_eq!(pushed.header().routing_hash(), 2);
    assert!(source.pause());
    assert!(source.reclaim().is_none());
    let executor = DefaultExecutor::new();
    executor.run(direct);
    assert_eq!(finished.load(Ordering::Relaxed), 1);
    assert!(source.reclaim().is_none());
    executor.run(pushed);
    assert_eq!(executed.load(Ordering::Relaxed), 2);
    assert_eq!(finished.load(Ordering::Relaxed), 3);
    assert!(source.reclaim().is_some());
    assert!(source.is_complete());
}

fn relay_message(id: u64) -> FrameBox {
    FrameBox::new(
        FrameHeader::new(id),
        DropProbe {
            dropped: Arc::default(),
            executed: Arc::default(),
        },
    )
}

#[test]
fn live_detach_keeps_a_peeked_frame_and_later_arrivals_in_order() {
    let (source, feeder) = live_source();
    feeder.accept(relay_message(4));
    assert_eq!(
        source.pull(
            &mut |_| panic!("the old worker took the held message"),
            &mut |_| {
                assert!(source.pause());
                assert!(source.reclaim().is_none());
                feeder.accept(relay_message(5));
                false
            },
            2,
        ),
        0
    );
    let driver = source.reclaim().unwrap();
    source.complete();
    feeder.accept(relay_message(6));
    assert_eq!(
        source.pull(
            &mut |_| panic!("retired source took work"),
            &mut |_| false,
            3
        ),
        0
    );
    let mut seen = Vec::new();
    driver.visit(3, &mut |frame| seen.push(frame.header().id_hash()));
    assert_eq!(seen, [4, 5, 6]);
}

#[test]
fn live_detach_refuses_a_transfer_after_a_staged_frame_was_discarded() {
    let (source, feeder) = live_source();
    let (_, producer, mut staged) = MpscQueue::with_pool_and_handles(16, 2);
    source
        .clone()
        .add_downstream(Arc::new(Capture { producer }));
    let executed = Arc::new(AtomicUsize::new(0));
    let dropped = Arc::new(AtomicUsize::new(0));
    feeder.accept(FrameBox::new(
        FrameHeader::new(1),
        DropProbe {
            dropped: dropped.clone(),
            executed: executed.clone(),
        },
    ));
    source.request(1);
    assert!(source.pause());
    drop(staged.poll().unwrap());
    assert!(source.interrupted());
    assert!(source.reclaim().is_none());
    assert_eq!(executed.load(Ordering::Relaxed), 0);
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
    source.complete();
    assert!(source.reclaim().is_none());
}

struct PauseOnPush(Weak<AttachedDriver>);

impl LatticeTerminal for PauseOnPush {
    fn add_upstream(&self, _source: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for PauseOnPush {
    fn push(&self, frame: FrameBox) {
        let source = self.0.upgrade().unwrap();
        assert_eq!(frame.header().id_hash(), 7);
        assert!(source.pause());
        DefaultExecutor::new().run(frame);
        assert!(source.reclaim().is_none(), "request is still visiting");
    }

    fn on_error(&self, _: Failure) {}

    fn on_complete(&self) {}
}

#[test]
fn live_detach_stops_a_push_batch_after_the_admitted_frame() {
    let (source, feeder) = live_source();
    source
        .clone()
        .add_downstream(Arc::new(PauseOnPush(Arc::downgrade(&source))));
    feeder.accept(relay_message(7));
    feeder.accept(relay_message(8));
    source.request(2);
    let driver = source.reclaim().unwrap();
    let mut seen = Vec::new();
    driver.visit(2, &mut |frame| seen.push(frame.header().id_hash()));
    assert_eq!(seen, [8]);
}

#[test]
fn live_detach_yields_to_lattice_close_while_paused() {
    let (source, _) = live_source();
    assert!(source.pause());
    source.complete();
    assert!(source.interrupted());
    assert!(source.reclaim().is_none());
    assert!(source.is_complete());
}

#[test]
fn a_failed_live_detach_releases_the_listener_while_the_completion_is_retained() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let mut server = EuhedralHttpServer::serve_manual_with_listener(
        HttpServerConfig::default(),
        listener,
        AsyncIoOptions::default(),
        Clock::wall(),
        NoService,
    )
    .unwrap();
    let barrier = server.handle.inner.barrier.clone();
    let source = Arc::new(AttachedDriver::live(
        server.driver.take().unwrap(),
        barrier.clone(),
    ));
    *barrier.live.enter() = Arc::downgrade(&source);
    source.state.store(ATTACHED, Ordering::Release);

    let mut completion = server.handle().detach_live().unwrap();
    assert!(!completion.is_failed());
    source.complete();
    assert!(completion.is_failed());
    drop(source);

    let rebound = TcpListener::bind(addr).expect("hard close must release the listener");
    assert_eq!(rebound.local_addr().unwrap(), addr);
    assert!(completion.is_failed());
    assert!(completion.try_take().is_none());
}
