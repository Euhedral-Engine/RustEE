use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::clock::Clock;
use euhedral_net_test_util::TestReceiver;

use super::*;
use crate::client::delivery::direct_delivery;
use crate::client::range::RangeOutcome;
#[cfg(feature = "http2")]
use crate::client::retry::RetryDecision;
use crate::message::{HeaderList, ResponseHead};
use crate::piece::{Piece, PieceChain};
use crate::station::ReadyQueue;

mod euhedral_net_test_util {
    use super::*;
    use euhedral_core::generics::SourceCell;
    use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};

    pub(super) struct TestReceiver {
        tx: Producer<FrameBox, Multi>,
        rx: SourceCell<Consumer<FrameBox, Single>>,
        completed: AtomicBool,
    }

    impl TestReceiver {
        pub(super) fn new() -> Arc<Self> {
            let q = MpscQueue::<FrameBox>::with_pool(16, 2);
            Arc::new(Self {
                tx: q.producer(),
                rx: SourceCell::new(q.consumer()),
                completed: AtomicBool::new(false),
            })
        }

        pub(super) fn pop_all(&self) -> Vec<FrameBox> {
            let mut rx = self.rx.enter();
            let mut out = Vec::new();
            while let Some(frame) = rx.poll() {
                out.push(frame);
            }
            out
        }

        pub(super) fn is_completed(&self) -> bool {
            self.completed.load(Ordering::Acquire)
        }
    }

    impl LatticeTerminal for TestReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for TestReceiver {
        fn push(&self, frame: FrameBox) {
            let _ = self.tx.offer(frame);
        }

        fn on_complete(&self) {
            self.completed.store(true, Ordering::Release);
        }

        fn on_error(&self, _error: Failure) {}
    }
}

struct TaggedFrame {
    tag: usize,
    log: Arc<AtomicUsize>,
    drops: Option<Arc<AtomicUsize>>,
    _hold_cancel: Option<CancelHandle>,
}

impl TaggedFrame {
    fn ordered(id_hash: u64, tag: usize, log: Arc<AtomicUsize>) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(id_hash),
            Self {
                tag,
                log,
                drops: None,
                _hold_cancel: None,
            },
        )
    }

    fn unordered(seed: u64, tag: usize, log: Arc<AtomicUsize>) -> FrameBox {
        let mut header = FrameHeader::new(0x5441_4747_4544_0001);
        header.randomize_hash(seed.wrapping_add(1));
        FrameBox::new(
            header,
            Self {
                tag,
                log,
                drops: None,
                _hold_cancel: None,
            },
        )
    }

    fn with_drop_guard(seed: u64, drops: Arc<AtomicUsize>, cancel: CancelHandle) -> FrameBox {
        let mut header = FrameHeader::new(0x5441_4747_4544_0002);
        header.randomize_hash(seed.wrapping_add(1));
        FrameBox::new(
            header,
            Self {
                tag: 0,
                log: Arc::new(AtomicUsize::new(0)),
                drops: Some(drops),
                _hold_cancel: Some(cancel),
            },
        )
    }
}

impl Frame for TaggedFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.log.fetch_add(self.tag, Ordering::AcqRel);
        Ok(())
    }
}

impl Drop for TaggedFrame {
    fn drop(&mut self) {
        if let Some(d) = &self.drops {
            d.fetch_add(1, Ordering::AcqRel);
        }
    }
}

#[test]
fn client_stop_source_pull_honors_stop_and_request_drains_both_queues_before_completing() {
    let stop_source = ClientStopSource::new();
    let receiver = TestReceiver::new();
    Arc::clone(&stop_source).add_downstream(receiver.clone());

    let sink = stop_source.cancel_sink();
    let log = Arc::new(AtomicUsize::new(0));

    // Queue an ordered cancel waiter (id_hash = 42) and a stop waiter (unordered).
    assert!(
        sink.offer(TaggedFrame::ordered(42, 10, Arc::clone(&log)))
            .is_ok()
    );
    stop_source.register_stop_waiter(TaggedFrame::unordered(7, 20, Arc::clone(&log)));

    // Before `done == true`, pull skips the ordered cancel frame when `stop` rejects ordered
    // frames and does not touch `stop_waiters`.
    let mut pulled = Vec::new();
    let n = stop_source.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 4);
    assert_eq!(n, 0);
    assert!(pulled.is_empty());

    // Mark both components done and drop handles -> `stop_waiters` opens and closing begins,
    // but downstream must NOT complete while either queue still holds frames.
    assert!(stop_source.begin_stop());
    stop_source.component_done();
    stop_source.component_done();
    stop_source.mark_handle_dropped();
    assert!(!receiver.is_completed());
    assert!(!stop_source.is_complete());

    // Now `pull` stopping on ordered frames still retains the peeked ordered cancel frame AND
    // pulls the unordered stop waiter directly.
    let n = stop_source.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 4);
    assert_eq!(n, 1);
    assert_eq!(pulled.len(), 1);
    // Ordered cancel frame is still peeked -> source must NOT have completed yet.
    assert!(!receiver.is_completed());
    assert!(!stop_source.is_complete());

    // `request(demand)` drains the retained ordered cancel frame via `fast_receiver()` and then
    // completes downstream cleanly once both queues are empty.
    stop_source.request(4);
    assert!(receiver.is_completed());
    assert!(stop_source.is_complete());

    let pushed = receiver.pop_all();
    assert_eq!(pushed.len(), 1);
    let exec = DefaultExecutor::new();
    for frame in pulled.into_iter().chain(pushed) {
        exec.run(frame);
    }
    assert_eq!(log.load(Ordering::Acquire), 30);
}

#[test]
fn cancel_handle_weak_ready_sink_has_no_reference_cycle_on_immediate_complete() {
    let stop_source = ClientStopSource::new();
    let receiver = TestReceiver::new();
    Arc::clone(&stop_source).add_downstream(receiver.clone());

    let sink = stop_source.cancel_sink();
    let token = StreamToken::new(0, 1);
    let kill = Arc::new(AtomicBool::new(false));
    let cancel = CancelHandle::with_control(token, kill, None, None, Some(sink));

    let drops = Arc::new(AtomicUsize::new(0));
    // Frame holds a clone of `CancelHandle` (which holds `WeakReadySink`). Register and trigger
    // so the frame sits undrained inside `cancel_waiters`.
    let frame = TaggedFrame::with_drop_guard(99, Arc::clone(&drops), cancel.clone());
    assert!(cancel.on_cancel(frame).is_ok());
    cancel.cancel();

    // Immediately complete and drop the stop source without draining. Because `CancelHandle`
    // holds a `WeakReadySink` (not `Arc<ReadyQueue>`), the undrained frame must drop cleanly.
    stop_source.complete();
    assert!(receiver.is_completed());
    drop(stop_source);
    assert_eq!(
        drops.load(Ordering::Acquire),
        1,
        "undrained cancel frame must drop cleanly with zero reference cycle"
    );

    // Subsequent registrations after drop refuse cleanly without panicking.
    let extra_drops = Arc::new(AtomicUsize::new(0));
    let extra = TaggedFrame::with_drop_guard(100, Arc::clone(&extra_drops), cancel.clone());
    let refused = cancel.on_cancel(extra);
    assert!(refused.is_err());
    drop(refused);
    assert_eq!(extra_drops.load(Ordering::Acquire), 1);
}

#[test]
fn client_conn_source_pull_retains_peeked_and_request_drains_ordered_and_unordered() {
    let stop_source = ClientStopSource::new();
    let idle_stale = Arc::new(AtomicBool::new(false));
    let conn = ClientConnSource::<NoRetryPolicy>::new(
        1,
        Arc::new(ClientConfig::default()),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Clock::wall(),
        Weak::new(),
        Arc::clone(&stop_source),
        idle_stale,
        Timeouts::with_capacity(1).unwrap(),
    );
    let receiver = TestReceiver::new();
    Arc::clone(&conn).add_downstream(receiver.clone());

    let log = Arc::new(AtomicUsize::new(0));
    // Emit one unordered frame, then one ordered frame, then another unordered frame.
    assert!(
        conn.station()
            .ready()
            .offer(TaggedFrame::unordered(1, 1, Arc::clone(&log)))
            .is_ok()
    );
    assert!(
        conn.station()
            .ready()
            .offer(TaggedFrame::ordered(77, 2, Arc::clone(&log)))
            .is_ok()
    );
    assert!(
        conn.station()
            .ready()
            .offer(TaggedFrame::unordered(2, 4, Arc::clone(&log)))
            .is_ok()
    );

    // `pull` stopping on ordered frames pulls only the first unordered frame and retains the
    // ordered frame at the head (`peeked`).
    let mut pulled = Vec::new();
    let n = conn.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(n, 1);

    // Second `pull` stopping on ordered frames sees the retained ordered frame and returns 0.
    let n2 = conn.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(n2, 0);

    // `request(8)` drains BOTH the retained ordered frame and the trailing unordered frame.
    conn.request(8);
    let pushed = receiver.pop_all();
    assert_eq!(pushed.len(), 2);

    let exec = DefaultExecutor::new();
    for frame in pulled.into_iter().chain(pushed) {
        exec.run(frame);
    }
    assert_eq!(log.load(Ordering::Acquire), 7);

    conn.complete();
    assert!(conn.is_complete());
    assert!(receiver.is_completed());
}

struct RecordingHandler {
    events: Arc<AtomicUsize>,
    interim_count: Arc<AtomicUsize>,
}

impl ClientResponseHandler for RecordingHandler {
    fn on_interim_head(&mut self, _head: ResponseHead) {
        self.interim_count.fetch_add(1, Ordering::AcqRel);
    }

    fn on_head(
        &mut self,
        _head: ResponseHead,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        self.events.fetch_add(1, Ordering::AcqRel);
        Ok(())
    }

    fn on_pieces(
        &mut self,
        _pieces: PieceChain,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        self.events.fetch_add(10, Ordering::AcqRel);
        Ok(())
    }

    fn on_complete(
        &mut self,
        _trailers: Option<HeaderList>,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        self.events.fetch_add(100, Ordering::AcqRel);
        Ok(())
    }

    fn on_error(&mut self, _error: NetError) {
        self.events.fetch_add(1000, Ordering::AcqRel);
    }
}

#[test]
fn direct_ready_delivery_skips_stale_interim_after_head_and_runs_ordered_events() {
    let events = Arc::new(AtomicUsize::new(0));
    let interim_count = Arc::new(AtomicUsize::new(0));
    let handler = RecordingHandler {
        events: Arc::clone(&events),
        interim_count: Arc::clone(&interim_count),
    };
    let kill = Arc::new(AtomicBool::new(false));
    let cancel =
        CancelHandle::with_control(StreamToken::new(0, 5), Arc::clone(&kill), None, None, None);
    let mut delivery = direct_delivery(handler, 0xABCD, kill, cancel);

    // Emit pre-redirect interim into ready_a, then final head/pieces/complete into ready_b.
    let ready_a = ReadyQueue::new();
    let ready_b = ReadyQueue::new();
    delivery.deliver(
        ClientResponseEvent::InterimHead(ResponseHead::new(103)),
        &ready_a,
    );
    delivery.deliver(
        ClientResponseEvent::Head {
            head: ResponseHead::new(200),
            range_outcome: RangeOutcome::NotRequested,
        },
        &ready_b,
    );
    delivery.deliver(
        ClientResponseEvent::Pieces(PieceChain::single(Piece::from_static(b"hi"))),
        &ready_b,
    );
    delivery.deliver(ClientResponseEvent::Complete { trailers: None }, &ready_b);

    // Execute ready_b's Head first, then simulate late stale InterimHead from ready_a, then rest.
    let mut b_frames = Vec::new();
    ready_b.pull_items(&mut |f| b_frames.push(f), &mut |_| false, 8);
    let mut a_frames = Vec::new();
    ready_a.pull_items(&mut |f| a_frames.push(f), &mut |_| false, 8);
    assert_eq!(b_frames.len(), 3);
    assert_eq!(a_frames.len(), 1);

    let exec = DefaultExecutor::new();
    let mut b_iter = b_frames.into_iter();
    exec.run(b_iter.next().unwrap()); // Head -> sets head_seen = true
    exec.run(a_frames.pop().unwrap()); // Stale InterimHead -> skipped!
    exec.run(b_iter.next().unwrap()); // Pieces
    exec.run(b_iter.next().unwrap()); // Complete

    assert_eq!(interim_count.load(Ordering::Acquire), 0);
    assert_eq!(events.load(Ordering::Acquire), 111);
}

#[test]
fn buffered_source_delivery_buffers_and_flushes_on_capacity_free() {
    let source = ClientResponseSource::new(StreamToken::new(0, 9), NonZeroUsize::new(1).unwrap());
    let mut delivery = raw_source_delivery(0x1234, Arc::clone(&source), None);
    let unused_ready = ReadyQueue::new();

    delivery.deliver(
        ClientResponseEvent::Head {
            head: ResponseHead::new(200),
            range_outcome: RangeOutcome::NotRequested,
        },
        &unused_ready,
    );
    assert!(delivery.is_backpressured());
    assert!(!delivery.has_pending());

    delivery.deliver(
        ClientResponseEvent::Pieces(PieceChain::single(Piece::from_static(b"body"))),
        &unused_ready,
    );
    delivery.deliver(
        ClientResponseEvent::Complete { trailers: None },
        &unused_ready,
    );
    assert!(delivery.has_pending());

    let mut pulled = Vec::new();
    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 1);
    assert!(!delivery.flush_pending());
    assert!(delivery.has_pending());

    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 1);
    assert!(delivery.flush_pending());
    assert!(!delivery.has_pending());

    assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 1);
    assert_eq!(pulled.len(), 3);
    assert!(source.is_complete());
}

#[test]
fn client_coordinator_pull_retains_peeked_and_request_drains_ordered_and_unordered() {
    let stop_source = ClientStopSource::new();
    let cfg = Arc::new(ClientConfig::default());
    let pool = ConnectionPool::new(cfg.pool).expect("pool");
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        cfg,
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        Clock::wall(),
        None,
        None,
        pool,
        Arc::clone(&stop_source),
        crate::timeouts::Timeouts::new(),
    );
    let receiver = TestReceiver::new();
    Arc::clone(&coord).add_downstream(receiver.clone());

    let log = Arc::new(AtomicUsize::new(0));
    assert!(
        coord
            .station()
            .ready()
            .offer(TaggedFrame::unordered(11, 1, Arc::clone(&log)))
            .is_ok()
    );
    assert!(
        coord
            .station()
            .ready()
            .offer(TaggedFrame::ordered(88, 2, Arc::clone(&log)))
            .is_ok()
    );
    assert!(
        coord
            .station()
            .ready()
            .offer(TaggedFrame::unordered(12, 4, Arc::clone(&log)))
            .is_ok()
    );

    let mut pulled = Vec::new();
    assert_eq!(
        coord.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8),
        1
    );
    assert_eq!(
        coord.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8),
        0
    );

    coord.request(8);
    let pushed = receiver.pop_all();
    assert_eq!(pushed.len(), 2);

    let exec = DefaultExecutor::new();
    for frame in pulled.into_iter().chain(pushed) {
        exec.run(frame);
    }
    assert_eq!(log.load(Ordering::Acquire), 7);

    coord.complete();
    assert!(coord.is_complete());
    assert!(receiver.is_completed());
}

struct ErrorCountingHandler {
    stopped_errors: Arc<AtomicUsize>,
    other_errors: Arc<AtomicUsize>,
}

impl ClientResponseHandler for ErrorCountingHandler {
    fn on_head(
        &mut self,
        _head: ResponseHead,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        Ok(())
    }

    fn on_pieces(
        &mut self,
        _pieces: PieceChain,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        Ok(())
    }

    fn on_complete(
        &mut self,
        _trailers: Option<HeaderList>,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        Ok(())
    }

    fn on_error(&mut self, error: NetError) {
        if matches!(error, NetError::ClientStopped) {
            self.stopped_errors.fetch_add(1, Ordering::AcqRel);
        } else {
            self.other_errors.fetch_add(1, Ordering::AcqRel);
        }
    }
}

fn make_pending_call(
    call_id: u64,
    addr: SocketAddr,
    stopped_errors: Arc<AtomicUsize>,
    other_errors: Arc<AtomicUsize>,
) -> CallState {
    use crate::message::{Authority, Method};
    use std::time::Instant;

    let kill = Arc::new(AtomicBool::new(false));
    let cancel = CancelHandle::with_control(
        StreamToken::new(0, call_id as u32),
        Arc::clone(&kill),
        None,
        None,
        None,
    );
    let request = RequestHead::new(Method::Get, Piece::from_static(b"/test"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    CallState {
        call_id,
        method: CommunicationMethod::SingleResponse,
        request,
        body: PieceChain::empty(),
        options: CallOptions::default().with_explicit_addr(addr),
        cancel_handle: cancel.clone(),
        outbound_rx: None,
        byte_budget: None,
        conn_info: None,
        delivery: direct_delivery(
            ErrorCountingHandler {
                stopped_errors,
                other_errors,
            },
            call_id ^ 0x55AA,
            kill,
            cancel,
        ),
        started_at: Instant::now(),
        deadline_at: None,
        attempt: 1,
        redirect_hops: 0,
        interim_seen: 0,
        body_replayable: true,
        bytes_committed_to_wire: false,
        head_delivered: false,
        #[cfg(any(feature = "http2", feature = "http3"))]
        deferred_recv_credit_bytes: 0,
    }
}

#[test]
fn buffered_source_delivery_abort_on_stop_completes_undrained_source() {
    let source = ClientResponseSource::new(StreamToken::new(0, 12), NonZeroUsize::new(1).unwrap());
    let mut delivery = raw_source_delivery(0x5678, Arc::clone(&source), None);
    let unused_ready = ReadyQueue::new();

    delivery.deliver(
        ClientResponseEvent::Head {
            head: ResponseHead::new(200),
            range_outcome: RangeOutcome::NotRequested,
        },
        &unused_ready,
    );
    delivery.deliver(
        ClientResponseEvent::Pieces(PieceChain::single(Piece::from_static(b"chunk"))),
        &unused_ready,
    );
    delivery.deliver(
        ClientResponseEvent::Complete { trailers: None },
        &unused_ready,
    );
    assert!(delivery.has_pending());
    assert!(!source.is_complete());

    // Without downstream ever draining, `abort_on_stop` must complete the source and drop pending.
    delivery.abort_on_stop();
    assert!(!delivery.has_pending());
    assert!(source.is_complete());
}

#[cfg(any(feature = "http2", feature = "http3"))]
fn drive_frames(source: &dyn LatticeSource, receiver: &TestReceiver, demand: u64) {
    source.request(demand);
    let exec = DefaultExecutor::new();
    for frame in receiver.pop_all() {
        exec.run(frame);
    }
}

#[cfg(feature = "http2")]
struct RetryImmediately;

#[cfg(feature = "http2")]
impl RetryPolicy for RetryImmediately {
    fn decide(&self, _: &RetryContext<'_>) -> RetryDecision {
        RetryDecision::Retry {
            delay: Duration::ZERO,
            header_updates: None,
        }
    }
}

#[cfg(feature = "http2")]
fn timer_test_coordinator<P: RetryPolicy>(
    retry_policy: P,
    timer_limit: usize,
) -> (Arc<ClientCoordinator<P>>, Arc<TestReceiver>, PoolKey) {
    use crate::message::Authority;
    use euhedral_graph::testing::StepClock;

    let mut cfg = ClientConfig::with_retry_policy(retry_policy);
    cfg.pool.max_connections_per_origin = 1;
    cfg.pool.max_idle_per_origin = 1;
    cfg.max_call_timers = Some(timer_limit);
    let pool = ConnectionPool::new(cfg.pool).unwrap();
    let coord = ClientCoordinator::new(
        Arc::new(cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        Clock::stepped(StepClock::new()),
        None,
        None,
        pool,
        ClientStopSource::new(),
        Timeouts::with_capacity(timer_limit).unwrap(),
    );
    let rx = TestReceiver::new();
    Arc::clone(&coord).add_downstream(rx.clone());
    let key = PoolKey::from_authority(
        Scheme::Http,
        &Authority::parse_static("localhost").unwrap(),
        Default::default(),
        AlpnPreference::Http1Only,
    );
    (coord, rx, key)
}

#[cfg(feature = "http2")]
fn timer_test_request(
    call_id: u64,
    deadline: Option<Duration>,
    errors: Arc<AtomicUsize>,
) -> NewCallRequest {
    let addr = SocketAddr::from(([127, 0, 0, 1], 80));
    let CallState {
        method,
        request,
        body,
        options,
        cancel_handle,
        delivery,
        ..
    } = make_pending_call(call_id, addr, Arc::new(AtomicUsize::new(0)), errors);
    NewCallRequest {
        call_id,
        method,
        request,
        body,
        options: CallOptions {
            deadline,
            ..options.with_alpn(AlpnPreference::Http1Only)
        },
        cancel_handle,
        delivery,
        outbound_rx: None,
        byte_budget: None,
        conn_info: None,
    }
}

#[cfg(feature = "http2")]
#[test]
fn an_admitted_call_keeps_its_unarmed_retry_slot_until_terminal() {
    let (coord, rx, key) = timer_test_coordinator(RetryImmediately, 2);
    let denied = Arc::new(AtomicUsize::new(0));
    let deadline = Some(Duration::from_secs(32));
    {
        let mut state = coord.state.enter();
        let H1AcquireOutcome::ConnectNew(permit) =
            state
                .pool
                .acquire_h1(&key, coord.station.now(), |_| false, |_| {})
        else {
            panic!("pool must grant its only connection");
        };
        coord.on_start_call(
            &mut state,
            timer_test_request(1, deadline, Arc::new(AtomicUsize::new(0))),
        );
        assert!(matches!(
            state.pending_calls[&1].phase,
            PendingPhase::WaitingForPool { .. }
        ));
        assert_eq!(state.reserved_timer_slots, 2);
        coord.on_start_call(&mut state, timer_test_request(2, None, Arc::clone(&denied)));
        assert!(!state.pending_calls.contains_key(&2));
        assert_eq!(coord.counters.calls_started(), 1);
        assert_eq!(state.pool.total_connections(), 1);
        assert_eq!(state.pool.pending_waiters(&key), 1);
        coord.cancel_pending_call(&mut state, 1, NetError::Canceled);
        assert_eq!(state.reserved_timer_slots, 0);
        coord.on_start_call(
            &mut state,
            timer_test_request(3, deadline, Arc::new(AtomicUsize::new(0))),
        );
        assert!(matches!(
            state.pending_calls[&3].phase,
            PendingPhase::WaitingForPool { .. }
        ));
        assert_eq!(state.reserved_timer_slots, 2);
        coord.cancel_pending_call(&mut state, 3, NetError::Canceled);
        state.pool.abort_connect(permit).unwrap();
    }
    drive_frames(coord.as_ref(), &rx, 16);
    assert_eq!(denied.load(Ordering::Acquire), 1);
}

#[cfg(feature = "http2")]
#[test]
fn streaming_calls_reserve_delayed_retry_capacity_when_redirects_can_drop_the_body() {
    check_streaming_call_timer_admission(RetryImmediately, 1, 1, false);
    check_streaming_call_timer_admission(RetryImmediately, 0, 1, true);
    check_streaming_call_timer_admission(NoRetryPolicy, 1, 1, true);
    check_streaming_call_timer_admission(RetryImmediately, 1, 2, true);
}

#[cfg(feature = "http2")]
fn check_streaming_call_timer_admission<P: RetryPolicy>(
    retry_policy: P,
    max_redirects: usize,
    timer_limit: usize,
    accepted: bool,
) {
    use crate::client::RedirectConfig;

    let (coord, rx, key) = timer_test_coordinator(retry_policy, timer_limit);
    let errors = Arc::new(AtomicUsize::new(0));
    let call_id = 1;
    let mut req = timer_test_request(call_id, Some(Duration::from_secs(32)), Arc::clone(&errors));
    req.method = CommunicationMethod::Bidi;
    req.options = req.options.with_redirect(RedirectConfig {
        max_redirects,
        ..RedirectConfig::default()
    });
    {
        let mut state = coord.state.enter();
        let H1AcquireOutcome::ConnectNew(permit) =
            state
                .pool
                .acquire_h1(&key, coord.station.now(), |_| false, |_| {})
        else {
            panic!("pool must grant its only connection");
        };
        coord.on_start_call(&mut state, req);
        assert_eq!(coord.counters.calls_started(), u64::from(accepted));
        assert_eq!(state.pool.pending_waiters(&key), usize::from(accepted));
        assert_eq!(state.pool.total_connections(), 1);
        assert_eq!(state.pending_calls.contains_key(&call_id), accepted);
        assert_eq!(
            state.reserved_timer_slots,
            timer_limit * usize::from(accepted)
        );
        if accepted {
            assert!(!state.pending_calls[&call_id].call.body_replayable);
            assert_eq!(state.call_timers[&call_id].delayed_retry, timer_limit == 2);
            coord.cancel_pending_call(&mut state, call_id, NetError::Canceled);
        }
        assert_eq!(state.reserved_timer_slots, 0);
        state.pool.abort_connect(permit).unwrap();
    }
    drive_frames(coord.as_ref(), &rx, 16);
    assert_eq!(errors.load(Ordering::Acquire), 1);
}

#[cfg(feature = "http2")]
#[test]
fn first_h2_send_failure_retries_after_valid_activation() {
    check_first_h2_send_failure(true);
}

#[cfg(feature = "http2")]
#[test]
fn first_h2_send_failure_does_not_retry_a_refused_activation() {
    check_first_h2_send_failure(false);
}

#[cfg(feature = "http2")]
fn check_first_h2_send_failure(valid: bool) {
    use crate::message::Authority;
    use euhedral_io::AsyncIoOptions;

    let mut cfg = ClientConfig::with_retry_policy(RetryImmediately);
    cfg.pool.max_connections_per_origin = 1;
    cfg.pool.max_idle_per_origin = 1;
    let cfg = Arc::new(cfg);
    let counters = Arc::new(ClientCounters::new());
    let stop = ClientStopSource::new();
    let io = AsyncIo::unattached(AsyncIoOptions {
        positional_io: true,
        ..Default::default()
    })
    .unwrap();
    let clock = Clock::wall();
    let coord = ClientCoordinator::new(
        Arc::clone(&cfg),
        Arc::clone(&counters),
        Weak::new(),
        Arc::downgrade(&io),
        clock.clone(),
        None,
        None,
        ConnectionPool::new(cfg.pool).unwrap(),
        Arc::clone(&stop),
        crate::timeouts::Timeouts::new(),
    );
    let coord_rx = TestReceiver::new();
    Arc::clone(&coord).add_downstream(coord_rx.clone());
    let stale = Arc::new(AtomicBool::new(false));
    stop.add_component();
    let conn = ClientConnSource::new(
        5,
        Arc::clone(&cfg),
        Arc::clone(&counters),
        Arc::downgrade(&io),
        clock,
        Arc::downgrade(&coord),
        stop,
        Arc::clone(&stale),
        Timeouts::with_capacity(1).unwrap(),
    );
    let conn_rx = TestReceiver::new();
    Arc::clone(&conn).add_downstream(conn_rx.clone());
    let addr = SocketAddr::from(([127, 0, 0, 1], 8080));
    let key = PoolKey::from_authority(
        Scheme::Http,
        &Authority::parse_static("localhost").unwrap(),
        Default::default(),
        AlpnPreference::Http2Only,
    );
    let mut other = ConnectionPool::new(cfg.pool).unwrap();
    {
        let mut state = coord.state.enter();
        let issuing_pool = if valid { &mut state.pool } else { &mut other };
        let MuxAcquireOutcome::ConnectNew(permit) =
            issuing_pool.acquire_mux_stream(&key, coord.station.now(), |_| {})
        else {
            panic!("pool must grant its first permit");
        };
        state.live_tcp_conns.insert(
            5,
            LiveTcpConn {
                source: Arc::clone(&conn),
                pool_key: key,
                idle_stale: stale,
                connect_permit: Some(permit),
                h1_active: None,
                mux_id: None,
                h2_leases: BTreeMap::new(),
            },
        );
        state.active_routes.insert(
            9,
            ActiveRoute::Tcp {
                conn_id: 5,
                addrs: vec![addr],
            },
        );
    }

    let stopped = Arc::new(AtomicUsize::new(0));
    let failed = Arc::new(AtomicUsize::new(0));
    let mut call = make_pending_call(9, addr, Arc::clone(&stopped), Arc::clone(&failed));
    call.options = call.options.with_alpn(AlpnPreference::Http2Only);
    super::super::conn::tests::finish_h2_handshake(&conn, call);
    for _ in 0..3 {
        drive_frames(coord.as_ref(), &coord_rx, 16);
        drive_frames(conn.as_ref(), &conn_rx, 16);
    }
    let state = coord.state.enter();
    assert_eq!(counters.retries_attempted(), u64::from(valid));
    assert_eq!(
        failed.load(Ordering::Acquire) + stopped.load(Ordering::Acquire),
        1
    );
    if !valid {
        assert_eq!(failed.load(Ordering::Acquire), 1);
    }
    assert_eq!(state.pool.total_connections(), 0);
    assert!(!state.active_routes.contains_key(&9));
}

#[test]
fn tcp_activation_refusal_closes_the_transport_and_fails_a_returned_call_once() {
    use crate::message::Authority;

    let cfg = Arc::new(ClientConfig::default());
    let counters = Arc::new(ClientCounters::new());
    let stop_source = ClientStopSource::new();
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        Arc::clone(&cfg),
        Arc::clone(&counters),
        Weak::new(),
        Weak::new(),
        Clock::wall(),
        None,
        None,
        ConnectionPool::new(cfg.pool).unwrap(),
        Arc::clone(&stop_source),
        crate::timeouts::Timeouts::new(),
    );
    let coord_rx = TestReceiver::new();
    Arc::clone(&coord).add_downstream(coord_rx.clone());
    let addr = SocketAddr::from(([127, 0, 0, 1], 8080));
    let key = PoolKey::from_authority(
        Scheme::Http,
        &Authority::parse_static("localhost").unwrap(),
        Default::default(),
        AlpnPreference::Http1Only,
    );
    let mut other = ConnectionPool::<PoolConnRef>::new(cfg.pool).unwrap();
    let stopped = Arc::new(AtomicUsize::new(0));
    let failed = Arc::new(AtomicUsize::new(0));
    let now = coord.station.now();
    let idle_stale = Arc::new(AtomicBool::new(false));
    stop_source.add_component();
    let conn = ClientConnSource::new(
        5,
        Arc::clone(&cfg),
        Arc::clone(&counters),
        Weak::new(),
        Clock::wall(),
        Arc::downgrade(&coord),
        Arc::clone(&stop_source),
        Arc::clone(&idle_stale),
        Timeouts::with_capacity(1).unwrap(),
    );
    let conn_rx = TestReceiver::new();
    Arc::clone(&conn).add_downstream(conn_rx.clone());
    {
        let mut state = coord.state.enter();
        let H1AcquireOutcome::ConnectNew(permit) = other.acquire_h1(&key, now, |_| false, |_| {})
        else {
            panic!("other pool must grant a connection");
        };
        state.live_tcp_conns.insert(
            5,
            LiveTcpConn {
                source: Arc::clone(&conn),
                pool_key: key.clone(),
                idle_stale: Arc::clone(&idle_stale),
                connect_permit: Some(permit),
                h1_active: None,
                #[cfg(feature = "http2")]
                mux_id: None,
                #[cfg(feature = "http2")]
                h2_leases: BTreeMap::new(),
            },
        );
        state.active_routes.insert(
            9,
            ActiveRoute::Tcp {
                conn_id: 5,
                addrs: vec![addr],
            },
        );
        coord.on_tcp_conn_activated(
            &mut state,
            5,
            #[cfg(feature = "http2")]
            false,
            9,
            #[cfg(feature = "http2")]
            true,
        );
        assert!(matches!(
            state.active_routes.get(&9),
            Some(ActiveRoute::ActivationRefused(PoolConnRef::Tcp(5)))
        ));
        assert!(state.live_tcp_conns[&5].connect_permit.is_none());
        assert_eq!(state.pool.total_connections(), 0);
        assert_eq!(other.total_connections(), 1);
        coord.on_h1_stale_bounce(
            &mut state,
            5,
            make_pending_call(9, addr, Arc::clone(&stopped), Arc::clone(&failed)),
        );
        assert!(!state.active_routes.contains_key(&9));
        assert!(!state.pending_calls.contains_key(&9));
    }

    let exec = DefaultExecutor::new();
    for _ in 0..2 {
        conn.request(8);
        for frame in conn_rx.pop_all() {
            exec.run(frame);
        }
        coord.request(8);
        for frame in coord_rx.pop_all() {
            exec.run(frame);
        }
    }
    assert!(idle_stale.load(Ordering::Acquire));
    assert_eq!(failed.load(Ordering::Acquire), 1);
    assert_eq!(stopped.load(Ordering::Acquire), 0);
}

#[test]
fn stop_fails_queued_pool_waiters_without_waking_or_opening_connections() {
    use crate::client::PoolConfig;
    use crate::client::pool::TlsProfileId;
    use crate::message::Authority;
    use std::net::{IpAddr, Ipv4Addr};

    let stop_source = ClientStopSource::new();
    let cfg = Arc::new(ClientConfig {
        pool: PoolConfig {
            max_connections_per_origin: 1,
            max_idle_per_origin: 1,
            max_total_connections: 4,
            max_total_idle: 4,
            ..PoolConfig::default()
        },
        ..ClientConfig::default()
    });
    let pool = ConnectionPool::new(cfg.pool).expect("pool");
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        Clock::wall(),
        None,
        None,
        pool,
        Arc::clone(&stop_source),
        crate::timeouts::Timeouts::new(),
    );
    let receiver = TestReceiver::new();
    Arc::clone(&coord).add_downstream(receiver.clone());

    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 8080);
    let pool_key = PoolKey::from_authority(
        Scheme::Http,
        &Authority::parse_static("localhost").unwrap(),
        TlsProfileId::default(),
        AlpnPreference::Http1Only,
    );

    let stopped_errors = Arc::new(AtomicUsize::new(0));
    let other_errors = Arc::new(AtomicUsize::new(0));
    let now = coord.station.now();

    {
        let mut st = coord.state.enter();
        // Saturate the origin with one checked-out H1 permit so callers queue as waiters.
        let outcome = st.pool.acquire_h1(&pool_key, now, |_| false, |_| {});
        let H1AcquireOutcome::ConnectNew(permit) = outcome else {
            panic!("expected ConnectNew permit");
        };
        let active = st
            .pool
            .activate_h1(permit, PoolConnRef::Tcp(1), now)
            .unwrap();
        // Release it dirty later via stop cleanup? Keep it checked out on a synthetic pool slot
        // by closing it dirty after verifying waiter cancellation; here keep active inside pool.
        let w1 = st.pool.enqueue_waiter(&pool_key, 10).expect("waiter 1");
        let w2 = st.pool.enqueue_waiter(&pool_key, 11).expect("waiter 2");
        st.pending_calls.insert(
            10,
            PendingCall {
                call: make_pending_call(
                    10,
                    addr,
                    Arc::clone(&stopped_errors),
                    Arc::clone(&other_errors),
                ),
                phase: PendingPhase::WaitingForPool {
                    pool_key: pool_key.clone(),
                    waiter_id: w1,
                    addrs: vec![addr],
                },
            },
        );
        st.pending_calls.insert(
            11,
            PendingCall {
                call: make_pending_call(
                    11,
                    addr,
                    Arc::clone(&stopped_errors),
                    Arc::clone(&other_errors),
                ),
                phase: PendingPhase::WaitingForPool {
                    pool_key: pool_key.clone(),
                    waiter_id: w2,
                    addrs: vec![addr],
                },
            },
        );
        // Free the single slot so a buggy `wake_next_waiter` during `on_stop` WOULD have
        // immediately popped waiter 2 and tried to open a new connection / fail with another error!
        let dirty = active.into_dirty_close(DirtyH1Reason::Canceled);
        let _ = st.pool.close_dirty_h1(dirty).unwrap();
    }

    coord.post(CoordEvent::Stop);
    let exec = DefaultExecutor::new();
    for _ in 0..4 {
        coord.request(8);
        for frame in receiver.pop_all() {
            exec.run(frame);
        }
    }

    assert_eq!(stopped_errors.load(Ordering::Acquire), 2);
    assert_eq!(other_errors.load(Ordering::Acquire), 0);
    assert!(coord.state.enter().live_tcp_conns.is_empty());
    assert!(coord.is_complete());
    stop_source.complete();
}

#[test]
fn on_tcp_conn_exited_evicts_idle_h1_from_pool_and_posts_finish() {
    use crate::client::pool::TlsProfileId;
    use crate::message::Authority;

    let stop_source = ClientStopSource::new();
    let cfg = Arc::new(ClientConfig::default());
    let pool = ConnectionPool::new(cfg.pool).expect("pool");
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        Clock::wall(),
        None,
        None,
        pool,
        Arc::clone(&stop_source),
        crate::timeouts::Timeouts::new(),
    );
    let coord_rx = TestReceiver::new();
    Arc::clone(&coord).add_downstream(coord_rx.clone());

    let idle_stale = Arc::new(AtomicBool::new(false));
    let conn = ClientConnSource::<NoRetryPolicy>::new(
        55,
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Clock::wall(),
        Arc::downgrade(&coord),
        Arc::clone(&stop_source),
        Arc::clone(&idle_stale),
        Timeouts::with_capacity(1).unwrap(),
    );
    let conn_rx = TestReceiver::new();
    Arc::clone(&conn).add_downstream(conn_rx.clone());

    let pool_key = PoolKey::from_authority(
        Scheme::Http,
        &Authority::parse_static("localhost").unwrap(),
        TlsProfileId::default(),
        AlpnPreference::Http1Only,
    );
    let now = coord.station.now();

    {
        let mut st = coord.state.enter();
        let H1AcquireOutcome::ConnectNew(permit) =
            st.pool.acquire_h1(&pool_key, now, |_| false, |_| {})
        else {
            panic!("expected ConnectNew");
        };
        let active = st
            .pool
            .activate_h1(permit, PoolConnRef::Tcp(55), now)
            .unwrap();
        let clean = active
            .into_clean_idle(true, true, true, true)
            .expect("clean idle");
        assert!(st.pool.release_h1(clean, now).unwrap().is_none());
        assert_eq!(st.pool.total_connections(), 1);

        st.live_tcp_conns.insert(
            55,
            LiveTcpConn {
                source: Arc::clone(&conn),
                pool_key: pool_key.clone(),
                idle_stale,
                connect_permit: None,
                h1_active: None,
                #[cfg(feature = "http2")]
                mux_id: None,
                #[cfg(feature = "http2")]
                h2_leases: BTreeMap::new(),
            },
        );
    }

    coord.post(CoordEvent::TcpConnExited { conn_id: 55 });
    let exec = DefaultExecutor::new();
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }

    {
        let st = coord.state.enter();
        assert!(!st.live_tcp_conns.contains_key(&55));
        assert_eq!(
            st.pool.total_connections(),
            0,
            "on_tcp_conn_exited must evict idle H1 entries from ConnectionPool"
        );
        assert_eq!(st.pending_finish_acks, 1);
    }

    // `conn` received `ConnEvent::Finish`, completes itself, and sends `SourceFinishAck` back.
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    assert!(conn.is_complete());

    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    assert_eq!(coord.state.enter().pending_finish_acks, 0);

    coord.complete();
    stop_source.complete();
}

#[test]
fn intake_guard_delays_stop_finish_until_in_flight_submitter_leaves() {
    use crate::message::{Authority, Method};

    let stop_source = ClientStopSource::new();
    let cfg = Arc::new(ClientConfig::default());
    let pool = ConnectionPool::new(cfg.pool).expect("pool");
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        Clock::wall(),
        None,
        None,
        pool,
        Arc::clone(&stop_source),
        crate::timeouts::Timeouts::new(),
    );
    let receiver = TestReceiver::new();
    Arc::clone(&coord).add_downstream(receiver.clone());

    // Simulate a caller entering intake just before `stop()` closes intake.
    let guard = coord.try_enter_intake().expect("intake open");
    coord.close_intake();
    // A subsequent submitter after close must be refused AND must not leak intake count.
    assert!(coord.try_enter_intake().is_none());
    assert_eq!(coord.intake.count(), 1);

    // Stop runs while the in-flight submitter still holds `guard`.
    coord.post(CoordEvent::Stop);
    let exec = DefaultExecutor::new();
    coord.request(4);
    for frame in receiver.pop_all() {
        exec.run(frame);
    }
    assert!(
        !coord.is_complete(),
        "coordinator must not finish while an in-flight submitter holds IntakeGuard"
    );

    // In-flight submitter posts its `StartCall` and drops `guard` (which posts `IntakeDrained`).
    let stopped_errors = Arc::new(AtomicUsize::new(0));
    let other_errors = Arc::new(AtomicUsize::new(0));
    let kill = Arc::new(AtomicBool::new(false));
    let cancel =
        CancelHandle::with_control(StreamToken::new(0, 77), Arc::clone(&kill), None, None, None);
    let delivery = direct_delivery(
        ErrorCountingHandler {
            stopped_errors: Arc::clone(&stopped_errors),
            other_errors: Arc::clone(&other_errors),
        },
        0x7777,
        kill,
        cancel.clone(),
    );
    coord.post(CoordEvent::StartCall(Box::new(NewCallRequest {
        call_id: 77,
        method: CommunicationMethod::SingleResponse,
        request: RequestHead::new(Method::Get, Piece::from_static(b"/late"))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").unwrap()),
        body: PieceChain::empty(),
        options: CallOptions::default(),
        cancel_handle: cancel,
        outbound_rx: None,
        byte_budget: None,
        conn_info: None,
        delivery,
    })));
    drop(guard);
    assert_eq!(coord.intake.count(), 0);

    for _ in 0..4 {
        coord.request(8);
        for frame in receiver.pop_all() {
            exec.run(frame);
        }
    }
    assert_eq!(
        stopped_errors.load(Ordering::Acquire),
        1,
        "late StartCall admitted before close must receive NetError::ClientStopped"
    );
    assert_eq!(other_errors.load(Ordering::Acquire), 0);
    assert!(coord.is_complete());
    stop_source.complete();
}

#[cfg(feature = "http3")]
#[test]
fn quic_handshake_orders_activation_before_reset_and_closes_refusals() {
    use crate::client::h3::tests::{closed, finish_h3_handshake};
    use crate::error::ProtocolError;
    use crate::message::Authority;
    use euhedral_graph::testing::StepClock;
    use euhedral_io::AsyncIoOptions;

    for valid in [true, false] {
        let mut cfg = ClientConfig::default();
        cfg.pool.max_h3_streams_per_conn = 1;
        let cfg = Arc::new(cfg);
        let counters = Arc::new(ClientCounters::new());
        let stop = ClientStopSource::new();
        let clock = Clock::stepped(StepClock::new());
        let io = AsyncIo::unattached(AsyncIoOptions {
            positional_io: true,
            ..Default::default()
        })
        .unwrap();
        let coord = ClientCoordinator::<NoRetryPolicy>::new(
            Arc::clone(&cfg),
            Arc::clone(&counters),
            Weak::new(),
            Arc::downgrade(&io),
            clock.clone(),
            None,
            None,
            ConnectionPool::new(cfg.pool).unwrap(),
            Arc::clone(&stop),
            crate::timeouts::Timeouts::new(),
        );
        let coord_rx = TestReceiver::new();
        Arc::clone(&coord).add_downstream(coord_rx.clone());
        stop.add_component();
        let endpoint = ClientQuicSource::bind_and_new(
            UdpFamily::V4,
            Arc::clone(&cfg),
            counters,
            &io,
            clock,
            Arc::downgrade(&coord),
            stop,
        )
        .unwrap();
        let endpoint_rx = TestReceiver::new();
        Arc::clone(&endpoint).add_downstream(endpoint_rx.clone());
        let addr = SocketAddr::from(([127, 0, 0, 1], 4433));
        let key = PoolKey::from_authority(
            Scheme::Https,
            &Authority::parse_static("localhost").unwrap(),
            Default::default(),
            AlpnPreference::Http3Only,
        );
        let stopped = Arc::new(AtomicUsize::new(0));
        let failed = Arc::new(AtomicUsize::new(0));
        let mut other = ConnectionPool::new(cfg.pool).unwrap();
        {
            let mut state = coord.state.enter();
            state.h3_v4 = Some(Arc::clone(&endpoint));
            let issuing_pool = if valid { &mut state.pool } else { &mut other };
            let MuxAcquireOutcome::ConnectNew(permit) =
                issuing_pool.acquire_mux_stream(&key, coord.station.now(), |_| {})
            else {
                panic!("pool must grant its first permit");
            };
            state
                .quic_pending_permits
                .insert(9, (UdpFamily::V4, key.clone(), permit));
            state.active_routes.insert(
                9,
                ActiveRoute::Quic {
                    family: UdpFamily::V4,
                    addrs: vec![addr],
                },
            );
        }
        let mut call = make_pending_call(9, addr, Arc::clone(&stopped), Arc::clone(&failed));
        call.request.scheme = Some(Scheme::Https);
        if valid {
            call.method = CommunicationMethod::ClientStream;
            let outbound = MpscQueue::<OutboundCmd>::with_pool(4, 1);
            assert!(
                outbound
                    .producer()
                    .offer(OutboundCmd::Reset {
                        token: StreamToken::new(0, 9),
                        error: ProtocolError::Canceled,
                    })
                    .is_ok()
            );
            call.outbound_rx = Some(outbound.consumer());
            call.cancel_handle.cancel();
            endpoint.post(QuicEvent::CallWake(9));
        }
        let handle = finish_h3_handshake(&endpoint, call);
        drive_frames(coord.as_ref(), &coord_rx, 1);
        let mux_id = {
            let state = coord.state.enter();
            assert!(
                state.quic_pending_permits.is_empty(),
                "activation must precede completion"
            );
            state
                .quic_conns
                .get(&(UdpFamily::V4, 1))
                .and_then(|conn| conn.mux_id)
        };
        for _ in 0..3 {
            drive_frames(endpoint.as_ref(), &endpoint_rx, 16);
            drive_frames(coord.as_ref(), &coord_rx, 16);
        }
        let mut state = coord.state.enter();
        assert!(!state.active_routes.contains_key(&9));
        assert_eq!(failed.load(Ordering::Acquire), 1);
        assert_eq!(stopped.load(Ordering::Acquire), 0);
        if valid {
            let MuxAcquireOutcome::Stream(next) =
                state
                    .pool
                    .acquire_mux_stream(&key, coord.station.now(), |_| {})
            else {
                panic!("the canceled call must release the only stream slot");
            };
            assert_eq!(Some(next.conn_id()), mux_id);
            assert!(
                state
                    .pool
                    .release_mux_stream(next, coord.station.now())
                    .unwrap()
                    .is_none()
            );
        } else {
            assert_eq!(state.pool.total_connections(), 0);
            assert!(
                closed(&endpoint, handle),
                "the unregistered QUIC transport must close"
            );
        }
    }
}

#[cfg(feature = "http3")]
#[test]
fn quic_activation_refusal_returns_failure_without_retrying_a_bounced_call() {
    use crate::message::Authority;

    let cfg = Arc::new(ClientConfig::default());
    let stop_source = ClientStopSource::new();
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        Clock::wall(),
        None,
        None,
        ConnectionPool::new(cfg.pool).unwrap(),
        stop_source,
        crate::timeouts::Timeouts::new(),
    );
    let receiver = TestReceiver::new();
    Arc::clone(&coord).add_downstream(receiver.clone());
    let addr = SocketAddr::from(([127, 0, 0, 1], 4433));
    let key = PoolKey::from_authority(
        Scheme::Https,
        &Authority::parse_static("localhost").unwrap(),
        Default::default(),
        AlpnPreference::Http3Only,
    );
    let stopped = Arc::new(AtomicUsize::new(0));
    let failed = Arc::new(AtomicUsize::new(0));
    let mut other = ConnectionPool::<PoolConnRef>::new(cfg.pool).unwrap();
    {
        let mut state = coord.state.enter();
        let MuxAcquireOutcome::ConnectNew(permit) =
            other.acquire_mux_stream(&key, coord.station.now(), |_| {})
        else {
            panic!("other pool must grant a connection");
        };
        state
            .quic_pending_permits
            .insert(9, (UdpFamily::V4, key, permit));
        state.active_routes.insert(
            9,
            ActiveRoute::Quic {
                family: UdpFamily::V4,
                addrs: vec![addr],
            },
        );
        coord.on_quic_conn_activated(&mut state, UdpFamily::V6, 4, 9, false);
        assert!(state.quic_pending_permits.contains_key(&9));
        assert!(matches!(
            state.active_routes.get(&9),
            Some(ActiveRoute::Quic {
                family: UdpFamily::V4,
                ..
            })
        ));
        coord.on_quic_conn_activated(&mut state, UdpFamily::V4, 5, 9, false);
        let call = make_pending_call(9, addr, Arc::clone(&stopped), Arc::clone(&failed));
        let call = coord
            .resume_returned_call(
                &mut state,
                PoolConnRef::Quic {
                    family: UdpFamily::V4,
                    quic_conn_id: 4,
                },
                call,
            )
            .expect("an older connection cannot consume this refusal");
        coord.on_quic_pre_wire_bounce(&mut state, UdpFamily::V4, 5, call, false);
        assert!(state.active_routes.is_empty());
        assert!(state.quic_pending_permits.is_empty());
        assert!(state.pending_calls.is_empty());
        assert!(state.quic_conns.is_empty());
        assert_eq!(state.pool.total_connections(), 0);
        assert_eq!(other.total_connections(), 1);
    }
    coord.request(8);
    let exec = DefaultExecutor::new();
    for frame in receiver.pop_all() {
        exec.run(frame);
    }
    assert_eq!(failed.load(Ordering::Acquire), 1);
    assert_eq!(stopped.load(Ordering::Acquire), 0);
}

#[cfg(feature = "http3")]
#[test]
fn quic_endpoint_exited_cleans_up_residual_permits_conns_and_routes() {
    use crate::client::pool::TlsProfileId;
    use crate::message::Authority;
    use std::net::{IpAddr, Ipv4Addr};

    let stop_source = ClientStopSource::new();
    let cfg = Arc::new(ClientConfig::default());
    let pool = ConnectionPool::new(cfg.pool).expect("pool");
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        Clock::wall(),
        None,
        None,
        pool,
        Arc::clone(&stop_source),
        crate::timeouts::Timeouts::new(),
    );
    let receiver = TestReceiver::new();
    Arc::clone(&coord).add_downstream(receiver.clone());

    let pool_key = PoolKey::from_authority(
        Scheme::Https,
        &Authority::parse_static("localhost").unwrap(),
        TlsProfileId::default(),
        AlpnPreference::Http3Only,
    );
    let other_key = PoolKey::from_authority(
        Scheme::Https,
        &Authority::parse_static("other.local").unwrap(),
        TlsProfileId::default(),
        AlpnPreference::Http3Only,
    );
    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4433);
    let now = coord.station.now();

    {
        let mut st = coord.state.enter();
        // Seed one residual pending QUIC connect permit, one live QUIC conn with a lease,
        // and one residual active QUIC route on IPv4.
        let MuxAcquireOutcome::ConnectNew(permit1) =
            st.pool.acquire_mux_stream(&pool_key, now, |_| {})
        else {
            panic!("expected permit1");
        };
        let mux_id = st
            .pool
            .activate_mux(
                permit1,
                MuxProtocol::Http3,
                PoolConnRef::Quic {
                    family: UdpFamily::V4,
                    quic_conn_id: 1,
                },
                10,
                now,
            )
            .unwrap();
        let lease = st
            .pool
            .acquire_lease_on_mux(mux_id, now)
            .expect("lease on mux");
        let mut leases = BTreeMap::new();
        leases.insert(201, lease);
        st.quic_conns.insert(
            (UdpFamily::V4, 1),
            LiveQuicConn {
                pool_key: pool_key.clone(),
                mux_id: Some(mux_id),
                leases,
            },
        );
        let MuxAcquireOutcome::ConnectNew(permit2) =
            st.pool.acquire_mux_stream(&other_key, now, |_| {})
        else {
            panic!("expected permit2");
        };
        st.quic_pending_permits
            .insert(202, (UdpFamily::V4, other_key, permit2));
        st.active_routes.insert(
            201,
            ActiveRoute::Quic {
                family: UdpFamily::V4,
                addrs: vec![addr],
            },
        );
        st.active_routes.insert(
            202,
            ActiveRoute::Quic {
                family: UdpFamily::V4,
                addrs: vec![addr],
            },
        );
        assert_eq!(st.pool.total_connections(), 2);
    }

    coord.post(CoordEvent::QuicEndpointExited {
        family: UdpFamily::V4,
    });
    let exec = DefaultExecutor::new();
    coord.request(4);
    for frame in receiver.pop_all() {
        exec.run(frame);
    }

    {
        let st = coord.state.enter();
        assert!(st.quic_pending_permits.is_empty());
        assert!(st.quic_conns.is_empty());
        assert!(st.active_routes.is_empty());
        assert_eq!(
            st.pool.total_connections(),
            0,
            "QuicEndpointExited must release all residual permits and mux connections for family"
        );
    }

    coord.complete();
    stop_source.complete();
}
