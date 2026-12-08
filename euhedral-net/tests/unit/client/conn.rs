use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

use euhedral_core::frames::{Failure, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{
    AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_graph::clock::Clock;
use euhedral_io::{IoBuf, IoDone};

use super::*;
use crate::client::coordinator::ClientCoordinator;
use crate::client::delivery::direct_delivery;
use crate::client::pool::ConnectionPool;
use crate::client::retry::NoRetryPolicy;
use crate::client::{CallOptions, ClientResponseHandler};
use crate::frame::{CancelHandle, CommunicationMethod, StreamToken};
use crate::message::{HeaderList, Method, RequestHead, ResponseHead};
use crate::piece::{Piece, PieceChain};

struct TestReceiver {
    tx: Producer<FrameBox, Multi>,
    rx: SourceCell<Consumer<FrameBox, Single>>,
}

impl TestReceiver {
    fn new() -> Arc<Self> {
        let q = MpscQueue::<FrameBox>::with_pool(16, 2);
        Arc::new(Self {
            tx: q.producer(),
            rx: SourceCell::new(q.consumer()),
        })
    }

    fn pop_all(&self) -> Vec<FrameBox> {
        let mut rx = self.rx.enter();
        let mut out = Vec::new();
        while let Some(frame) = rx.poll() {
            out.push(frame);
        }
        out
    }
}

impl LatticeTerminal for TestReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for TestReceiver {
    fn push(&self, frame: FrameBox) {
        let _ = self.tx.offer(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

struct CountingHandler {
    errors: Arc<AtomicUsize>,
}

impl ClientResponseHandler for CountingHandler {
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

    fn on_error(&mut self, _error: NetError) {
        self.errors.fetch_add(1, Ordering::AcqRel);
    }
}

fn make_post_call(call_id: u64, errors: Arc<AtomicUsize>) -> CallState {
    let kill = Arc::new(AtomicBool::new(false));
    let cancel = CancelHandle::with_control(
        StreamToken::new(0, call_id as u32),
        Arc::clone(&kill),
        None,
        None,
        None,
    );
    CallState {
        call_id,
        method: CommunicationMethod::SingleResponse,
        request: RequestHead::new(Method::Post, Piece::from_static(b"/write")),
        body: PieceChain::single(Piece::from_static(b"payload")),
        options: CallOptions::default(),
        cancel_handle: cancel.clone(),
        outbound_rx: None,
        byte_budget: None,
        delivery: direct_delivery(CountingHandler { errors }, call_id ^ 0x4242, kill, cancel),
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
fn stale_idle_h1_dispatch_bounces_pre_wire_call_without_committing_bytes() {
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
    );
    let coord_rx = TestReceiver::new();
    Arc::clone(&coord).add_downstream(coord_rx.clone());

    let idle_stale = Arc::new(AtomicBool::new(false));
    let conn = ClientConnSource::<NoRetryPolicy>::new(
        7,
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Clock::wall(),
        Arc::downgrade(&coord),
        Arc::clone(&stop_source),
        Arc::clone(&idle_stale),
    );
    let conn_rx = TestReceiver::new();
    Arc::clone(&conn).add_downstream(conn_rx.clone());

    // Place `conn` in an idle HTTP/1.1 keep-alive state with one idle watch recv in flight.
    {
        let mut st = conn.state.enter();
        st.proto = TcpProto::Http1(Box::new(H1ClientConn::new(cfg.h1).expect("h1")));
        st.in_flight_ops = 1;
    }

    // Idle watch observes peer EOF right before pooled `DispatchH1` is processed.
    conn.post(ConnEvent::TcpRecvDone(IoDone {
        buf: IoBuf::default(),
        result: Ok(0),
    }));
    let errors = Arc::new(AtomicUsize::new(0));
    conn.post(ConnEvent::DispatchH1(Box::new(make_post_call(
        42,
        Arc::clone(&errors),
    ))));

    let exec = DefaultExecutor::new();
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    assert!(
        idle_stale.load(Ordering::Acquire),
        "idle watch EOF must publish idle_stale"
    );
    // Call was NOT failed on `conn`; it bounced untouched to `coord`.
    assert_eq!(errors.load(Ordering::Acquire), 0);

    // `coord` receives `H1StaleBounce` and retries acquisition (failing cleanly here because
    // the synthetic request has no authority/DNS, proving the bounced CallState reached `coord`).
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    assert_eq!(errors.load(Ordering::Acquire), 1);

    conn.complete();
    coord.complete();
    stop_source.complete();
}

#[cfg(feature = "http2")]
#[test]
fn h2_draining_dispatch_bounces_pre_wire_call_without_committing_bytes() {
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
    );
    let coord_rx = TestReceiver::new();
    Arc::clone(&coord).add_downstream(coord_rx.clone());

    let idle_stale = Arc::new(AtomicBool::new(false));
    let conn = ClientConnSource::<NoRetryPolicy>::new(
        8,
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Clock::wall(),
        Arc::downgrade(&coord),
        Arc::clone(&stop_source),
        idle_stale,
    );
    let conn_rx = TestReceiver::new();
    Arc::clone(&conn).add_downstream(conn_rx.clone());

    // Place `conn` in HTTP/2 GOAWAY/draining state before `DispatchH2` arrives.
    {
        let mut st = conn.state.enter();
        st.proto = TcpProto::Http2(Box::new(H2Conn::new(H2Role::Client, cfg.h2).expect("h2")));
        st.h2_draining = true;
    }

    let errors = Arc::new(AtomicUsize::new(0));
    conn.post(ConnEvent::DispatchH2(Box::new(make_post_call(
        43,
        Arc::clone(&errors),
    ))));

    let exec = DefaultExecutor::new();
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    // Untouched call bounced to `coord` instead of failing on `conn`.
    assert_eq!(errors.load(Ordering::Acquire), 0);

    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    assert_eq!(errors.load(Ordering::Acquire), 1);

    conn.complete();
    coord.complete();
    stop_source.complete();
}
