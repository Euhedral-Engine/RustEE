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
        conn_info: None,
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

#[test]
fn late_dispatch_after_exit_notified_bounces_before_finish() {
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
        9,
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

    {
        let mut st = conn.state.enter();
        st.proto = TcpProto::Http1(Box::new(H1ClientConn::new(cfg.h1).expect("h1")));
    }

    // Phase 1: `conn` closes with zero in-flight ops and posts `TcpConnExited` to `coord`,
    // staying attached until `ConnEvent::Finish` arrives.
    conn.post(ConnEvent::Close);
    let exec = DefaultExecutor::new();
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    assert!(
        conn.state.enter().exit_notified,
        "conn must notify coordinator before finishing"
    );
    assert!(
        !conn.is_complete(),
        "conn must stay open until coordinator sends ConnEvent::Finish"
    );

    // Late dispatch arrives after `TcpConnExited` was posted but before `ConnEvent::Finish`.
    let errors = Arc::new(AtomicUsize::new(0));
    conn.post(ConnEvent::DispatchH1(Box::new(make_post_call(
        99,
        Arc::clone(&errors),
    ))));
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    assert_eq!(errors.load(Ordering::Acquire), 0);
    assert!(!conn.is_complete());

    // `coord` handles `TcpConnExited` and the bounced `H1StaleBounce` (proving the late dispatch
    // was never dropped), then `ConnEvent::Finish` completes `conn`.
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    assert_eq!(errors.load(Ordering::Acquire), 1);

    conn.post(ConnEvent::Finish);
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    assert!(conn.is_complete());

    coord.complete();
    stop_source.complete();
}

#[cfg(feature = "http2")]
#[test]
fn h2_open_stream_max_concurrent_bounces_without_retiring_and_closed_retires() {
    use crate::proto::h2::H2Event;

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
        10,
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

    // Configure an H2 client conn whose peer advertises SETTINGS_MAX_CONCURRENT_STREAMS = 0.
    {
        let mut h2 = H2Conn::new(H2Role::Client, cfg.h2).expect("h2");
        let mut evs: Vec<H2Event> = Vec::new();
        // Frame: length=6, type=SETTINGS(4), flags=0, stream_id=0, id=3 (MAX_CONCURRENT_STREAMS), val=0.
        const SETTINGS_ZERO: &[u8] = &[0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0];
        h2.feed(Piece::from_static(SETTINGS_ZERO), &mut evs)
            .expect("valid settings");
        let mut st = conn.state.enter();
        st.proto = TcpProto::Http2(Box::new(h2));
    }

    let errors = Arc::new(AtomicUsize::new(0));
    conn.post(ConnEvent::DispatchH2(Box::new(make_post_call(
        101,
        Arc::clone(&errors),
    ))));
    let exec = DefaultExecutor::new();
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    // `MaxConcurrentStreamsReached` bounces without marking the healthy H2 connection draining.
    assert!(!conn.state.enter().h2_draining);
    assert_eq!(errors.load(Ordering::Acquire), 0);

    // `coord` receives the bounced call (not failed with ProtocolViolation on `conn`).
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    coord.request(4);
    for frame in coord_rx.pop_all() {
        exec.run(frame);
    }
    assert_eq!(errors.load(Ordering::Acquire), 1);

    // Now feed a peer GOAWAY so `open_request` returns `ConnectionClosed`: conn MUST mark draining.
    {
        let mut st = conn.state.enter();
        if let TcpProto::Http2(h2) = &mut st.proto {
            let mut evs: Vec<H2Event> = Vec::new();
            // Frame: length=8, type=GOAWAY(7), flags=0, stream_id=0, last_stream_id=0, err=0.
            const GOAWAY: &[u8] = &[0, 0, 8, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
            h2.feed(Piece::from_static(GOAWAY), &mut evs)
                .expect("valid goaway");
        }
    }
    let errors2 = Arc::new(AtomicUsize::new(0));
    conn.post(ConnEvent::DispatchH2(Box::new(make_post_call(
        102,
        Arc::clone(&errors2),
    ))));
    conn.request(4);
    for frame in conn_rx.pop_all() {
        exec.run(frame);
    }
    assert!(
        conn.state.enter().h2_draining,
        "ConnectionClosed must mark H2 connection draining"
    );
    assert!(
        !conn.state.enter().idle_stale,
        "streams still open on a draining H2 connection keep it readable"
    );
    assert_eq!(errors2.load(Ordering::Acquire), 0);

    conn.complete();
    coord.complete();
    stop_source.complete();
}

#[cfg(feature = "tls")]
#[test]
fn coalesced_tls_close_notify_prevents_h1_pooling_and_closes_gracefully() {
    use crate::tls::{ClientTrust, TlsClientConfig, TlsClientOptions, TlsOffloadMode};
    use rustls::RootCertStore;

    let (ca, _leaf, _key) =
        crate::test_certs::make_test_ca_and_leaf_cert([0x31; 32], [0x32; 32], b"CloseNotifyUnitCA");
    let mut roots = RootCertStore::empty();
    roots.add(ca).expect("add CA");
    let mut opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::new(roots)));
    opts.offload = TlsOffloadMode::UserspaceOnly;
    let tls_cfg = TlsClientConfig::new(opts).expect("tls client config");
    let driver = tls_cfg
        .new_driver::<KtlsSock>(ServerName::try_from("localhost").unwrap())
        .expect("driver");

    let stop_source = ClientStopSource::new();
    let cfg = Arc::new(ClientConfig::default());
    let idle_stale = Arc::new(AtomicBool::new(false));
    let conn = ClientConnSource::<NoRetryPolicy>::new(
        11,
        Arc::clone(&cfg),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Clock::wall(),
        Weak::new(),
        Arc::clone(&stop_source),
        idle_stale,
    );
    let conn_rx = TestReceiver::new();
    Arc::clone(&conn).add_downstream(conn_rx.clone());

    let errors = Arc::new(AtomicUsize::new(0));
    let mut call = make_post_call(111, Arc::clone(&errors));
    call.request = call
        .request
        .with_authority(crate::message::Authority::parse_static("localhost").unwrap());
    let mut h1 = H1ClientConn::new(cfg.h1).expect("h1");
    let mut scratch_tx = PieceChain::empty();
    h1.start_request_fixed(
        &call.request,
        call.body.clone(),
        ConnectionMode::KeepAlive,
        &mut scratch_tx,
    )
    .expect("encode request");

    {
        let mut st = conn.state.enter();
        st.proto = TcpProto::Http1(Box::new(h1));
        st.transport = TcpTransport::Tls {
            sock: None,
            driver,
            pending_control_alert: None,
            close_notify_sent: false,
            peer_close_notify: true,
            rx_stopped_on_key_update: false,
        };
        st.h1_call = Some(ActiveH1Call {
            call,
            request_body_done: true,
            response_keep_alive: true,
            is_read_to_close: false,
            accounting: BodyAccounting::unbounded(),
        });
        // Feed a complete keep-alive HTTP/1.1 response while `peer_close_notify == true`
        // (matching a coalesced TLS `close_notify` arriving in the same read).
        conn.feed_tcp_plaintext(
            &mut st,
            Piece::from_static(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"),
        );
        assert!(
            st.closing,
            "coalesced TLS close_notify must close the connection instead of pooling it"
        );
        assert!(st.h1_call.is_none());
    }

    conn.complete();
    stop_source.complete();
}
