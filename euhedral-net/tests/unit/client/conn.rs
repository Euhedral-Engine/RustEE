#[cfg(feature = "http2")]
use std::collections::HashMap;
#[cfg(feature = "http2")]
use std::mem::discriminant;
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
use crate::client::retry::{NoRetryPolicy, RetryContext, RetryDecision, RetryPolicy, RetryTrigger};
use crate::client::{CallOptions, ClientResponseHandler};
#[cfg(feature = "http2")]
use crate::error::ProtocolError;
use crate::frame::{CancelHandle, CommunicationMethod, StreamToken};
use crate::message::{HeaderList, Method, RequestHead, ResponseHead};
use crate::piece::{Piece, PieceChain};

struct TestReceiver {
    tx: Producer<FrameBox, Multi>,
    rx: SourceCell<Consumer<FrameBox, Single>>,
}

impl TestReceiver {
    fn new() -> Arc<Self> {
        let (_, q_producer, q_consumer) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
        Arc::new(Self {
            tx: q_producer,
            rx: SourceCell::new(q_consumer),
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
        crate::timeouts::Timeouts::new(),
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
        Timeouts::with_capacity(1).unwrap(),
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
        crate::timeouts::Timeouts::new(),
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
        Timeouts::with_capacity(1).unwrap(),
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
        crate::timeouts::Timeouts::new(),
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
        Timeouts::with_capacity(1).unwrap(),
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
pub(crate) fn finish_h2_handshake<P: RetryPolicy>(
    source: &Arc<ClientConnSource<P>>,
    call: CallState,
) {
    let mut state = source.state.enter();
    state.connecting = Some(ConnectingCall {
        call,
        #[cfg(feature = "tls")]
        sni_host: String::new(),
        use_tls: false,
        alpn_pref: AlpnPreference::Http2Only,
    });
    source.activate_connected_tcp(&mut state, true);
    assert!(
        state.abort_now,
        "the unavailable socket must refuse the first send"
    );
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
        crate::timeouts::Timeouts::new(),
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
        Timeouts::with_capacity(1).unwrap(),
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
        Timeouts::with_capacity(1).unwrap(),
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

struct RecordingErrorHandler {
    call_id: u64,
    tx: Producer<(u64, NetError), Multi>,
}

impl ClientResponseHandler for RecordingErrorHandler {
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
        let _ = self.tx.offer((self.call_id, error));
    }
}

#[derive(Clone)]
struct RecordingRetryPolicy {
    triggers: Producer<(RetryCallStage, TransportFailure), Multi>,
}

impl RetryPolicy for RecordingRetryPolicy {
    fn decide(&self, ctx: &RetryContext<'_>) -> RetryDecision {
        if let RetryTrigger::Transport { stage, error, .. } = ctx.trigger {
            let _ = self.triggers.offer((stage, *error));
        }
        RetryDecision::DoNotRetry
    }
}

fn make_recording_call(
    call_id: u64,
    head_delivered: bool,
    err_tx: Producer<(u64, NetError), Multi>,
) -> CallState {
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
        request: RequestHead::new(Method::Get, Piece::from_static(b"/test")),
        body: PieceChain::empty(),
        options: CallOptions::default(),
        cancel_handle: cancel.clone(),
        outbound_rx: None,
        byte_budget: None,
        conn_info: None,
        delivery: direct_delivery(
            RecordingErrorHandler {
                call_id,
                tx: err_tx,
            },
            call_id ^ 0x5555,
            kill,
            cancel,
        ),
        started_at: Instant::now(),
        deadline_at: None,
        attempt: 1,
        redirect_hops: 0,
        interim_seen: 0,
        body_replayable: true,
        bytes_committed_to_wire: true,
        head_delivered,
        #[cfg(any(feature = "http2", feature = "http3"))]
        deferred_recv_credit_bytes: 0,
    }
}

#[cfg(feature = "http2")]
#[test]
fn h2_abort_conn_calls_derives_receive_stage_per_stream_from_head_delivered() {
    let cases = [
        (
            CallStage::ReceiveBody,
            TransportFailure::PeerClosed,
            NetError::PeerClosed(CallStage::ReceiveBody),
        ),
        (
            CallStage::ReceiveBody,
            TransportFailure::Io,
            NetError::Io {
                stage: CallStage::ReceiveBody,
                error: io::Error::new(io::ErrorKind::ConnectionReset, "reset"),
            },
        ),
        (
            CallStage::ReceiveHead,
            TransportFailure::TimedOut,
            NetError::TimedOut(CallStage::ReceiveHead),
        ),
        (
            CallStage::ReceiveHead,
            TransportFailure::TimedOut,
            NetError::DeadlineExceeded(CallStage::ReceiveHead),
        ),
        (
            CallStage::ReceiveBody,
            TransportFailure::TimedOut,
            NetError::DeadlineExceeded(CallStage::ReceiveBody),
        ),
        (
            CallStage::ReceiveBody,
            TransportFailure::Protocol(ProtocolError::ProtocolViolation),
            NetError::Protocol {
                stage: CallStage::ReceiveBody,
                error: ProtocolError::ProtocolViolation,
            },
        ),
    ];

    for (idx, (input_stage, failure, net_err)) in cases.into_iter().enumerate() {
        let expected_disc = discriminant(&net_err);
        let stop_source = ClientStopSource::new();
        let (_, retry_q_producer, mut retry_rx) =
            MpscQueue::<(RetryCallStage, TransportFailure)>::with_pool_and_handles(8, 1);
        let cfg = Arc::new(ClientConfig::with_retry_policy(RecordingRetryPolicy {
            triggers: retry_q_producer,
        }));
        let pool = ConnectionPool::new(cfg.pool).expect("pool");
        let coord = ClientCoordinator::new(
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
        let conn = ClientConnSource::new(
            100 + idx as u64,
            Arc::clone(&cfg),
            Arc::new(ClientCounters::new()),
            Weak::new(),
            Clock::wall(),
            Arc::downgrade(&coord),
            Arc::clone(&stop_source),
            idle_stale,
            Timeouts::with_capacity(1).unwrap(),
        );
        let conn_rx = TestReceiver::new();
        Arc::clone(&conn).add_downstream(conn_rx.clone());

        let err_q = MpscQueue::<(u64, NetError)>::with_pool(8, 1);
        let Some(mut err_rx) = err_q.try_consumer() else {
            panic!("expected the test consumer to be available");
        };
        let call_after_head = make_recording_call(1, true, err_q.producer());
        let call_before_head = make_recording_call(3, false, err_q.producer());

        {
            let mut st = conn.state.enter();
            st.proto = TcpProto::Http2(Box::new(H2Conn::new(H2Role::Client, cfg.h2).expect("h2")));
            st.h2_streams.insert(
                1,
                ActiveH2Stream {
                    call: call_after_head,
                    accounting: BodyAccounting::unbounded(),
                },
            );
            st.h2_call_to_stream.insert(1, 1);
            st.h2_streams.insert(
                3,
                ActiveH2Stream {
                    call: call_before_head,
                    accounting: BodyAccounting::unbounded(),
                },
            );
            st.h2_call_to_stream.insert(3, 3);

            conn.abort_conn_calls(&mut st, input_stage, failure, net_err);
        }

        let exec = DefaultExecutor::new();
        for _ in 0..3 {
            conn.request(8);
            for frame in conn_rx.pop_all() {
                exec.run(frame);
            }
            coord.request(8);
            for frame in coord_rx.pop_all() {
                exec.run(frame);
            }
        }

        let mut results = HashMap::new();
        while let Some((cid, err)) = err_rx.poll() {
            results.insert(cid, err);
        }
        assert_eq!(results.len(), 2, "case {idx}: both H2 streams must fail");

        let err_stage = |err: &NetError| match err {
            NetError::PeerClosed(s)
            | NetError::TimedOut(s)
            | NetError::DeadlineExceeded(s)
            | NetError::Io { stage: s, .. }
            | NetError::Protocol { stage: s, .. } => *s,
            other => panic!("unexpected error variant: {other:?}"),
        };

        assert_eq!(
            discriminant(&results[&1]),
            expected_disc,
            "case {idx}: stream with delivered head must preserve NetError variant"
        );
        assert_eq!(
            discriminant(&results[&3]),
            expected_disc,
            "case {idx}: stream without delivered head must preserve NetError variant"
        );
        assert_eq!(
            err_stage(&results[&1]),
            CallStage::ReceiveBody,
            "case {idx}: stream with delivered head must report ReceiveBody"
        );
        assert_eq!(
            err_stage(&results[&3]),
            CallStage::ReceiveHead,
            "case {idx}: stream without delivered head must report ReceiveHead"
        );
        assert_eq!(
            retry_rx.poll(),
            Some((RetryCallStage::ReceiveHead, failure)),
            "case {idx}: retry policy must see ReceiveHead for stream without delivered head"
        );
        assert!(retry_rx.poll().is_none());

        conn.complete();
        coord.complete();
        stop_source.complete();
    }
}

#[test]
fn activation_refusal_fails_the_tcp_owned_call_once_and_aborts_the_transport() {
    let stop_source = ClientStopSource::new();
    let cfg = Arc::new(ClientConfig::<NoRetryPolicy>::default());
    let conn = ClientConnSource::new(
        5,
        cfg,
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Clock::wall(),
        Weak::new(),
        stop_source,
        Arc::new(AtomicBool::new(false)),
        Timeouts::with_capacity(1).unwrap(),
    );
    let conn_rx = TestReceiver::new();
    Arc::clone(&conn).add_downstream(conn_rx.clone());
    let (_, errors_producer, mut err_rx) =
        MpscQueue::<(u64, NetError)>::with_pool_and_handles(4, 1);
    conn.state.enter().h1_call = Some(ActiveH1Call {
        call: make_recording_call(9, false, errors_producer),
        request_body_done: true,
        response_keep_alive: true,
        is_read_to_close: false,
        accounting: BodyAccounting::unbounded(),
    });
    conn.post(ConnEvent::ActivationRefused { call_id: 9 });
    conn.post(ConnEvent::ActivationRefused { call_id: 9 });

    let exec = DefaultExecutor::new();
    for _ in 0..2 {
        conn.request(8);
        for frame in conn_rx.pop_all() {
            exec.run(frame);
        }
    }
    let Some((9, NetError::Connect(error))) = err_rx.poll() else {
        panic!("the pending call must receive a connection error");
    };
    assert_eq!(error.to_string(), "connection pool refused activation");
    assert!(err_rx.poll().is_none());
    let state = conn.state.enter();
    assert!(state.h1_call.is_none());
    assert!(state.abort_now);
}

#[test]
fn h1_abort_conn_calls_derives_receive_stage_from_head_delivered() {
    for (head_delivered, input_stage, expected_stage) in [
        (false, CallStage::ReceiveBody, CallStage::ReceiveHead),
        (true, CallStage::ReceiveHead, CallStage::ReceiveBody),
        (false, CallStage::SendBody, CallStage::SendBody),
    ] {
        let stop_source = ClientStopSource::new();
        let (_, retry_q_producer, mut retry_rx) =
            MpscQueue::<(RetryCallStage, TransportFailure)>::with_pool_and_handles(4, 1);
        let cfg = Arc::new(ClientConfig::with_retry_policy(RecordingRetryPolicy {
            triggers: retry_q_producer,
        }));
        let pool = ConnectionPool::new(cfg.pool).expect("pool");
        let coord = ClientCoordinator::new(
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
        let conn = ClientConnSource::new(
            200,
            Arc::clone(&cfg),
            Arc::new(ClientCounters::new()),
            Weak::new(),
            Clock::wall(),
            Arc::downgrade(&coord),
            Arc::clone(&stop_source),
            idle_stale,
            Timeouts::with_capacity(1).unwrap(),
        );
        let conn_rx = TestReceiver::new();
        Arc::clone(&conn).add_downstream(conn_rx.clone());

        let (_, err_q_producer, mut err_rx) =
            MpscQueue::<(u64, NetError)>::with_pool_and_handles(4, 1);
        let call = make_recording_call(7, head_delivered, err_q_producer);

        {
            let mut st = conn.state.enter();
            st.h1_call = Some(ActiveH1Call {
                call,
                request_body_done: true,
                response_keep_alive: true,
                is_read_to_close: false,
                accounting: BodyAccounting::unbounded(),
            });
            conn.abort_conn_calls(
                &mut st,
                input_stage,
                TransportFailure::Io,
                NetError::Io {
                    stage: input_stage,
                    error: io::Error::new(io::ErrorKind::ConnectionReset, "reset"),
                },
            );
        }

        let exec = DefaultExecutor::new();
        for _ in 0..3 {
            conn.request(8);
            for frame in conn_rx.pop_all() {
                exec.run(frame);
            }
            coord.request(8);
            for frame in coord_rx.pop_all() {
                exec.run(frame);
            }
        }

        let (cid, err) = err_rx.poll().expect("h1 call failed");
        assert_eq!(cid, 7);
        assert!(
            matches!(err, NetError::Io { stage, .. } if stage == expected_stage),
            "expected NetError::Io at {expected_stage:?}, got {err:?}"
        );
        if !head_delivered {
            assert_eq!(
                retry_rx.poll(),
                Some((expected_stage, TransportFailure::Io))
            );
        }

        conn.complete();
        coord.complete();
        stop_source.complete();
    }
}

#[test]
fn a_clean_h1_release_reaches_the_coordinator_before_terminal_delivery() {
    struct FollowUpProbe {
        coordinator: Arc<ClientCoordinator<NoRetryPolicy>>,
        delivered: Arc<AtomicBool>,
    }

    impl ResponseDelivery for FollowUpProbe {
        fn deliver(&mut self, event: ClientResponseEvent, _: &crate::station::ReadyQueue) {
            if matches!(event, ClientResponseEvent::Complete { .. }) {
                let next = self.coordinator.station().take_pending_test_event();
                assert!(matches!(
                    next,
                    Some(CoordEvent::H1CallDone {
                        call_id: 41,
                        release: H1ReleaseKind::CleanIdle { .. },
                        ..
                    })
                ));
                self.delivered.store(true, Ordering::Relaxed);
            }
        }
    }

    let stop = ClientStopSource::new();
    let config = Arc::new(ClientConfig::default());
    let clock = Clock::wall();
    let coord = ClientCoordinator::<NoRetryPolicy>::new(
        Arc::clone(&config),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        Weak::new(),
        clock.clone(),
        None,
        None,
        ConnectionPool::new(config.pool).unwrap(),
        Arc::clone(&stop),
        Timeouts::new(),
    );
    let conn = ClientConnSource::new(
        7,
        Arc::clone(&config),
        Arc::new(ClientCounters::new()),
        Weak::new(),
        clock,
        Arc::downgrade(&coord),
        Arc::clone(&stop),
        Arc::new(AtomicBool::new(false)),
        Timeouts::with_capacity(1).unwrap(),
    );
    let delivered = Arc::new(AtomicBool::new(false));
    let mut call = make_post_call(41, Arc::new(AtomicUsize::new(0)));
    call.request = call
        .request
        .with_authority(crate::message::Authority::parse_static("localhost").unwrap());
    call.delivery = Box::new(FollowUpProbe {
        coordinator: Arc::clone(&coord),
        delivered: Arc::clone(&delivered),
    });
    let mut h1 = H1ClientConn::new(config.h1).unwrap();
    h1.start_request_fixed(
        &call.request,
        call.body.clone(),
        ConnectionMode::KeepAlive,
        &mut PieceChain::empty(),
    )
    .unwrap();
    {
        let mut state = conn.state.enter();
        state.proto = TcpProto::Http1(Box::new(h1));
        state.h1_call = Some(ActiveH1Call {
            call,
            request_body_done: true,
            response_keep_alive: true,
            is_read_to_close: false,
            accounting: BodyAccounting::unbounded(),
        });
        conn.feed_tcp_plaintext(
            &mut state,
            Piece::from_static(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"),
        );
    }
    assert!(delivered.load(Ordering::Relaxed));
    conn.complete();
    coord.complete();
    stop.complete();
}
