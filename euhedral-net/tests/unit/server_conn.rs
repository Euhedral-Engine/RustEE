use std::net::{TcpListener, TcpStream};
use std::sync::OnceLock;
use std::sync::atomic::AtomicU32;

use euhedral_core::frames::BenchmarkFrame;
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::testing::StepClock;
use euhedral_io::{AsyncIoOptions, IoBuf, VectoredBuf};

use crate::frame::{
    CommunicationMethod, DetachedResponder, RouteDecision, ServerInbound, ServerResponder,
};
use crate::message::RequestHead;
use crate::station::timeout_tests::Capture;

use super::super::test_support::FailReposter;
use super::super::{HttpServerConfigError, SocketHandoff};
use super::*;

#[derive(Clone)]
struct NoService;

impl HttpService for NoService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        Ok(())
    }
}

struct Rig<S: HttpService = NoService> {
    source: Arc<TcpConnSource<S>>,
    barrier: Arc<StopBarrier>,
    frames: Consumer<FrameBox, Single>,
    clock: Arc<StepClock>,
}

impl Rig {
    fn new() -> Self {
        Self::with_io(Weak::new())
    }

    fn with_io(io: Weak<AsyncIo>) -> Self {
        Self::with_service(NoService, io)
    }
}

impl<S: HttpService> Rig<S> {
    fn with_service(service: S, io: Weak<AsyncIo>) -> Self {
        Self::with_config(service, io, HttpServerConfig::default())
    }

    fn with_config(service: S, io: Weak<AsyncIo>, config: HttpServerConfig) -> Self {
        let clock = StepClock::new();
        let barrier = StopBarrier::new(1);
        #[cfg(feature = "tls")]
        let current_tls = config.tls.clone();
        let counters = Arc::new(HttpServerCounters::new());
        counters
            .try_reserve_tcp_connection(config.max_connections)
            .unwrap();
        let source = TcpConnSource::new(
            1,
            Arc::new(config),
            #[cfg(feature = "tls")]
            current_tls,
            service,
            io,
            Clock::stepped(Arc::clone(&clock)),
            counters,
            Arc::clone(&barrier),
        )
        .unwrap();
        let (_, queue_producer, frames) = MpscQueue::<FrameBox>::with_pool_and_handles(32, 2);
        source.clone().add_downstream(Arc::new(Capture {
            producer: queue_producer,
        }));
        Self {
            source,
            barrier,
            frames,
            clock,
        }
    }

    fn pull_ready_frame(&mut self) -> Option<FrameBox> {
        let mut out = None;
        self.source.pull(&mut |f| out = Some(f), &mut |_| false, 1);
        out
    }
}

#[test]
fn an_idle_conn_is_visited_without_taking_its_key_or_entering_its_state() {
    let mut rig = Rig::new();
    let inside = rig.source.state.enter();

    rig.source.request(1);

    drop(inside);
    assert!(rig.frames.poll().is_none(), "an idle visit pushed the key");
    assert!(
        rig.source.key.take().is_some(),
        "an idle visit left the key out"
    );
}

#[test]
fn an_idle_conn_runs_a_due_drain_limit_once_a_stop_has_started() {
    let mut rig = Rig::new();
    {
        let mut state = rig.source.state.enter();
        let at = state.clock.now() + Duration::from_secs(10);
        state.drain_limit = Some(
            state
                .timeouts
                .arm(at, ConnTimer::DrainLimit)
                .ok()
                .unwrap()
                .generation,
        );
    }
    assert!(rig.barrier.begin_stop());
    rig.clock.advance_by(Duration::from_secs(10));

    rig.source.request(1);

    let key = rig
        .frames
        .poll()
        .expect("an idle visit ignored the due drain limit");
    DefaultExecutor::new().run(key);
    assert!(rig.source.state.enter().escalated);
}

#[test]
fn a_control_message_wakes_an_idle_conn_before_any_stop_starts() {
    let mut rig = Rig::new();
    rig.source
        .post_control(ConnControl::DrainOrStop(StopPolicy::immediate()));

    rig.source.request(1);

    let key = rig
        .frames
        .poll()
        .expect("the pending control message was ignored");
    DefaultExecutor::new().run(key);
    assert!(rig.source.state.enter().stop_policy.is_some());
}

#[test]
fn a_keep_alive_connection_still_sending_when_a_stop_arrives_closes_once_sent() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let rig = Rig::with_io(Arc::downgrade(&io));
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");

    assert!(rig.barrier.begin_stop());
    let mut state = rig.source.state.enter();
    assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
    // A keep-alive response has completed and its bytes are still waiting to be sent.
    state
        .conn
        .as_mut()
        .expect("connection")
        .tx_plain
        .push(Piece::from_static(
            b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n",
        ));

    rig.source
        .on_drain_or_stop(&mut state, StopPolicy::default());

    // The send finishes, and the next visit has to close the connection.
    state.conn.as_mut().expect("connection").tx_plain = PieceChain::empty();
    rig.source.drive_conn(&mut state);

    assert!(
        state.conn.is_none(),
        "a connection that finished sending after the stop outlived it"
    );
    drop(client);
}

/// A service whose every classified request posts another request onto the connection, as a stream
/// of pipelined traffic that never stops would.
#[derive(Clone)]
struct Reposter {
    conn: Arc<OnceLock<Weak<TcpConnSource<Reposter>>>>,
    classified: Arc<AtomicU32>,
}

const REQUEST: &[u8] = b"GET / HTTP/1.1\r\nHost: x\r\n\r\n";

fn post_request<S: HttpService>(conn: &TcpConnSource<S>) {
    conn.post_control(ConnControl::RecvDone(IoDone {
        buf: IoBuf {
            bytes: REQUEST.to_vec(),
            filled: REQUEST.len(),
        },
        result: Ok(REQUEST.len()),
    }));
}

impl HttpService for Reposter {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        let seen = self.classified.fetch_add(1, Ordering::Relaxed);
        if seen < 2 {
            let conn = self.conn.get().and_then(Weak::upgrade).expect("conn");
            post_request(&conn);
        }
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: false,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        Ok(())
    }
}

#[test]
fn a_stream_of_control_posts_does_not_hold_a_due_drain_limit_back() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let service = Reposter {
        conn: Arc::new(OnceLock::new()),
        classified: Arc::new(AtomicU32::new(0)),
    };
    let mut rig = Rig::with_service(service.clone(), Arc::downgrade(&io));
    service
        .conn
        .set(Arc::downgrade(&rig.source))
        .expect("set conn once");
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let _client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
        let at = state.clock.now() + Duration::from_secs(10);
        state.drain_limit = Some(
            state
                .timeouts
                .arm(at, ConnTimer::DrainLimit)
                .ok()
                .unwrap()
                .generation,
        );
    }
    post_request(&rig.source);
    assert!(rig.barrier.begin_stop());
    rig.clock.advance_by(Duration::from_secs(10));

    rig.source.request(1);
    let key = rig.frames.poll().expect("the posted request was ignored");
    DefaultExecutor::new().run(key);

    assert!(
        rig.source.state.enter().escalated,
        "the due drain limit waited for the stream of posts"
    );
    assert_eq!(
        service.classified.load(Ordering::Relaxed),
        1,
        "the visit took events posted after it began"
    );
}

#[test]
fn a_visit_takes_only_the_frame_control_events_queued_when_it_began() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let reposter = FailReposter::new();
    let config = HttpServerConfig {
        error_formatter: Arc::new(Arc::clone(&reposter)),
        ..HttpServerConfig::default()
    };
    let mut rig = Rig::with_config(NoService, Arc::downgrade(&io), config);
    reposter
        .frame_control
        .set(rig.source.frame_control_tx.clone())
        .map_err(drop)
        .expect("set frame control once");
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let _client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
    }
    // Pipeline three unary requests in one visit so three streams open on the connection.
    for _ in 0..3 {
        post_request(&rig.source);
    }
    rig.source.request(1);
    let key = rig.frames.poll().expect("the posted requests were ignored");
    DefaultExecutor::new().run(key);
    let tokens: Vec<StreamToken> = {
        let state = rig.source.state.enter();
        state
            .conn
            .as_ref()
            .expect("connection")
            .streams
            .values()
            .map(|s| s.token)
            .collect()
    };
    assert_eq!(
        tokens.len(),
        3,
        "three pipelined requests must open streams"
    );
    reposter
        .tokens
        .set(tokens.clone())
        .expect("set tokens once");
    {
        let mut state = rig.source.state.enter();
        let at = state.clock.now() + Duration::from_secs(10);
        state.drain_limit = Some(
            state
                .timeouts
                .arm(at, ConnTimer::DrainLimit)
                .ok()
                .unwrap()
                .generation,
        );
    }
    let first = ControlEvent::FailFromFrame {
        token: tokens[0],
        origin: ServerErrorOrigin::HandlerFailed,
    };
    assert!(
        rig.source.frame_control_tx.offer(first).is_ok(),
        "the frame control queue refused the first failure"
    );
    assert!(rig.barrier.begin_stop());
    rig.clock.advance_by(Duration::from_secs(10));

    // Request enough demand to drain the three ready request frames AND push the key.
    rig.source.request(16);
    let mut queued = Vec::new();
    while let Some(frame) = rig.frames.poll() {
        queued.push(frame);
    }
    let key = queued.pop().expect("the posted failure was ignored");
    DefaultExecutor::new().run(key);

    assert!(
        rig.source.state.enter().escalated,
        "the due drain limit waited for the stream of frame control posts"
    );
    assert_eq!(
        reposter.formatted.load(Ordering::Relaxed),
        1,
        "the visit took frame control events posted after it began"
    );
}

#[derive(Clone)]
struct DetachingReadLimitService {
    detached: Arc<MpscQueue<DetachedResponder>>,
}

impl HttpService for DetachingReadLimitService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        let method = if head.target.as_slice() == b"/upload" {
            CommunicationMethod::ClientStream
        } else {
            CommunicationMethod::SingleResponse
        };
        RouteDecision::Handle {
            method,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let Some(d) = responder.take() {
            self.detached
                .producer()
                .offer(d)
                .expect("detached queue space");
        }
        Ok(())
    }
}

fn post_bytes<S: HttpService>(conn: &TcpConnSource<S>, bytes: &[u8]) {
    conn.post_control(ConnControl::RecvDone(IoDone {
        buf: IoBuf {
            bytes: bytes.to_vec(),
            filled: bytes.len(),
        },
        result: Ok(bytes.len()),
    }));
}

fn run_visit_and_ready_frames<S: HttpService>(rig: &mut Rig<S>) {
    rig.source.request(16);
    while let Some(frame) = rig.frames.poll() {
        DefaultExecutor::new().run(frame);
        rig.source.request(16);
    }
}

fn reap_io_into_conn<S: HttpService>(io: &AsyncIo, rig: &mut Rig<S>) -> usize {
    let reaped = io.reap();
    let mut frames = Vec::new();
    io.pull(&mut |f| frames.push(f), &mut |_| false, 64);
    for frame in frames {
        DefaultExecutor::new().run(frame);
    }
    run_visit_and_ready_frames(rig);
    reaped
}

fn reap_io_until<S: HttpService>(
    io: &AsyncIo,
    rig: &mut Rig<S>,
    what: &str,
    mut pred: impl FnMut(&mut Rig<S>) -> bool,
) {
    let deadline = Instant::now() + Duration::from_secs(5);
    while !pred(rig) {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        reap_io_into_conn(io, rig);
    }
}

fn conn_rx_limit<S: HttpService>(rig: &Rig<S>) -> Option<Duration> {
    let state = rig.source.state.enter();
    let conn = state.conn.as_ref().expect("active connection");
    conn.rx_read_limit(
        state.config.idle_limit,
        state.config.header_read_limit,
        state.config.body_read_limit,
        #[cfg(feature = "tls")]
        state.current_tls.as_ref().and_then(|t| t.handshake_limit()),
    )
}

#[test]
fn h1_body_read_limit_disarms_after_request_ended_and_aborts_stalled_body() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let idle_limit = Duration::from_secs(60);
    let header_limit = Duration::from_secs(15);
    let body_limit = Duration::from_secs(30);
    let config = HttpServerConfig {
        idle_limit: Some(idle_limit),
        header_read_limit: Some(header_limit),
        body_read_limit: Some(body_limit),
        ..HttpServerConfig::default()
    };
    let mut rig = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        config,
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let _client1 = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect 1");
    let (accepted1, _) = listener.accept().expect("accept 1");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, accepted1.into()));
    }

    // 1. Newly accepted idle HTTP/1.1 connection uses idle_limit.
    assert_eq!(conn_rx_limit(&rig), Some(idle_limit));

    // 2. Partial request headers use header_read_limit.
    post_bytes(&rig.source, b"POST /slow HTTP/1.1\r\n");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(conn_rx_limit(&rig), Some(header_limit));

    // 3. Complete headers + partial body (!request_ended) uses body_read_limit.
    post_bytes(&rig.source, b"Host: x\r\nContent-Length: 5\r\n\r\nhe");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(conn_rx_limit(&rig), Some(body_limit));

    // 4. Remaining body bytes arrive -> request_ended == true while DetachedResponder holds reply:
    //    rx_read_limit MUST disarm to None so slow computation is never aborted by body_read_limit.
    post_bytes(&rig.source, b"llo");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig),
        None,
        "body_read_limit must disarm once HTTP/1.1 request_ended is true"
    );

    let mut d1 = detached_rx.poll().expect("detached responder for /slow");
    run_visit_and_ready_frames(&mut rig);
    assert!(
        !d1.is_canceled(),
        "post-request wait must not cancel stream"
    );

    d1.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"done")),
    )
    .expect("delayed respond succeeds");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig),
        Some(idle_limit),
        "idle_limit resumes once HTTP/1.1 response completes"
    );

    // 5. Part (b): with body_read_limit = Some(Duration::ZERO), a client that stalls mid-body
    //    (!request_ended) arms LimitPassed on AsyncIo and aborts the connection deterministically.
    let io_zero = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q2 = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx2) = detached_q2.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig_zero = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q2),
        },
        Arc::downgrade(&io_zero),
        HttpServerConfig {
            idle_limit: None,
            header_read_limit: None,
            body_read_limit: Some(Duration::ZERO),
            ..HttpServerConfig::default()
        },
    );
    let _client2 = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect 2");
    let (accepted2, _) = listener.accept().expect("accept 2");
    {
        let mut state = rig_zero.source.state.enter();
        assert!(
            rig_zero
                .source
                .on_accept_socket(&mut state, accepted2.into())
        );
    }
    post_bytes(
        &rig_zero.source,
        b"POST /upload HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n",
    );
    run_visit_and_ready_frames(&mut rig_zero);
    let d2 = detached_rx2
        .poll()
        .expect("detached responder for stalled /upload");
    reap_io_until(
        &io_zero,
        &mut rig_zero,
        "stalled HTTP/1.1 mid-body read timeout",
        |_| d2.is_canceled(),
    );
}

#[cfg(feature = "http2")]
#[test]
fn h2_body_read_limit_disarms_once_all_active_request_bodies_end_and_aborts_stalled_body() {
    use crate::message::{Authority, Method, Scheme};
    use crate::proto::h2::H2Config;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let idle_limit = Duration::from_secs(60);
    let header_limit = Duration::from_secs(15);
    let body_limit = Duration::from_secs(30);
    let mut config = HttpServerConfig {
        idle_limit: Some(idle_limit),
        header_read_limit: Some(header_limit),
        body_read_limit: Some(body_limit),
        ..HttpServerConfig::default()
    };
    config.h2.enable_h2c_prior_knowledge = true;

    let mut rig = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        config,
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let _client1 = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect 1");
    let (accepted1, _) = listener.accept().expect("accept 1");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, accepted1.into()));
    }

    assert_eq!(conn_rx_limit(&rig), Some(header_limit));

    let mut h2_client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let drain_h2 = |h2: &mut H2Conn| -> Vec<u8> {
        let mut chain = PieceChain::empty();
        while h2.has_pending_write() {
            if h2.poll_write(&mut chain, 64 * 1024) == 0 {
                break;
            }
        }
        chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect()
    };

    let preface = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &preface);
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(conn_rx_limit(&rig), Some(idle_limit));

    let req_done = RequestHead::new(Method::Get, Piece::from_static(b"/slow"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let s1 = h2_client.open_request(&req_done, true).unwrap();
    let req_open = RequestHead::new(Method::Post, Piece::from_static(b"/upload"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let s3 = h2_client.open_request(&req_open, false).unwrap();
    assert_eq!((s1, s3), (1, 3));
    let wire_open = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &wire_open);
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig),
        Some(body_limit),
        "body_read_limit must stay armed while Stream 3 still has !request_ended"
    );

    h2_client
        .send_data(s3, PieceChain::single(Piece::from_static(b"payload")), true)
        .unwrap();
    let wire_fin = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &wire_fin);
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig),
        None,
        "body_read_limit must disarm once every active H2 stream has request_ended == true"
    );

    let mut d_first = detached_rx.poll().expect("detached 1");
    let mut d_second = detached_rx.poll().expect("detached 2");
    run_visit_and_ready_frames(&mut rig);
    assert!(!d_first.is_canceled() && !d_second.is_canceled());

    d_first
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"r1")),
        )
        .expect("respond 1");
    d_second
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"r2")),
        )
        .expect("respond 2");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig),
        Some(idle_limit),
        "idle_limit resumes once all active H2 streams complete"
    );

    let io_zero = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q2 = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx2) = detached_q2.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut zero_cfg = HttpServerConfig {
        idle_limit: None,
        header_read_limit: None,
        body_read_limit: Some(Duration::ZERO),
        ..HttpServerConfig::default()
    };
    zero_cfg.h2.enable_h2c_prior_knowledge = true;
    let mut rig_zero = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q2),
        },
        Arc::downgrade(&io_zero),
        zero_cfg,
    );
    let _client2 = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect 2");
    let (accepted2, _) = listener.accept().expect("accept 2");
    {
        let mut state = rig_zero.source.state.enter();
        assert!(
            rig_zero
                .source
                .on_accept_socket(&mut state, accepted2.into())
        );
    }
    let mut h2_stalled = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let _ = h2_stalled.open_request(&req_open, false).unwrap();
    let stalled_wire = drain_h2(&mut h2_stalled);
    post_bytes(&rig_zero.source, &stalled_wire);
    run_visit_and_ready_frames(&mut rig_zero);
    let d_stalled = detached_rx2.poll().expect("stalled H2 detached responder");

    reap_io_until(
        &io_zero,
        &mut rig_zero,
        "stalled H2 mid-body read timeout",
        |_| d_stalled.is_canceled(),
    );
}

#[test]
fn h1_post_request_rearms_idle_limit_and_pipelined_header_limit_without_recv_done() {
    use std::io::Read;

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");

    // (a) After a request_ended == true HTTP/1.1 request completes via DetachedResponder::respond,
    //     a silent keep-alive connection cancels its parked limit: None recv, re-arms
    //     Some(idle_limit = Duration::ZERO), and closes cleanly on idle timeout.
    let io_idle = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q1 = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx1) = detached_q1.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig_idle = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q1),
        },
        Arc::downgrade(&io_idle),
        HttpServerConfig {
            idle_limit: Some(Duration::ZERO),
            header_read_limit: None,
            body_read_limit: None,
            ..HttpServerConfig::default()
        },
    );
    let _client_idle =
        std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect idle");
    let (accepted_idle, _) = listener.accept().expect("accept idle");
    {
        let mut state = rig_idle.source.state.enter();
        assert!(
            rig_idle
                .source
                .on_accept_socket(&mut state, accepted_idle.into())
        );
    }
    post_bytes(&rig_idle.source, b"GET /slow HTTP/1.1\r\nHost: x\r\n\r\n");
    run_visit_and_ready_frames(&mut rig_idle);
    let mut d_idle = detached_rx1.poll().expect("detached responder");
    {
        let state = rig_idle.source.state.enter();
        let conn = state.conn.as_ref().expect("active conn");
        assert!(conn.in_flight_rx.is_some());
        assert_eq!(conn.in_flight_rx_limit, None);
    }
    reap_io_into_conn(&io_idle, &mut rig_idle);
    assert!(
        !d_idle.is_canceled(),
        "limit: None recv must stay parked while response is computing"
    );

    d_idle
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"ok")),
        )
        .expect("respond 200");
    run_visit_and_ready_frames(&mut rig_idle);
    reap_io_until(
        &io_idle,
        &mut rig_idle,
        "HTTP/1.1 keep-alive connection to cancel None recv, re-arm idle_limit=0, and close",
        |r| r.source.state.enter().conn.is_none(),
    );

    // (b) Pipelined partial HTTP/1.1 bytes behind request 1 cancel limit: None once request 1
    //     responds, re-arm Some(header_read_limit = Duration::ZERO), emit 408, and close.
    let io_hdr = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q2 = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx2) = detached_q2.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig_hdr = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q2),
        },
        Arc::downgrade(&io_hdr),
        HttpServerConfig {
            idle_limit: None,
            header_read_limit: Some(Duration::ZERO),
            body_read_limit: None,
            ..HttpServerConfig::default()
        },
    );
    let mut client_hdr =
        std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect hdr");
    client_hdr
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted_hdr, _) = listener.accept().expect("accept hdr");
    {
        let mut state = rig_hdr.source.state.enter();
        assert!(
            rig_hdr
                .source
                .on_accept_socket(&mut state, accepted_hdr.into())
        );
    }
    post_bytes(
        &rig_hdr.source,
        b"GET /slow HTTP/1.1\r\nHost: x\r\n\r\nGET /incomplete HTTP/1.1\r\n",
    );
    run_visit_and_ready_frames(&mut rig_hdr);
    let mut d_hdr = detached_rx2.poll().expect("detached responder for req 1");
    {
        let state = rig_hdr.source.state.enter();
        let conn = state.conn.as_ref().expect("active conn");
        assert!(conn.in_flight_rx.is_some());
        assert_eq!(conn.in_flight_rx_limit, None);
    }

    d_hdr
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"first")),
        )
        .expect("respond req 1");
    run_visit_and_ready_frames(&mut rig_hdr);
    reap_io_until(
        &io_hdr,
        &mut rig_hdr,
        "pipelined partial HTTP/1.1 headers to re-arm header_read_limit=0 and close with 408",
        |r| r.source.state.enter().conn.is_none(),
    );
    let mut wire_out = Vec::new();
    client_hdr
        .read_to_end(&mut wire_out)
        .expect("read 200 + 408 before EOF");
    let wire_str = String::from_utf8_lossy(&wire_out);
    assert!(
        wire_str.contains("HTTP/1.1 200 OK") && wire_str.contains("HTTP/1.1 408"),
        "expected 200 for request 1 followed by 408 on pipelined partial headers, got: {wire_str:?}"
    );
}

#[cfg(feature = "http2")]
#[test]
fn h2_rearms_rx_limits_across_sibling_failure_completed_response_and_idle_timeout() {
    use crate::message::{Authority, Method, Scheme};
    use crate::proto::h2::H2Config;

    let drain_h2 = |h2: &mut H2Conn| -> Vec<u8> {
        let mut chain = PieceChain::empty();
        while h2.has_pending_write() {
            if h2.poll_write(&mut chain, 64 * 1024) == 0 {
                break;
            }
        }
        chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect()
    };

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut cfg = HttpServerConfig {
        idle_limit: Some(Duration::ZERO),
        header_read_limit: None,
        body_read_limit: Some(Duration::ZERO),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;

    let mut rig = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        cfg,
    );
    let _client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
    }

    let mut h2_client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let req_open = RequestHead::new(Method::Post, Piece::from_static(b"/upload"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let req_done = RequestHead::new(Method::Get, Piece::from_static(b"/slow"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let s1 = h2_client.open_request(&req_open, false).unwrap();
    let s3 = h2_client.open_request(&req_done, true).unwrap();
    assert_eq!((s1, s3), (1, 3));
    let wire = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &wire);
    run_visit_and_ready_frames(&mut rig);

    let d1 = detached_rx.poll().expect("detached stream 1");
    let mut d3 = detached_rx.poll().expect("detached stream 3");
    let first_rx_op = {
        let state = rig.source.state.enter();
        let conn = state.conn.as_ref().expect("active conn");
        assert_eq!(conn.in_flight_rx_limit, Some(Duration::ZERO));
        conn.in_flight_rx.expect("in_flight_rx armed")
    };

    drop(d1);
    run_visit_and_ready_frames(&mut rig);
    reap_io_until(
        &io,
        &mut rig,
        "H2 unfinished stream 1 failure to cancel body_limit recv and re-arm limit: None",
        |r| {
            let state = r.source.state.enter();
            state.conn.as_ref().is_some_and(|conn| {
                conn.in_flight_rx.is_some_and(|op| op != first_rx_op)
                    && conn.in_flight_rx_limit.is_none()
                    && !conn.in_flight_rx_canceling
            })
        },
    );
    assert!(
        !d3.is_canceled(),
        "completed-request sibling stream 3 must survive after stream 1 fails"
    );

    {
        let state = rig.source.state.enter();
        let conn = state.conn.as_ref().expect("active conn");
        if let ConnProto::Http2(h2) = &conn.proto {
            assert_eq!(
                h2.active_stream_ids(),
                vec![3],
                "failed !request_ended stream 1 must be removed from H2Conn after 500 + RST_STREAM"
            );
        } else {
            panic!("expected Http2");
        }
    }

    d3.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"s3-ok")),
    )
    .expect("stream 3 respond");
    run_visit_and_ready_frames(&mut rig);
    reap_io_until(
        &io,
        &mut rig,
        "H2 keep-alive connection to re-arm idle_limit=0 after stream 3 completes and close",
        |r| r.source.state.enter().conn.is_none(),
    );

    let io_done = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q_done = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx_done) = detached_q_done.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut cfg_done = HttpServerConfig::default();
    cfg_done.h2.enable_h2c_prior_knowledge = true;
    let mut rig_done = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q_done),
        },
        Arc::downgrade(&io_done),
        cfg_done,
    );
    let mut client_done =
        std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect done");
    client_done
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted_done, _) = listener.accept().expect("accept done");
    {
        let mut state = rig_done.source.state.enter();
        assert!(
            rig_done
                .source
                .on_accept_socket(&mut state, accepted_done.into())
        );
    }
    let mut h2_client_done = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let sid_done = h2_client_done.open_request(&req_open, false).unwrap();
    let wire_done = drain_h2(&mut h2_client_done);
    post_bytes(&rig_done.source, &wire_done);
    run_visit_and_ready_frames(&mut rig_done);
    let mut d_done = detached_rx_done.poll().expect("detached /upload");
    let tok_done = d_done.token();
    d_done
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"early-200")),
        )
        .expect("early 200 on !request_ended stream");
    run_visit_and_ready_frames(&mut rig_done);
    {
        let mut state = rig_done.source.state.enter();
        assert_eq!(state.conn.as_ref().unwrap().streams.len(), 1);
        rig_done
            .source
            .on_fail_from_frame(&mut state, tok_done, ServerErrorOrigin::HandlerFailed);
        rig_done.source.drive_conn(&mut state);
        let conn = state.conn.as_ref().unwrap();
        assert!(conn.streams.is_empty());
        if let ConnProto::Http2(h2) = &conn.proto {
            assert!(h2.active_stream_ids().is_empty());
        }
    }
    let mut events = Vec::new();
    let mut saw_200 = false;
    let mut saw_body = Vec::new();
    let mut saw_no_error_rst = false;
    let deadline = Instant::now() + Duration::from_secs(5);
    while !(saw_200 && saw_body == b"early-200" && saw_no_error_rst) {
        assert!(
            Instant::now() < deadline,
            "timed out reading 200 + RST_STREAM(NO_ERROR)"
        );
        reap_io_into_conn(&io_done, &mut rig_done);
        let mut buf = [0u8; 4096];
        let n = std::io::Read::read(&mut client_done, &mut buf).expect("read h2 wire");
        if n > 0 {
            h2_client_done
                .feed(Piece::from(buf[..n].to_vec()), &mut events)
                .expect("feed h2 wire");
            for ev in events.drain(..) {
                match ev {
                    H2Event::ResponseHeaders {
                        stream_id, head, ..
                    } if stream_id == sid_done => {
                        assert_eq!(head.status, 200);
                        saw_200 = true;
                    }
                    H2Event::Data {
                        stream_id, data, ..
                    } if stream_id == sid_done => {
                        saw_body.extend_from_slice(data.as_slice());
                    }
                    H2Event::StreamReset {
                        stream_id, error, ..
                    } if stream_id == sid_done => {
                        assert_eq!(error, crate::error::ProtocolError::NoError);
                        saw_no_error_rst = true;
                    }
                    _ => {}
                }
            }
        }
    }
}

#[cfg(feature = "http2")]
#[test]
fn h2_send_error_on_open_client_stream_tears_down_inbound_stream_and_stops_recv() {
    use std::io::Read;

    use crate::message::{Authority, HeaderList, Method, Scheme};
    use crate::proto::h2::H2Config;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut cfg = HttpServerConfig::default();
    cfg.h2.enable_h2c_prior_knowledge = true;
    let mut rig = Rig::with_config(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        cfg,
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    client
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
    }

    let drain_h2 = |h2: &mut H2Conn| -> Vec<u8> {
        let mut chain = PieceChain::empty();
        while h2.has_pending_write() {
            if h2.poll_write(&mut chain, 64 * 1024) == 0 {
                break;
            }
        }
        chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect()
    };

    let mut h2_client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let req_open = RequestHead::new(Method::Post, Piece::from_static(b"/upload"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let req_done = RequestHead::new(Method::Get, Piece::from_static(b"/slow"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let s1 = h2_client.open_request(&req_open, false).unwrap();
    let s3 = h2_client.open_request(&req_done, true).unwrap();
    let wire = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &wire);
    run_visit_and_ready_frames(&mut rig);

    let mut d1 = detached_rx.poll().expect("detached s1");
    let mut d3 = detached_rx.poll().expect("detached s3");

    d1.send_error(
        422,
        ServerErrorOrigin::HandlerFailed,
        HeaderList::new(),
        PieceChain::single(Piece::from_static(b"invalid-stream")),
    )
    .expect("send_error 422 on open ClientStream");
    d3.send_error(
        503,
        ServerErrorOrigin::HandlerFailed,
        HeaderList::new(),
        PieceChain::single(Piece::from_static(b"busy")),
    )
    .expect("send_error 503 on ended request");
    run_visit_and_ready_frames(&mut rig);

    assert!(
        d1.is_canceled(),
        "send_error on !request_ended stream must cancel cancel_handle"
    );
    assert!(
        !d3.is_canceled(),
        "send_error on request_ended stream must not mark canceled"
    );

    {
        let state = rig.source.state.enter();
        let conn = state.conn.as_ref().expect("active conn");
        assert!(conn.streams.is_empty());
        assert!(conn.h2_id_to_gen.is_empty());
        if let ConnProto::Http2(h2) = &conn.proto {
            assert!(h2.active_stream_ids().is_empty());
        } else {
            panic!("expected Http2");
        }
    }

    let mut events = Vec::new();
    let mut saw_422 = false;
    let mut saw_422_body = Vec::new();
    let mut saw_s1_no_error_rst = false;
    let mut saw_503 = false;
    let deadline = Instant::now() + Duration::from_secs(5);
    while !(saw_422 && saw_422_body == b"invalid-stream" && saw_s1_no_error_rst && saw_503) {
        assert!(
            Instant::now() < deadline,
            "timed out reading H2 422 + RST_STREAM(NO_ERROR) + 503"
        );
        reap_io_into_conn(&io, &mut rig);
        let mut buf = [0u8; 4096];
        let n = client.read(&mut buf).expect("read server H2 wire");
        if n > 0 {
            h2_client
                .feed(Piece::from(buf[..n].to_vec()), &mut events)
                .expect("feed server H2 wire");
            for ev in events.drain(..) {
                match ev {
                    H2Event::ResponseHeaders {
                        stream_id, head, ..
                    } if stream_id == s1 => {
                        assert_eq!(head.status, 422);
                        saw_422 = true;
                    }
                    H2Event::Data {
                        stream_id, data, ..
                    } if stream_id == s1 => {
                        saw_422_body.extend_from_slice(data.as_slice());
                    }
                    H2Event::StreamReset {
                        stream_id, error, ..
                    } if stream_id == s1 => {
                        assert_eq!(error, crate::error::ProtocolError::NoError);
                        saw_s1_no_error_rst = true;
                    }
                    H2Event::ResponseHeaders {
                        stream_id, head, ..
                    } if stream_id == s3 => {
                        assert_eq!(head.status, 503);
                        saw_503 = true;
                    }
                    _ => {}
                }
            }
        }
    }
}

#[derive(Clone)]
struct StreamDetachService {
    detached: Arc<MpscQueue<DetachedResponder>>,
}

impl HttpService for StreamDetachService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::ServerStream,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if matches!(inbound, ServerInbound::Request { .. })
            && let Some(d) = responder.take()
        {
            let _ = self.detached.producer().offer(d);
        }
        Ok(())
    }
}

struct WakeupTagFrame;
impl Frame for WakeupTagFrame {}

#[test]
fn h1_stalled_tx_budget_isolates_sibling_connection_and_wakes_on_send_done() {
    use crate::error::RefuseReason;
    use std::io::Read;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q1 = Arc::new(MpscQueue::<DetachedResponder>::with_pool(8, 1));
    let Some(mut detached_rx1) = detached_q1.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let detached_q2 = Arc::new(MpscQueue::<DetachedResponder>::with_pool(8, 1));
    let Some(mut detached_rx2) = detached_q2.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let cfg = HttpServerConfig {
        max_stream_tx_bytes: Some(16),
        ..HttpServerConfig::default()
    };
    let mut rig1 = Rig::with_config(
        StreamDetachService {
            detached: Arc::clone(&detached_q1),
        },
        Arc::downgrade(&io),
        cfg.clone(),
    );
    let mut rig2 = Rig::with_config(
        StreamDetachService {
            detached: Arc::clone(&detached_q2),
        },
        Arc::downgrade(&io),
        cfg,
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let addr = listener.local_addr().unwrap();
    let _client1 = std::net::TcpStream::connect(addr).expect("connect c1");
    let (acc1, _) = listener.accept().expect("accept c1");
    let mut client2 = std::net::TcpStream::connect(addr).expect("connect c2");
    client2
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (acc2, _) = listener.accept().expect("accept c2");

    {
        let mut st1 = rig1.source.state.enter();
        assert!(rig1.source.on_accept_socket(&mut st1, acc1.into()));
        let mut st2 = rig2.source.state.enter();
        assert!(rig2.source.on_accept_socket(&mut st2, acc2.into()));
    }

    let req = b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n";
    post_bytes(&rig1.source, req);
    post_bytes(&rig2.source, req);
    run_visit_and_ready_frames(&mut rig1);
    run_visit_and_ready_frames(&mut rig2);

    let mut d1 = detached_rx1.poll().expect("detached c1");
    let mut d2 = detached_rx2.poll().expect("detached c2");
    let s1 = d1.open_stream(ResponseHead::new(200)).expect("open s1");
    let s2 = d2.open_stream(ResponseHead::new(200)).expect("open s2");
    assert_eq!(s1.max_tx_bytes(), Some(16));
    assert_eq!(s2.max_tx_bytes(), Some(16));

    run_visit_and_ready_frames(&mut rig1);
    let held_op = {
        let st = rig1.source.state.enter();
        st.conn
            .as_ref()
            .expect("c1 active")
            .in_flight_tx
            .expect("c1 header send in flight")
    };
    reap_io_until(&io, &mut rig1, "c1 header send completes", |r| {
        let st = r.source.state.enter();
        st.conn
            .as_ref()
            .is_some_and(|c| c.in_flight_tx.is_none() && c.tx_wire.is_empty())
    });

    // Mark c1's in_flight_tx occupied so subsequent wire bytes stay buffered in tx_wire.
    {
        let mut st = rig1.source.state.enter();
        st.conn.as_mut().expect("c1 active").in_flight_tx = Some(held_op);
    }

    s1.send_pieces(PieceChain::single(Piece::from_static(b"0123456789ab")))
        .expect("send 12 bytes on c1");
    assert_eq!(s1.unsent_bytes(), 12);
    let refused = s1
        .send_pieces(PieceChain::single(Piece::from_static(b"abcdefgh")))
        .expect_err("exceeding max_stream_tx_bytes must refuse");
    assert_eq!(refused.reason, RefuseReason::QueueFull);
    assert_eq!(refused.payload.len_bytes(), 8);
    assert_eq!(s1.unsent_bytes(), 12);

    s1.on_writable(
        12,
        FrameBox::new(FrameHeader::new(0xBEEF_0001), WakeupTagFrame),
    )
    .expect("arm on_writable");
    run_visit_and_ready_frames(&mut rig1);
    assert_eq!(
        s1.unsent_bytes(),
        12,
        "stalled c1 must keep unsent_bytes pinned while in_flight_tx is busy"
    );
    assert!(
        rig1.pull_ready_frame().is_none(),
        "must not wake while stalled"
    );

    // Sibling c2 streams and finishes cleanly with zero HOL blocking.
    s2.send_pieces(PieceChain::single(Piece::from_static(b"sibling-ok!")))
        .expect("send on sibling c2");
    s2.complete().expect("complete sibling c2");
    reap_io_until(&io, &mut rig2, "sibling c2 finishes TX", |r| {
        let st = r.source.state.enter();
        st.conn.as_ref().is_some_and(|c| {
            c.in_flight_tx.is_none() && c.tx_wire.is_empty() && c.streams.is_empty()
        })
    });

    let mut c2_wire = Vec::new();
    let mut tmp = [0u8; 512];
    let deadline = Instant::now() + Duration::from_secs(5);
    while !c2_wire.windows(11).any(|w| w == b"sibling-ok!") {
        assert!(
            Instant::now() < deadline,
            "timed out reading sibling c2 response"
        );
        reap_io_into_conn(&io, &mut rig2);
        let n = client2.read(&mut tmp).expect("read sibling c2");
        c2_wire.extend_from_slice(&tmp[..n]);
    }
    assert_eq!(s1.unsent_bytes(), 12);
    assert!(rig1.pull_ready_frame().is_none());

    // Now complete c1's queued wire bytes via SendDone; wakeup must land in c1's own ready queue!
    let wire_len = {
        let mut st = rig1.source.state.enter();
        let conn1 = st.conn.as_mut().expect("c1");
        let len = conn1.tx_wire.len_bytes();
        conn1.tx_wire = PieceChain::empty();
        conn1.tx_wire_submitted = conn1.tx_wire_submitted.saturating_add(len as u64);
        len
    };
    assert!(wire_len > 12);
    rig1.source
        .post_control(ConnControl::SendDone(Box::new(IoDoneVectored {
            buf: VectoredBuf::new(),
            result: Ok(wire_len),
        })));
    rig1.source.request(1);
    let key = rig1.frames.poll().expect("key frame for SendDone");
    DefaultExecutor::new().run(key);

    assert_eq!(s1.unsent_bytes(), 0);
    let woke = rig1
        .pull_ready_frame()
        .expect("on_writable must fire into TcpConnSource's own ready queue once wire drains");
    assert_eq!(woke.header().id_hash(), 0xBEEF_0001);
}

#[test]
fn escalate_now_closes_stalled_stream_tx_budget_clears_credits_and_wakes_on_writable() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::with_pool(8, 1));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let cfg = HttpServerConfig {
        max_stream_tx_bytes: Some(16),
        ..HttpServerConfig::default()
    };
    let mut rig = Rig::with_config(
        StreamDetachService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        cfg,
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let addr = listener.local_addr().unwrap();
    let _client = std::net::TcpStream::connect(addr).expect("connect");
    let (acc, _) = listener.accept().expect("accept");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, acc.into()));
    }

    let req = b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n";
    post_bytes(&rig.source, req);
    run_visit_and_ready_frames(&mut rig);

    let mut d = detached_rx.poll().expect("detached responder");
    let sender = d.open_stream(ResponseHead::new(200)).expect("open stream");

    run_visit_and_ready_frames(&mut rig);
    let held_op = {
        let st = rig.source.state.enter();
        st.conn
            .as_ref()
            .expect("conn active")
            .in_flight_tx
            .expect("header send in flight")
    };
    reap_io_until(&io, &mut rig, "header send completes", |r| {
        let st = r.source.state.enter();
        st.conn
            .as_ref()
            .is_some_and(|conn| conn.in_flight_tx.is_none() && conn.tx_wire.is_empty())
    });

    {
        let mut st = rig.source.state.enter();
        st.conn.as_mut().expect("conn active").in_flight_tx = Some(held_op);
    }

    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"0123456789ab")))
        .expect("send 12 bytes");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(sender.unsent_bytes(), 12);
    {
        let st = rig.source.state.enter();
        let conn = st.conn.as_ref().expect("conn active");
        assert!(
            !conn.pending_wire_credits.is_empty(),
            "stalled wire bytes must hold pending TX credits"
        );
    }

    sender
        .on_writable(
            12,
            FrameBox::new(FrameHeader::new(0xBEEF_0003), WakeupTagFrame),
        )
        .expect("park on_writable waiter");
    assert!(
        rig.pull_ready_frame().is_none(),
        "must remain parked before EscalateNow"
    );

    rig.source.post_control(ConnControl::EscalateNow);
    rig.source.request(1);
    let key = rig.frames.poll().expect("key frame for EscalateNow");
    DefaultExecutor::new().run(key);

    assert_eq!(sender.unsent_bytes(), 0);
    assert!(sender.is_canceled());
    let woke = rig
        .pull_ready_frame()
        .expect("on_writable wakeup frame must fire into TcpConnSource's own ready queue");
    assert_eq!(woke.header().id_hash(), 0xBEEF_0003);

    {
        let st = rig.source.state.enter();
        if let Some(conn) = st.conn.as_ref() {
            assert!(
                conn.pending_plain_credits.is_empty(),
                "EscalateNow must clear pending_plain_credits"
            );
            assert!(
                conn.pending_wire_credits.is_empty(),
                "EscalateNow must clear pending_wire_credits"
            );
        }
    }
}

#[cfg(feature = "http2")]
#[test]
fn h2_stalled_flow_control_isolates_sibling_stream_and_wakes_on_window_update() {
    use crate::error::RefuseReason;
    use crate::message::{Authority, Method, Scheme};
    use crate::proto::h2::H2Config;
    use std::io::Read;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::with_pool(8, 1));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut cfg = HttpServerConfig {
        max_stream_tx_bytes: Some(16),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    let mut rig = Rig::with_config(
        StreamDetachService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        cfg,
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    client
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut state = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
    }

    let drain_h2 = |h2: &mut H2Conn| -> Vec<u8> {
        let mut chain = PieceChain::empty();
        while h2.has_pending_write() {
            if h2.poll_write(&mut chain, 64 * 1024) == 0 {
                break;
            }
        }
        chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect()
    };

    let h2_client_cfg = H2Config {
        initial_stream_window_bytes: 1,
        stream_window_update_threshold: 1,
        ..H2Config::default()
    };
    let mut h2_client = H2Conn::new(H2Role::Client, h2_client_cfg).unwrap();
    let req1 = RequestHead::new(Method::Get, Piece::from_static(b"/s1"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let req3 = RequestHead::new(Method::Get, Piece::from_static(b"/s3"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let sid1 = h2_client.open_request(&req1, true).unwrap();
    let sid3 = h2_client.open_request(&req3, true).unwrap();
    let wire = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &wire);
    run_visit_and_ready_frames(&mut rig);
    h2_client.credit_stream_recv(sid3, 4096);
    let wu3 = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &wu3);
    run_visit_and_ready_frames(&mut rig);

    let mut d1 = detached_rx.poll().expect("detached s1");
    let mut d3 = detached_rx.poll().expect("detached s3");
    let s1 = d1.open_stream(ResponseHead::new(200)).expect("open s1");
    let s3 = d3.open_stream(ResponseHead::new(200)).expect("open s3");

    s1.send_pieces(PieceChain::single(Piece::from_static(b"X")))
        .expect("exhaust 1-byte window");
    reap_io_until(&io, &mut rig, "s1 1-byte chunk flushed", |r| {
        s1.unsent_bytes() == 0
            && r.source
                .state
                .enter()
                .conn
                .as_ref()
                .unwrap()
                .in_flight_tx
                .is_none()
    });

    s1.send_pieces(PieceChain::single(Piece::from_static(b"0123456789abcdef")))
        .expect("queue 16 bytes into H2Conn");
    reap_io_into_conn(&io, &mut rig);
    assert_eq!(
        s1.unsent_bytes(),
        16,
        "H2 flow-control blocked stream must keep unsent_bytes pinned at 16"
    );

    let refused = s1
        .send_pieces(PieceChain::single(Piece::from_static(b"!")))
        .expect_err("16 + 1 > 16 must refuse");
    assert_eq!(refused.reason, RefuseReason::QueueFull);
    assert_eq!(refused.payload.len_bytes(), 1);

    let woke_fired = Arc::new(AtomicBool::new(false));
    struct FlagFrame(Arc<AtomicBool>);
    impl Frame for FlagFrame {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.0.store(true, Ordering::Release);
            Ok(())
        }
    }
    s1.on_writable(
        16,
        FrameBox::new(
            FrameHeader::new(0xBEEF_0002),
            FlagFrame(Arc::clone(&woke_fired)),
        ),
    )
    .expect("arm s1 on_writable");
    assert!(!woke_fired.load(Ordering::Acquire));

    s3.send_pieces(PieceChain::single(Piece::from_static(b"h2-sibling-ok")))
        .expect("send on s3");
    s3.complete().expect("complete s3");
    reap_io_until(&io, &mut rig, "s3 completes TX", |r| {
        let st = r.source.state.enter();
        st.conn.as_ref().is_some_and(|conn| {
            conn.in_flight_tx.is_none()
                && conn.tx_wire.is_empty()
                && !conn.h2_id_to_gen.contains_key(&sid3)
        })
    });

    let mut events = Vec::new();
    let mut s1_body = Vec::new();
    let mut s3_body = Vec::new();
    let mut s3_done = false;
    let deadline = Instant::now() + Duration::from_secs(5);
    while !s3_done {
        assert!(Instant::now() < deadline, "timed out reading s3");
        reap_io_into_conn(&io, &mut rig);
        let mut buf = [0u8; 4096];
        let n = client.read(&mut buf).expect("read h2 wire");
        h2_client
            .feed(Piece::from(buf[..n].to_vec()), &mut events)
            .expect("feed h2 wire");
        for ev in events.drain(..) {
            if let H2Event::Data {
                stream_id,
                data,
                end_stream,
            } = ev
            {
                if stream_id == sid1 {
                    s1_body.extend_from_slice(data.as_slice());
                } else if stream_id == sid3 {
                    s3_body.extend_from_slice(data.as_slice());
                    if end_stream {
                        s3_done = true;
                    }
                }
            }
        }
    }
    assert_eq!(s3_body, b"h2-sibling-ok");
    assert_eq!(s1_body, b"X");
    assert_eq!(s1.unsent_bytes(), 16);
    assert!(!woke_fired.load(Ordering::Acquire));

    h2_client.credit_stream_recv(sid1, 1024);
    let wu_wire = drain_h2(&mut h2_client);
    post_bytes(&rig.source, &wu_wire);
    reap_io_until(&io, &mut rig, "s1 drains after WINDOW_UPDATE", |_| {
        s1.unsent_bytes() == 0 && woke_fired.load(Ordering::Acquire)
    });

    s1.complete().expect("complete s1");
    let mut s1_done = false;
    while !s1_done {
        assert!(Instant::now() < deadline, "timed out reading s1 completion");
        reap_io_into_conn(&io, &mut rig);
        let mut buf = [0u8; 4096];
        let n = client.read(&mut buf).expect("read s1 wire");
        h2_client
            .feed(Piece::from(buf[..n].to_vec()), &mut events)
            .expect("feed s1 wire");
        for ev in events.drain(..) {
            if let H2Event::Data {
                stream_id,
                data,
                end_stream,
            } = ev
                && stream_id == sid1
            {
                s1_body.extend_from_slice(data.as_slice());
                if end_stream {
                    s1_done = true;
                }
            }
        }
    }
    assert_eq!(s1_body, b"X0123456789abcdef");
}

// ============================================================================
// New Shape-A contract tests: pull/request, Sequencer H1 pipelining, StopBarrier
// ============================================================================

#[derive(Clone)]
struct MixedOrderService;

impl HttpService for MixedOrderService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        if head.target.as_slice().starts_with(b"/ordered") {
            RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
                ordered: true,
                max_body_bytes: None,
            }
        } else {
            RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: false,
                max_body_bytes: None,
            }
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        Ok(())
    }
}

#[test]
fn tcp_conn_pull_hands_out_unordered_stops_on_ordered_and_request_drains_both() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let mut rig = Rig::with_service(MixedOrderService, Arc::downgrade(&io));
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let _client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut st = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
    }

    // Two pipelined unary requests produce two unordered pullable HttpFrames; then an ordered
    // frame and another unordered frame are offered into the connection's own ready queue
    // (modeling ordered waiter + unordered waiter frames).
    post_bytes(
        &rig.source,
        b"GET /u1 HTTP/1.1\r\nHost: x\r\n\r\nGET /u2 HTTP/1.1\r\nHost: x\r\n\r\n",
    );
    rig.source.request(1);
    let key = rig.frames.poll().expect("key frame pushed by request");
    DefaultExecutor::new().run(key);

    // KeyFrame::execute() must NEVER push ready frames directly to downstream.
    assert!(
        rig.frames.poll().is_none(),
        "pump() must enqueue ready frames into ReadyQueue, never push directly to downstream"
    );

    // Offer an ordered frame followed by an unordered frame behind the two HttpFrames.
    let ordered_waiter = BenchmarkFrame::new(0xA001, None).into_box();
    let mut unordered_waiter = BenchmarkFrame::new(0xA002, None);
    unordered_waiter.header_mut().randomize_hash(42);
    assert!(rig.source.ready.offer(ordered_waiter).is_ok());
    assert!(rig.source.ready.offer(unordered_waiter.into_box()).is_ok());

    // pull() hands out the two unordered HttpFrames and stops at the ordered waiter, keeping it
    // peeked (leaving the trailing unordered waiter behind it).
    let mut pulled = Vec::new();
    let n = rig
        .source
        .pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(n, 2);
    assert_eq!(pulled.len(), 2);
    assert!(!pulled[0].header().is_ordered());
    assert!(!pulled[1].header().is_ordered());

    // Subsequent pull() returns 0 because the peeked head is ordered.
    assert_eq!(
        rig.source
            .pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8),
        0
    );

    // request() drains BOTH the peeked ordered frame and the trailing unordered frame via
    // fast_receiver() in FIFO order.
    rig.source.request(2);
    let f_ord = rig.frames.poll().expect("ordered frame drained by request");
    let f_unord = rig
        .frames
        .poll()
        .expect("trailing unordered frame drained by request");
    assert_eq!(f_ord.header().id_hash(), 0xA001);
    assert!(f_ord.header().is_ordered());
    assert_eq!(f_unord.header().id_hash(), 0xA002);
    assert!(!f_unord.header().is_ordered());
    assert!(rig.frames.poll().is_none());
}

#[derive(Clone)]
struct OrderedTargetDetachService {
    detached: Arc<MpscQueue<(String, DetachedResponder)>>,
}

impl HttpService for OrderedTargetDetachService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        if head.target.as_slice() == b"/early-close" {
            return RouteDecision::EarlyResponse {
                head: ResponseHead::new(200).with_connection_close(),
                body: PieceChain::single(Piece::from_static(b"early")),
            };
        }
        let method = if head.target.as_slice() == b"/stream" {
            CommunicationMethod::ServerStream
        } else {
            CommunicationMethod::SingleResponse
        };
        RouteDecision::Handle {
            method,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::Request { head, .. } = inbound
            && let Some(d) = responder.take()
        {
            let target = String::from_utf8_lossy(head.target.as_slice()).into_owned();
            let _ = self.detached.producer().offer((target, d));
        }
        Ok(())
    }
}

#[test]
fn h1_pipelined_unary_out_of_order_completion_and_streaming_upgrade_barriers() {
    use std::io::Read;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<(String, DetachedResponder)>::bounded(16));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig = Rig::with_config(
        OrderedTargetDetachService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        HttpServerConfig {
            max_h1_pipelined_requests: 4,
            ..HttpServerConfig::default()
        },
    );
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    client
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut st = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
    }

    // Feed 2 pipelined unary requests followed by a ServerStream barrier and an Upgrade request.
    post_bytes(
        &rig.source,
        b"GET /first HTTP/1.1\r\nHost: x\r\n\r\n\
          GET /second HTTP/1.1\r\nHost: x\r\n\r\n\
          GET /stream HTTP/1.1\r\nHost: x\r\n\r\n\
          GET /ws HTTP/1.1\r\nHost: x\r\nConnection: Upgrade\r\nUpgrade: websocket\r\n\r\n",
    );
    rig.source.request(1);
    let key = rig.frames.poll().expect("key frame");
    DefaultExecutor::new().run(key);

    // Only the 2 pipelined unary requests are dispatched; /stream is held as a deferred barrier
    // until /first and /second conclude!
    let mut pulled = Vec::new();
    let n = rig
        .source
        .pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(
        n, 2,
        "only the 2 pipelined unary requests must be dispatched"
    );
    for frame in pulled {
        DefaultExecutor::new().run(frame);
    }

    let (t1, mut d1) = detached_rx.poll().expect("req 1");
    let (t2, mut d2) = detached_rx.poll().expect("req 2");
    assert_eq!((t1.as_str(), t2.as_str()), ("/first", "/second"));
    assert!(
        detached_rx.poll().is_none(),
        "/stream barrier must wait until preceding pipelined responses drain"
    );

    // Respond OUT OF ORDER: /second FIRST! Wire must have zero bytes submitted yet.
    d2.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"resp2")),
    )
    .expect("respond 2");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        rig.source
            .state
            .enter()
            .conn
            .as_ref()
            .unwrap()
            .tx_wire_submitted,
        0,
        "resp2 must stay buffered in Sequencer until req1 completes"
    );

    // Now /first responds -> Sequencer flushes [resp1, resp2] and starts deferred /stream barrier!
    d1.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"resp1")),
    )
    .expect("respond 1");
    run_visit_and_ready_frames(&mut rig);

    let (t_stream, mut d_stream) = detached_rx
        .poll()
        .expect("deferred /stream barrier starts once pipeline drains");
    assert_eq!(t_stream, "/stream");
    assert!(
        detached_rx.poll().is_none(),
        "/ws must wait behind /stream barrier"
    );

    let stream_sender = d_stream
        .open_stream(ResponseHead::new(200))
        .expect("open /stream");
    stream_sender
        .send_pieces(PieceChain::single(Piece::from_static(b"stream-body")))
        .expect("send chunk");
    stream_sender.complete().expect("complete /stream");
    run_visit_and_ready_frames(&mut rig);

    // Once /stream completes, /ws (Upgrade barrier) starts and answers 200 in wire order.
    let (t_ws, mut d_ws) = detached_rx.poll().expect("/ws starts after /stream");
    assert_eq!(t_ws, "/ws");
    d_ws.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"ws-done")),
    )
    .expect("respond /ws");
    run_visit_and_ready_frames(&mut rig);

    let mut wire = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(5);
    while !String::from_utf8_lossy(&wire).contains("ws-done") {
        assert!(
            Instant::now() < deadline,
            "timed out reading wire responses"
        );
        reap_io_into_conn(&io, &mut rig);
        let mut tmp = [0u8; 1024];
        if let Ok(n) = client.read(&mut tmp)
            && n > 0
        {
            wire.extend_from_slice(&tmp[..n]);
        }
    }
    let wire_str = String::from_utf8_lossy(&wire);
    let p1 = wire_str.find("resp1").expect("resp1 present");
    let p2 = wire_str.find("resp2").expect("resp2 present");
    let ps = wire_str.find("stream-body").expect("stream-body present");
    let pw = wire_str.find("ws-done").expect("ws-done present");
    assert!(
        p1 < p2 && p2 < ps && ps < pw,
        "wire order must be [resp1, resp2, stream-body, ws-done], got: {wire_str:?}"
    );
}

#[test]
fn h1_pipelined_out_of_order_and_rfc9112_barriers_on_wire() {
    use std::io::Read;

    // Config validation refuses max_h1_pipelined_requests == 0.
    let bad_cfg = HttpServerConfig {
        tcp_bind: Some("127.0.0.1:0".parse().unwrap()),
        max_h1_pipelined_requests: 0,
        ..HttpServerConfig::default()
    };
    assert_eq!(
        bad_cfg.validate(),
        Err(HttpServerConfigError::ZeroMaxH1PipelinedRequests)
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let addr = listener.local_addr().unwrap();

    // (a) Out-of-order completion + HEAD suppression + Connection: close stops pipeline!
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<(String, DetachedResponder)>::bounded(16));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig = Rig::with_config(
        OrderedTargetDetachService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
        HttpServerConfig {
            max_h1_pipelined_requests: 2,
            ..HttpServerConfig::default()
        },
    );
    let mut client = std::net::TcpStream::connect(addr).expect("connect");
    client
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut st = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
    }

    // 4 requests buffered:
    //  1. GET /r1 (keep-alive)
    //  2. HEAD /r2 (keep-alive)
    //  3. GET /r3 (Connection: close) -> MUST NOT parse /r4 behind it!
    //  4. GET /r4 (must never execute!)
    post_bytes(
        &rig.source,
        b"GET /r1 HTTP/1.1\r\nHost: x\r\n\r\n\
          HEAD /r2 HTTP/1.1\r\nHost: x\r\n\r\n\
          GET /r3 HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n\
          GET /r4 HTTP/1.1\r\nHost: x\r\n\r\n",
    );
    run_visit_and_ready_frames(&mut rig);

    // max_h1_pipelined_requests == 2: only r1 and r2 should be dispatched so far!
    let (t1, mut d1) = detached_rx.poll().expect("r1 dispatched");
    let (t2, mut d2) = detached_rx.poll().expect("r2 dispatched");
    assert_eq!((t1.as_str(), t2.as_str()), ("/r1", "/r2"));
    assert!(
        detached_rx.poll().is_none(),
        "max_h1_pipelined_requests=2 must cap concurrent pipelined dispatch before r3"
    );

    // Respond to r2 BEFORE r1!
    d2.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"hidden")),
    )
    .expect("respond r2");
    run_visit_and_ready_frames(&mut rig);
    assert!(
        detached_rx.poll().is_none(),
        "r3 must wait until Sequencer drains r1+r2"
    );

    // Respond to r1 -> Sequencer writes [r1, r2], drops pending to 0, resumes rx_leftover -> parses r3 ONLY!
    d1.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"body-one")),
    )
    .expect("respond r1");
    run_visit_and_ready_frames(&mut rig);

    let (t3, mut d3) = detached_rx.poll().expect("r3 dispatched after r1+r2 drain");
    assert_eq!(t3, "/r3");
    assert!(
        detached_rx.poll().is_none(),
        "Connection: close on r3 must prevent r4 from ever being parsed or dispatched"
    );

    d3.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"body-three")),
    )
    .expect("respond r3");
    reap_io_until(
        &io,
        &mut rig,
        "connection closes after r3 Connection: close",
        |r| r.source.state.enter().conn.is_none(),
    );

    let mut wire = Vec::new();
    client.read_to_end(&mut wire).expect("read pipelined wire");
    let wire_str = String::from_utf8_lossy(&wire);
    let pos1 = wire_str.find("body-one").expect("resp1 body present");
    let pos2 = wire_str
        .find("content-length: 6\r\n\r\n")
        .expect("HEAD resp2 header present with content-length: 6");
    let pos3 = wire_str.find("body-three").expect("resp3 body present");
    assert!(
        pos1 < pos2 && pos2 < pos3,
        "responses must hit wire in strict arrival order [r1, r2, r3], got: {wire_str:?}"
    );
    assert!(
        !wire_str.contains("hidden"),
        "HEAD response body must be suppressed even when pipelined"
    );

    // (b) Parse error after valid pipelined request writes valid response FIRST, then 400!
    let io_err = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q_err = Arc::new(MpscQueue::<(String, DetachedResponder)>::bounded(16));
    let Some(mut detached_rx_err) = detached_q_err.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig_err = Rig::with_config(
        OrderedTargetDetachService {
            detached: Arc::clone(&detached_q_err),
        },
        Arc::downgrade(&io_err),
        HttpServerConfig::default(),
    );
    let mut client_err = std::net::TcpStream::connect(addr).expect("connect err");
    client_err
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (acc_err, _) = listener.accept().expect("accept err");
    {
        let mut st = rig_err.source.state.enter();
        assert!(rig_err.source.on_accept_socket(&mut st, acc_err.into()));
    }
    post_bytes(
        &rig_err.source,
        b"GET /good HTTP/1.1\r\nHost: x\r\n\r\nBROKEN REQUEST LINE\r\n\r\n",
    );
    run_visit_and_ready_frames(&mut rig_err);
    let (tg, mut dg) = detached_rx_err.poll().expect("/good dispatched");
    assert_eq!(tg, "/good");
    dg.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"good-ok")),
    )
    .expect("respond /good");
    reap_io_until(
        &io_err,
        &mut rig_err,
        "connection closes after 200 + 400",
        |r| r.source.state.enter().conn.is_none(),
    );
    let mut wire_err = Vec::new();
    client_err
        .read_to_end(&mut wire_err)
        .expect("read 200 + 400");
    let wire_err_str = String::from_utf8_lossy(&wire_err);
    let p_good = wire_err_str.find("good-ok").expect("200 body present");
    let p_400 = wire_err_str
        .find("HTTP/1.1 400")
        .expect("400 error reply present");
    assert!(
        p_good < p_400,
        "valid pipelined response must precede trailing 400 error reply, got: {wire_err_str:?}"
    );
}

#[test]
fn stop_barrier_source_delivers_waiters_only_after_done_and_completes_after_handle_drop() {
    let barrier = StopBarrier::new(1);
    let (_, queue_producer, mut pushed) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    barrier.clone().add_downstream(Arc::new(Capture {
        producer: queue_producer,
    }));

    let mut f_unord = BenchmarkFrame::new(0x5001, None);
    f_unord.header_mut().randomize_hash(7);
    let f_ord = BenchmarkFrame::new(0x5002, None);

    barrier.register_waiter(f_unord.into_box());
    barrier.register_waiter(f_ord.into_box());

    // Before done == true: pull() and request() deliver nothing.
    let mut pulled = Vec::new();
    assert_eq!(
        barrier.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8),
        0
    );
    barrier.request(8);
    assert!(pushed.poll().is_none());
    assert!(!barrier.is_complete());

    // Begin stop (releases sentinel) and finish the 1 component -> done == true.
    assert!(barrier.begin_stop());
    barrier.intake_done();
    barrier.component_done(); // sentinel
    barrier.intake_done();
    barrier.component_done(); // component 1 -> done == true

    // pull() delivers the unordered waiter and stops on the ordered waiter (retaining peeked).
    let n = barrier.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(n, 1);
    assert_eq!(pulled[0].header().id_hash(), 0x5001);
    assert!(
        !barrier.is_complete(),
        "must stay open while handle is alive"
    );

    // Second pull() with the same stop predicate returns 0 (peeked head is ordered).
    assert_eq!(
        barrier.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8),
        0
    );

    // request() drains the peeked ordered waiter via fast_receiver(); still open until handle drops.
    barrier.request(4);
    let ord = pushed.poll().expect("ordered stop waiter drained");
    assert_eq!(ord.header().id_hash(), 0x5002);
    assert!(ord.header().is_ordered());
    assert!(!barrier.is_complete());

    // A waiter registered AFTER done == true while handle is still alive still drains cleanly,
    // and marking handle dropped completes the source once drained!
    let f_late = BenchmarkFrame::new(0x5003, None);
    barrier.register_waiter(f_late.into_box());
    barrier.mark_handle_dropped();
    assert!(
        !barrier.is_complete(),
        "must not complete while a registered stop waiter is still queued"
    );
    barrier.request(4);
    let late = pushed
        .poll()
        .expect("late stop waiter drained before complete");
    assert_eq!(late.header().id_hash(), 0x5003);
    assert!(
        barrier.is_complete(),
        "StopBarrier must complete once drained after HttpServerHandle drops"
    );
}

#[derive(Clone)]
struct DropCountingService {
    guard: Arc<DropFlag>,
}

struct DropFlag {
    dropped: Arc<AtomicU32>,
}

impl Drop for DropFlag {
    fn drop(&mut self) {
        self.dropped.fetch_add(1, Ordering::Release);
    }
}

impl HttpService for DropCountingService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: false,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let _ = &self.guard;
        Ok(())
    }
}

#[test]
fn weak_ready_sink_breaks_cycle_and_drops_undrained_http_frame_on_complete() {
    let dropped = Arc::new(AtomicU32::new(0));
    let service = DropCountingService {
        guard: Arc::new(DropFlag {
            dropped: Arc::clone(&dropped),
        }),
    };
    let rig = Rig::with_service(service, Weak::new());
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let _client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut st = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
        // Feed a request so an HttpFrame (holding ServerResponder -> CancelHandle/DrainHandle/
        // PeerEofHandle -> WeakReadySink) is enqueued in rig.source.ready, and leave it undrained.
        rig.source.feed_h1_piece(
            &mut st,
            Piece::from_static(b"GET /queued HTTP/1.1\r\nHost: x\r\n\r\n"),
        );
    }

    assert!(
        rig.source.ready.has_ready(),
        "HttpFrame must remain queued undrained in ReadyQueue"
    );
    let source_weak = Arc::downgrade(&rig.source);
    let ready_weak = Arc::downgrade(&rig.source.ready);
    let sink = rig.source.ready_sink();
    assert_eq!(source_weak.strong_count(), 1);
    assert_eq!(
        ready_weak.strong_count(),
        1,
        "stream handles inside queued HttpFrame must not hold strong Arc<ReadyQueue> clones"
    );
    assert_eq!(dropped.load(Ordering::Acquire), 0);

    // Complete immediately without draining and drop the connection source.
    rig.source.complete();
    drop(rig);

    assert_eq!(
        source_weak.strong_count(),
        0,
        "TcpConnSource must drop immediately"
    );
    assert_eq!(
        ready_weak.strong_count(),
        0,
        "ReadyQueue must drop immediately with no reference cycle"
    );
    assert_eq!(
        dropped.load(Ordering::Acquire),
        1,
        "undrained HttpFrame and its DropCountingService clone must be dropped"
    );
    let rejected = sink.offer(BenchmarkFrame::new(0x9001, None).into_box());
    assert!(
        rejected.is_err(),
        "WeakReadySink::offer must return Err(frame) after ReadyQueue drops"
    );
}

#[derive(Clone)]
struct BodyCaptureDetachService {
    captured: Arc<MpscQueue<(String, Vec<u8>, DetachedResponder)>>,
}

impl HttpService for BodyCaptureDetachService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: false,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::Request { head, body, .. } = inbound
            && let Some(d) = responder.take()
        {
            let target = String::from_utf8_lossy(head.target.as_slice()).into_owned();
            let mut bytes = Vec::with_capacity(body.len_bytes());
            for piece in body.iter() {
                bytes.extend_from_slice(piece.as_ref());
            }
            let _ = self.captured.producer().offer((target, bytes, d));
        }
        Ok(())
    }
}

#[test]
fn h1_split_segment_post_with_connection_close_and_http10_completes_body() {
    use std::io::{Read, Write};

    for (raw_part1, raw_part2, expected_target, expected_body) in [
        (
            &b"POST /close-post HTTP/1.1\r\nHost: x\r\nContent-Length: 10\r\nConnection: close\r\n\r\nhell"[..],
            &b"oworldGET /trailing HTTP/1.1\r\nHost: x\r\n\r\n"[..],
            "/close-post",
            &b"helloworld"[..],
        ),
        (
            &b"POST /http10-post HTTP/1.0\r\nHost: x\r\nContent-Length: 6\r\n\r\nab"[..],
            &b"cdef"[..],
            "/http10-post",
            &b"abcdef"[..],
        ),
    ] {
        let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
        let captured_q = Arc::new(MpscQueue::<(String, Vec<u8>, DetachedResponder)>::bounded(8));
        let Some(mut captured_rx) = captured_q.try_consumer() else {
            panic!("expected the test consumer to be available");
        };
        let mut rig = Rig::with_service(
            BodyCaptureDetachService {
                captured: Arc::clone(&captured_q),
            },
            Arc::downgrade(&io),
        );
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
        let mut client =
            std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
        client
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("read timeout");
        let (accepted, _) = listener.accept().expect("accept");
        {
            let mut st = rig.source.state.enter();
            assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
            rig.source.drive_conn(&mut st);
        }

        // Segment 1 sets h1_pipeline_stopped = true (keep_alive == false) while still reading body.
        client.write_all(raw_part1).expect("write segment 1");
        reap_io_until(
            &io,
            &mut rig,
            "segment 1 head parsed and reading body",
            |r| {
                r.source
                    .state
                    .enter()
                    .conn
                    .as_ref()
                    .is_some_and(|c| c.h1_pipeline_stopped && c.h1_reading_body_gen.is_some())
            },
        );
        assert!(
            captured_rx.poll().is_none(),
            "request must wait for remaining body bytes"
        );

        // Segment 2 completes the body (and in the HTTP/1.1 case appends a trailing request head).
        client.write_all(raw_part2).expect("write segment 2");
        let mut dispatched = None;
        reap_io_until(
            &io,
            &mut rig,
            "split-segment body must complete without deadlocking",
            |_| {
                dispatched = captured_rx.poll();
                dispatched.is_some()
            },
        );
        let (target, body, mut responder) = dispatched.expect("request dispatched");
        assert_eq!(target, expected_target);
        assert_eq!(body.as_slice(), expected_body);
        assert!(
            captured_rx.poll().is_none(),
            "trailing request head after Connection: close must never be accepted"
        );

        responder
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"ok")),
            )
            .expect("respond");
        reap_io_until(
            &io,
            &mut rig,
            "connection closes after split-segment close POST",
            |r| r.source.state.enter().conn.is_none(),
        );
        let mut wire = Vec::new();
        client.read_to_end(&mut wire).expect("read response");
        let wire_lower = String::from_utf8_lossy(&wire).to_ascii_lowercase();
        assert!(wire_lower.contains("200 ok"), "got: {wire_lower:?}");
        assert!(
            wire_lower.contains("connection: close"),
            "expected connection: close, got: {wire_lower:?}"
        );
    }
}

#[test]
fn h1_graceful_stop_mid_body_finishes_active_request_and_refuses_trailing_head() {
    use std::io::{Read, Write};

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let captured_q = Arc::new(MpscQueue::<(String, Vec<u8>, DetachedResponder)>::bounded(
        8,
    ));
    let Some(mut captured_rx) = captured_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig = Rig::with_service(
        BodyCaptureDetachService {
            captured: Arc::clone(&captured_q),
        },
        Arc::downgrade(&io),
    );
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    client
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut st = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
        rig.source.drive_conn(&mut st);
    }

    // Segment 1 starts a keep-alive POST with an incomplete body.
    client
        .write_all(b"POST /in-flight HTTP/1.1\r\nHost: x\r\nContent-Length: 8\r\n\r\npart")
        .expect("write segment 1");
    reap_io_until(
        &io,
        &mut rig,
        "segment 1 head parsed and waiting for remaining body",
        |r| {
            r.source
                .state
                .enter()
                .conn
                .as_ref()
                .is_some_and(|c| c.h1_reading_body_gen.is_some())
        },
    );
    assert!(captured_rx.poll().is_none());

    // Graceful stop arrives mid-body, setting stop_policy and h1_pipeline_stopped = true.
    assert!(rig.barrier.begin_stop());
    rig.source
        .post_control(ConnControl::DrainOrStop(StopPolicy {
            drain_limit: Some(Duration::from_secs(10)),
            ..StopPolicy::default()
        }));
    run_visit_and_ready_frames(&mut rig);
    {
        let st = rig.source.state.enter();
        let conn = st.conn.as_ref().expect("conn stays open for active body");
        assert!(conn.h1_pipeline_stopped);
        assert!(conn.h1_reading_body_gen.is_some());
    }

    // Segment 2 delivers the rest of the body plus a trailing pipelined request head.
    client
        .write_all(b"1234GET /after-stop HTTP/1.1\r\nHost: x\r\n\r\n")
        .expect("write segment 2");
    let mut dispatched = None;
    reap_io_until(
        &io,
        &mut rig,
        "in-flight body must finish after graceful stop",
        |_| {
            dispatched = captured_rx.poll();
            dispatched.is_some()
        },
    );

    let (target, body, mut responder) = dispatched.expect("request dispatched");
    assert_eq!(target, "/in-flight");
    assert_eq!(body.as_slice(), b"part1234");
    assert!(
        captured_rx.poll().is_none(),
        "trailing request head after graceful stop must not be accepted"
    );

    responder
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"drained")),
        )
        .expect("respond");
    reap_io_until(
        &io,
        &mut rig,
        "connection closes after draining in-flight POST",
        |r| r.source.state.enter().conn.is_none(),
    );
    let mut wire = Vec::new();
    client.read_to_end(&mut wire).expect("read response");
    let wire_lower = String::from_utf8_lossy(&wire).to_ascii_lowercase();
    assert!(wire_lower.contains("drained"), "got: {wire_lower:?}");
    assert!(
        wire_lower.contains("connection: close"),
        "graceful stop final response must carry connection: close, got: {wire_lower:?}"
    );
}

#[derive(Clone)]
struct EarlyAndDetachService {
    detached: Arc<MpscQueue<(String, DetachedResponder)>>,
}

impl HttpService for EarlyAndDetachService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        if head.target.as_slice() == b"/early" {
            RouteDecision::EarlyResponse {
                head: ResponseHead::new(200),
                body: PieceChain::single(Piece::from_static(b"early-ok")),
            }
        } else {
            RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: false,
                max_body_bytes: None,
            }
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::Request { head, .. } = inbound
            && let Some(d) = responder.take()
        {
            let target = String::from_utf8_lossy(head.target.as_slice()).into_owned();
            let _ = self.detached.producer().offer((target, d));
        }
        Ok(())
    }
}

#[test]
fn h1_early_response_with_two_leftover_pieces_preserves_byte_order() {
    use std::io::Read;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<(String, DetachedResponder)>::bounded(8));
    let Some(mut detached_rx) = detached_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    let mut rig = Rig::with_service(
        EarlyAndDetachService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
    );
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    client
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut st = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
    }

    // Stage two rx_leftover pieces where piece_1 ends mid-request-line of request 2 and piece_2
    // completes it. EarlyResponse on request 1 must NOT re-enter pump_h1_rx and pop piece_2
    // ahead of piece_1's remaining bytes.
    {
        let mut st = rig.source.state.enter();
        {
            let conn = st.conn.as_mut().expect("conn alive");
            conn.rx_leftover.push_back(Piece::from_static(
                b"GET /early HTTP/1.1\r\nHost: x\r\n\r\nGET /second-",
            ));
            conn.rx_leftover
                .push_back(Piece::from_static(b"long-path HTTP/1.1\r\nHost: x\r\n\r\n"));
        }
        rig.source.pump_h1_rx(&mut st);
        rig.source.drive_conn(&mut st);
    }

    // Drain and execute the dispatched frame for /second-long-path.
    while let Some(frame) = rig.pull_ready_frame() {
        DefaultExecutor::new().run(frame);
    }

    let (target, mut responder) = detached_rx
        .poll()
        .expect("second request split across piece_1 tail and piece_2 must parse cleanly");
    assert_eq!(target, "/second-long-path");
    assert_eq!(
        rig.source.state.enter().counters.parse_errors(),
        0,
        "byte stream order must not be scrambled into a parse error"
    );

    responder
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"second-ok")),
        )
        .expect("respond /second-long-path");
    run_visit_and_ready_frames(&mut rig);

    let mut wire = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(5);
    while !String::from_utf8_lossy(&wire).contains("second-ok") {
        assert!(Instant::now() < deadline, "timed out reading wire");
        reap_io_into_conn(&io, &mut rig);
        let mut tmp = [0u8; 1024];
        if let Ok(n) = client.read(&mut tmp)
            && n > 0
        {
            wire.extend_from_slice(&tmp[..n]);
        }
    }
    let wire_str = String::from_utf8_lossy(&wire);
    let p_early = wire_str.find("early-ok").expect("early-ok present");
    let p_second = wire_str.find("second-ok").expect("second-ok present");
    assert!(
        p_early < p_second,
        "early-ok must precede second-ok, got: {wire_str:?}"
    );
}

#[derive(Clone)]
struct ErrorModeService;

impl HttpService for ErrorModeService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: false,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let ServerInbound::Request { head, .. } = inbound else {
            return Ok(());
        };
        if head.target.as_slice().starts_with(b"/fail") {
            return Err(FrameError::failed(std::io::Error::other(
                "synthetic frame failure",
            )));
        }
        responder
            .send_error(
                503,
                ServerErrorOrigin::ServiceUnavailable,
                crate::message::HeaderList::new(),
                PieceChain::single(Piece::from_static(b"unavailable")),
            )
            .expect("send_error");
        Ok(())
    }
}

#[test]
fn h1_pipelined_error_replies_honor_keep_alive_false_on_close_and_http10() {
    use std::io::Read;

    for (raw_req, expected_status) in [
        (
            &b"GET /err-close HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"[..],
            "503",
        ),
        (
            &b"GET /fail-close HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"[..],
            "500",
        ),
        (&b"GET /err-http10 HTTP/1.0\r\nHost: x\r\n\r\n"[..], "503"),
        (&b"GET /fail-http10 HTTP/1.0\r\nHost: x\r\n\r\n"[..], "500"),
    ] {
        let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
        let mut rig = Rig::with_service(ErrorModeService, Arc::downgrade(&io));
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
        let mut client =
            std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
        client
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("read timeout");
        let (accepted, _) = listener.accept().expect("accept");
        {
            let mut st = rig.source.state.enter();
            assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
        }

        post_bytes(&rig.source, raw_req);
        run_visit_and_ready_frames(&mut rig);
        reap_io_until(
            &io,
            &mut rig,
            "connection closes after non-keep-alive error reply",
            |r| r.source.state.enter().conn.is_none(),
        );

        let mut wire = Vec::new();
        client.read_to_end(&mut wire).expect("read error response");
        let wire_lower = String::from_utf8_lossy(&wire).to_ascii_lowercase();
        assert!(
            wire_lower.contains(&format!("http/1.1 {expected_status}")),
            "expected status {expected_status}, got: {wire_lower:?}"
        );
        assert!(
            wire_lower.contains("connection: close"),
            "non-keep-alive pipelined error must send connection: close, got: {wire_lower:?}"
        );
    }
}

#[test]
fn stop_barrier_delivers_intake_waiters_before_stopped_and_respects_stop_predicate() {
    let barrier = StopBarrier::new(1);
    let (_, queue_producer, mut pushed) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    barrier.clone().add_downstream(Arc::new(Capture {
        producer: queue_producer,
    }));

    let mut intake_unord = BenchmarkFrame::new(0x6001, None);
    intake_unord.header_mut().randomize_hash(3);
    let intake_ord = BenchmarkFrame::new(0x6002, None);
    let mut stopped_unord = BenchmarkFrame::new(0x7001, None);
    stopped_unord.header_mut().randomize_hash(5);

    barrier.register_intake_waiter(intake_unord.into_box());
    barrier.register_intake_waiter(intake_ord.into_box());
    barrier.register_waiter(stopped_unord.into_box());

    assert!(!barrier.is_intake_closed());
    let mut pulled = Vec::new();
    assert_eq!(
        barrier.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8),
        0
    );
    barrier.request(8);
    assert!(pushed.poll().is_none());

    // Close intake on both sentinel and component while component is still draining (done == false).
    assert!(barrier.begin_stop());
    barrier.intake_done();
    barrier.component_done(); // sentinel
    assert!(!barrier.is_intake_closed());
    barrier.intake_done(); // component intake closed -> intake_closed == true, done == false
    assert!(barrier.is_intake_closed());

    // pull() drains unordered intake waiter and stops at the ordered intake waiter without leaking
    // the unordered stopped waiter.
    let n = barrier.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(n, 1);
    assert_eq!(pulled[0].header().id_hash(), 0x6001);
    assert!(
        !barrier.is_complete(),
        "must stay open while component drains"
    );

    // Even once done == true, pull() stopping on the peeked ordered intake waiter must NOT leak
    // the unordered stopped waiter ahead of it.
    barrier.component_done(); // component done -> done == true
    assert_eq!(
        barrier.pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8),
        0,
        "stopped waiter must not overtake a peeked intake waiter"
    );

    // request() drains the ordered intake waiter FIRST, then the stopped waiter SECOND.
    barrier.request(8);
    let first = pushed.poll().expect("ordered intake waiter");
    let second = pushed.poll().expect("stopped waiter after intake waiter");
    assert_eq!(first.header().id_hash(), 0x6002);
    assert_eq!(second.header().id_hash(), 0x7001);
    assert!(pushed.poll().is_none());
    assert!(!barrier.is_complete(), "handle still alive");

    // Late intake waiter registered while handle is alive still drains cleanly, and dropping the
    // handle without another stop call completes StopBarrier only after the waiter drains.
    let late_intake = BenchmarkFrame::new(0x6003, None);
    barrier.register_intake_waiter(late_intake.into_box());
    barrier.mark_handle_dropped();
    assert!(
        !barrier.is_complete(),
        "must not complete while a registered intake waiter is still queued"
    );
    barrier.request(4);
    let late = pushed.poll().expect("late intake waiter drained");
    assert_eq!(late.header().id_hash(), 0x6003);
    assert!(
        barrier.is_complete(),
        "StopBarrier must complete once both intake and stop queues drain after handle drop"
    );
}

#[cfg(feature = "http2")]
#[test]
fn detecting_h2c_ignores_racing_bytes_after_drain_or_stop_and_closes_intake() {
    use crate::message::{Authority, Method, Scheme};
    use crate::proto::h2::H2Config;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = HttpServerConfig::default();
    cfg.h2.enable_h2c_prior_knowledge = true;
    let rig = Rig::with_config(NoService, Arc::downgrade(&io), cfg);

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let _client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");
    {
        let mut st = rig.source.state.enter();
        assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
        assert!(matches!(
            st.conn.as_ref().expect("conn").proto,
            ConnProto::DetectingH2c { .. }
        ));
    }

    // Release StopBarrier sentinel and trigger DrainOrStop while still in DetectingH2c.
    assert!(rig.barrier.begin_stop());
    rig.barrier.intake_done();
    rig.barrier.component_done();
    assert!(!rig.barrier.is_intake_closed());
    {
        let mut st = rig.source.state.enter();
        rig.source.on_drain_or_stop(&mut st, StopPolicy::default());
    }
    assert!(
        rig.barrier.is_intake_closed(),
        "DetectingH2c must close intake immediately on DrainOrStop"
    );

    // Feed racing h2c client preface + HEADERS bytes after DrainOrStop.
    let mut h2_client = H2Conn::new(H2Role::Client, H2Config::default()).expect("client H2Conn");
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/race"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").expect("authority"));
    h2_client.open_request(&req, true).expect("open request");
    let mut chain = PieceChain::empty();
    while h2_client.has_pending_write() {
        if h2_client.poll_write(&mut chain, 64 * 1024) == 0 {
            break;
        }
    }
    let wire: Vec<u8> = chain
        .iter()
        .flat_map(|p| p.as_slice().iter().copied())
        .collect();
    {
        let mut st = rig.source.state.enter();
        rig.source.feed_plaintext(&mut st, Piece::from(wire));
        assert!(
            matches!(
                st.conn.as_ref().expect("conn").proto,
                ConnProto::DetectingH2c { .. }
            ),
            "DetectingH2c must not upgrade to Http2 after DrainOrStop"
        );
        assert_eq!(
            st.counters.requests(),
            0,
            "racing h2c request after DrainOrStop must not be dispatched"
        );
    }
}

#[cfg(feature = "http2")]
#[test]
fn h2_conn_intake_closes_on_ping_ack_or_goaway_grace_and_refuses_later_streams() {
    use crate::message::{Authority, Method, Scheme};
    use crate::proto::h2::H2Config;

    let drain_h2 = |h2: &mut H2Conn| -> Vec<u8> {
        let mut chain = PieceChain::empty();
        while h2.has_pending_write() {
            if h2.poll_write(&mut chain, 64 * 1024) == 0 {
                break;
            }
        }
        chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect()
    };

    let encode_raw_get_headers = |stream_id: u32| -> Vec<u8> {
        let mut hpack = vec![0x82, 0x86, 0x84, 0x41, 9];
        hpack.extend_from_slice(b"localhost");
        let len = hpack.len() as u32;
        let mut frame = Vec::with_capacity(9 + hpack.len());
        frame.push(((len >> 16) & 0xFF) as u8);
        frame.push(((len >> 8) & 0xFF) as u8);
        frame.push((len & 0xFF) as u8);
        frame.push(0x01); // HEADERS
        frame.push(0x05); // END_STREAM | END_HEADERS
        frame.extend_from_slice(&stream_id.to_be_bytes());
        frame.extend_from_slice(&hpack);
        frame
    };

    // Case 1: goaway_rtt_grace > 0, peer sends PING ACK -> intake closes before grace expires.
    {
        let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
        let mut cfg = HttpServerConfig::default();
        cfg.h2.enable_h2c_prior_knowledge = true;
        let rig = Rig::with_config(NoService, Arc::downgrade(&io), cfg);
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
        let _client =
            std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
        let (accepted, _) = listener.accept().expect("accept");
        {
            let mut st = rig.source.state.enter();
            assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
        }

        let mut h2_client = H2Conn::new(H2Role::Client, H2Config::default()).expect("client");
        let req1 = RequestHead::new(Method::Get, Piece::from_static(b"/s1"))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").expect("authority"));
        let _sid1 = h2_client.open_request(&req1, false).expect("open stream 1");
        {
            let mut st = rig.source.state.enter();
            rig.source
                .feed_plaintext(&mut st, Piece::from(drain_h2(&mut h2_client)));
            assert_eq!(st.counters.requests(), 1);
            assert!(matches!(
                st.conn.as_ref().expect("conn").proto,
                ConnProto::Http2(_)
            ));
        }

        assert!(rig.barrier.begin_stop());
        rig.barrier.intake_done();
        rig.barrier.component_done();
        let policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(10)),
            goaway_rtt_grace: Duration::from_secs(2),
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        let server_phase1_bytes = {
            let mut st = rig.source.state.enter();
            rig.source.on_drain_or_stop(&mut st, policy);
            rig.source.poll_h2_outbound(&mut st);
            let conn = st.conn.as_mut().expect("conn");
            let flat: Vec<u8> = conn
                .tx_plain
                .iter()
                .flat_map(|p| p.as_slice().iter().copied())
                .collect();
            conn.tx_plain = PieceChain::empty();
            flat
        };
        assert!(
            !rig.barrier.is_intake_closed(),
            "H2 intake must remain open during Phase 1 GOAWAY grace"
        );

        // Client receives Phase 1 GOAWAY + PING and generates PING ACK.
        let mut client_events = Vec::new();
        h2_client
            .feed(Piece::from(server_phase1_bytes), &mut client_events)
            .expect("client feed phase1");
        let ping_ack_bytes = drain_h2(&mut h2_client);
        {
            let mut st = rig.source.state.enter();
            rig.source
                .feed_plaintext(&mut st, Piece::from(ping_ack_bytes));
            assert!(
                st.goaway_grace.is_none(),
                "PING ACK must clear pending goaway_grace timer"
            );
            rig.source
                .feed_plaintext(&mut st, Piece::from(encode_raw_get_headers(3)));
            assert_eq!(
                st.counters.requests(),
                1,
                "post-Phase-2 stream 3 must be refused after PING ACK"
            );
        }
        assert!(
            rig.barrier.is_intake_closed(),
            "H2 intake must close immediately on Phase 2 PING ACK"
        );
        assert!(
            !rig.source.is_complete(),
            "active H2 stream keeps connection open until drained"
        );
    }

    // Case 2: goaway_rtt_grace > 0, no PING ACK -> intake closes when StepClock passes grace.
    {
        let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
        let mut cfg = HttpServerConfig::default();
        cfg.h2.enable_h2c_prior_knowledge = true;
        let mut rig = Rig::with_config(NoService, Arc::downgrade(&io), cfg);
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
        let _client =
            std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
        let (accepted, _) = listener.accept().expect("accept");
        {
            let mut st = rig.source.state.enter();
            assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
        }

        let mut h2_client = H2Conn::new(H2Role::Client, H2Config::default()).expect("client");
        let req1 = RequestHead::new(Method::Get, Piece::from_static(b"/s1"))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").expect("authority"));
        let _sid1 = h2_client.open_request(&req1, false).expect("open stream 1");
        {
            let mut st = rig.source.state.enter();
            rig.source
                .feed_plaintext(&mut st, Piece::from(drain_h2(&mut h2_client)));
        }

        assert!(rig.barrier.begin_stop());
        rig.barrier.intake_done();
        rig.barrier.component_done();
        let grace = Duration::from_millis(250);
        let policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(10)),
            goaway_rtt_grace: grace,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        {
            let mut st = rig.source.state.enter();
            rig.source.on_drain_or_stop(&mut st, policy);
        }
        rig.clock.advance_by(grace - Duration::from_millis(1));
        rig.source.request(1);
        assert!(
            rig.frames.poll().is_none(),
            "grace deadline must not fire early"
        );
        assert!(!rig.barrier.is_intake_closed());

        rig.clock.advance_by(Duration::from_millis(1));
        rig.source.request(1);
        let key = rig.frames.poll().expect("key pushed on grace deadline");
        DefaultExecutor::new().run(key);
        assert!(
            rig.barrier.is_intake_closed(),
            "H2 intake must close once goaway_rtt_grace expires"
        );
        {
            let mut st = rig.source.state.enter();
            rig.source
                .feed_plaintext(&mut st, Piece::from(encode_raw_get_headers(3)));
            assert_eq!(
                st.counters.requests(),
                1,
                "post-Phase-2 stream 3 must be refused after goaway_rtt_grace expires"
            );
        }
    }

    // Case 3: goaway_rtt_grace == 0 -> intake closes immediately on DrainOrStop.
    {
        let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
        let mut cfg = HttpServerConfig::default();
        cfg.h2.enable_h2c_prior_knowledge = true;
        let rig = Rig::with_config(NoService, Arc::downgrade(&io), cfg);
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
        let _client =
            std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
        let (accepted, _) = listener.accept().expect("accept");
        {
            let mut st = rig.source.state.enter();
            assert!(rig.source.on_accept_socket(&mut st, accepted.into()));
        }

        let mut h2_client = H2Conn::new(H2Role::Client, H2Config::default()).expect("client");
        let req1 = RequestHead::new(Method::Get, Piece::from_static(b"/s1"))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").expect("authority"));
        let _sid1 = h2_client.open_request(&req1, false).expect("open stream 1");
        {
            let mut st = rig.source.state.enter();
            rig.source
                .feed_plaintext(&mut st, Piece::from(drain_h2(&mut h2_client)));
        }

        assert!(rig.barrier.begin_stop());
        rig.barrier.intake_done();
        rig.barrier.component_done();
        let policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(10)),
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        {
            let mut st = rig.source.state.enter();
            rig.source.on_drain_or_stop(&mut st, policy);
            rig.source
                .feed_plaintext(&mut st, Piece::from(encode_raw_get_headers(3)));
            assert_eq!(
                st.counters.requests(),
                1,
                "post-Phase-2 stream 3 must be refused when goaway_rtt_grace is zero"
            );
        }
        assert!(
            rig.barrier.is_intake_closed(),
            "H2 intake must close immediately when goaway_rtt_grace is zero"
        );
    }
}

fn detach_before_first_request(rig: &Rig, policy: StopPolicy) -> (TcpStream, Arc<SocketHandoff>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (accepted, _) = listener.accept().unwrap();
    let mut state = rig.source.state.enter();
    assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
    let sockets = Arc::new(SocketHandoff::default());
    assert!(
        rig.barrier
            .begin_detach(&sockets, policy, state.clock.now())
    );
    rig.barrier.release_start_sentinel();

    (client, sockets)
}

#[test]
fn detach_refuses_the_first_request_at_the_drain_deadline() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let mut rig = Rig::with_io(Arc::downgrade(&io));
    let policy = StopPolicy::default();
    let (_client, _sockets) = detach_before_first_request(&rig, policy);
    rig.source
        .on_drain_or_stop(&mut rig.source.state.enter(), policy);
    assert!(!rig.barrier.is_intake_closed());
    rig.clock.advance_by(policy.drain_limit.unwrap());
    post_request(&rig.source);
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(rig.source.state.enter().counters.requests(), 0);
    assert!(rig.barrier.is_intake_closed());
}

#[cfg(feature = "http2")]
#[test]
fn detach_limits_coalesced_http2_streams_to_the_first_request() {
    use crate::message::{Authority, Method, Scheme};
    use crate::proto::h2::H2Config;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let mut cfg = HttpServerConfig::default();
    cfg.h2.enable_h2c_prior_knowledge = true;
    let rig = Rig::with_config(NoService, Arc::downgrade(&io), cfg);
    let (_client, _sockets) = detach_before_first_request(&rig, StopPolicy::default());
    let mut state = rig.source.state.enter();
    let mut h2 = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let request = RequestHead::new(Method::Get, Piece::from_static(b"/"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let first = h2.open_request(&request, true).unwrap();
    let second = h2.open_request(&request, true).unwrap();
    let mut chain = PieceChain::empty();
    h2.poll_write(&mut chain, usize::MAX);
    let wire: Vec<u8> = chain
        .iter()
        .flat_map(|part| part.as_slice().iter().copied())
        .collect();
    rig.source.feed_plaintext(&mut state, Piece::from(wire));

    assert_eq!(state.counters.requests(), 1);
    assert!(rig.barrier.is_intake_closed());
    let conn = state.conn.as_ref().unwrap();
    assert!(conn.h2_id_to_gen.contains_key(&first));
    assert!(!conn.h2_id_to_gen.contains_key(&second));
    assert!(
        conn.streams
            .values()
            .next()
            .unwrap()
            .drain_handle
            .is_draining()
    );
    let ConnProto::Http2(h2) = &conn.proto else {
        panic!("HTTP/2 not negotiated")
    };
    assert!(h2.is_goaway_finalized());
    assert_eq!(h2.last_peer_stream_id(), first);
}

#[test]
fn detach_limits_the_first_request_before_the_listener_forwards_stop() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let rig = Rig::with_io(Arc::downgrade(&io));
    let (_client, _sockets) = detach_before_first_request(&rig, StopPolicy::default());
    let mut state = rig.source.state.enter();
    rig.source
        .feed_plaintext(&mut state, Piece::from(REQUEST.repeat(2)));
    assert_eq!(state.counters.requests(), 1);
    assert!(rig.barrier.is_intake_closed());
}

#[test]
fn an_idle_connection_enforces_detach_before_the_listener_forwards_stop() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let mut rig = Rig::with_io(Arc::downgrade(&io));
    let policy = StopPolicy::default();
    let (_client, sockets) = detach_before_first_request(&rig, policy);
    drop(sockets);
    rig.clock.advance_by(policy.drain_limit.unwrap());
    run_visit_and_ready_frames(&mut rig);
    assert!(rig.barrier.is_intake_closed());
    assert!(rig.source.is_complete());
}

#[test]
fn h1_discards_later_input_while_the_final_response_is_pending() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let rig = Rig::with_io(Arc::downgrade(&io));
    let (_client, _sockets) = detach_before_first_request(&rig, StopPolicy::default());
    let mut state = rig.source.state.enter();
    rig.source.feed_plaintext(
        &mut state,
        Piece::from_static(b"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 4\r\n\r\nab"),
    );
    assert!(state.conn.as_ref().unwrap().h1_reading_body_gen.is_some());
    rig.source.feed_plaintext(
        &mut state,
        Piece::from_static(b"cdGET /extra HTTP/1.1\r\nHost: x\r\n\r\n"),
    );
    let conn = state.conn.as_ref().unwrap();
    let stream = conn.streams.values().next().unwrap();
    assert!(stream.request_ended);
    assert!(!stream.response_done);
    assert!(
        conn.rx_leftover.is_empty(),
        "bytes after the final body were retained"
    );
    let peer = stream.peer_eof_handle.clone();

    let extra = Piece::from(REQUEST.to_vec());
    for _ in 0..4 {
        rig.source.feed_plaintext(&mut state, extra.clone());
        assert!(extra.as_bytes().is_unique(), "a later read was retained");
    }
    assert_eq!(state.counters.requests(), 1);
    rig.source.on_recv_done(
        &mut state,
        IoDone {
            result: Ok(0),
            buf: IoBuf::default(),
        },
    );
    assert!(peer.is_peer_eof());
    assert!(!state.conn.as_ref().unwrap().abort_now);
}

#[test]
fn h1_keeps_pipelined_bytes_until_shutdown_closes_intake() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let cfg = HttpServerConfig {
        max_h1_pipelined_requests: 1,
        ..HttpServerConfig::default()
    };
    let rig = Rig::with_config(NoService, Arc::downgrade(&io), cfg);
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let _client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (accepted, _) = listener.accept().unwrap();
    let mut state = rig.source.state.enter();
    assert!(rig.source.on_accept_socket(&mut state, accepted.into()));
    rig.source
        .feed_plaintext(&mut state, Piece::from(REQUEST.repeat(2)));
    assert_eq!(state.counters.requests(), 1);
    assert_eq!(
        state
            .conn
            .as_ref()
            .unwrap()
            .rx_leftover
            .front()
            .unwrap()
            .as_slice(),
        REQUEST
    );

    assert!(rig.barrier.begin_stop());
    rig.source
        .on_drain_or_stop(&mut state, StopPolicy::default());
    assert!(state.conn.as_ref().unwrap().rx_leftover.is_empty());
    assert_eq!(state.counters.requests(), 1);
}

fn open_h1_pipeline(
    io: &Arc<AsyncIo>,
    max_h1_pipelined_requests: usize,
) -> (
    Rig<OrderedTargetDetachService>,
    Consumer<(String, DetachedResponder), Single>,
    TcpStream,
) {
    let detached = Arc::new(MpscQueue::bounded(8));
    let replies = detached.try_consumer().unwrap();
    let rig = Rig::with_config(
        OrderedTargetDetachService { detached },
        Arc::downgrade(io),
        HttpServerConfig {
            max_h1_pipelined_requests,
            ..Default::default()
        },
    );
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (socket, _) = listener.accept().unwrap();
    assert!(
        rig.source
            .on_accept_socket(&mut rig.source.state.enter(), socket.into())
    );
    (rig, replies, client)
}

#[test]
fn h1_close_flushes_earlier_and_closing_responses_in_order() {
    use std::io::Read;

    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let (mut rig, mut replies, mut client) = open_h1_pipeline(&io, 4);
    post_bytes(
        &rig.source,
        b"GET /first HTTP/1.1\r\nHost: x\r\n\r\n\
        GET /last HTTP/1.1\r\nHost: x\r\n\r\n\
        GET /later HTTP/1.1\r\nHost: x\r\n\r\n\
        POST /extra HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\na",
    );
    run_visit_and_ready_frames(&mut rig);
    let (_, mut first) = replies.poll().expect("first request");
    let (_, mut last) = replies.poll().expect("closing request");
    let (_, mut later) = replies.poll().expect("already dispatched sibling");
    later
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"later")),
        )
        .unwrap();
    last.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"last")),
    )
    .unwrap();
    last.close_connection().unwrap();
    run_visit_and_ready_frames(&mut rig);
    {
        let mut state = rig.source.state.enter();
        rig.source.handle_h1_peer_eof(&mut state);
        let conn = state.conn.as_ref().expect("waiting for the first response");
        assert_eq!(conn.tx_wire_submitted, 0);
        assert!(!conn.abort_now);
    }
    first
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"first")),
        )
        .unwrap();
    reap_io_until(&io, &mut rig, "close after the second response", |r| {
        r.source.state.enter().conn.is_none()
    });
    let mut wire = String::new();
    client.read_to_string(&mut wire).unwrap();
    let (before, after) = wire.split_once("first").expect("first body");
    assert!(!before.contains("connection: close"));
    assert!(after.starts_with("HTTP/1.1 200"));
    assert!(after.contains("connection: close\r\n"));
    assert!(after.ends_with("\r\n\r\nlast"));
    assert!(!wire.contains("later"));
    assert!(replies.poll().is_none());
}

#[test]
fn h1_response_close_overrides_keep_alive_and_stops_dispatch() {
    use std::io::Read;

    for target in ["/early-close", "/unary", "/queued-close"] {
        let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
        let capacity = if target == "/early-close" { 2 } else { 1 };
        let (mut rig, mut replies, mut client) = open_h1_pipeline(&io, capacity);
        let request = format!(
            "GET {target} HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /extra HTTP/1.1\r\nHost: x\r\n\r\n"
        );
        post_bytes(&rig.source, request.as_bytes());
        run_visit_and_ready_frames(&mut rig);
        if target != "/early-close" {
            let (path, mut responder) = replies.poll().expect("unary request");
            assert_eq!(path, target);
            let head = ResponseHead::new(200);
            let head = if target == "/unary" {
                head.with_connection_close()
            } else {
                head
            };
            responder
                .respond(head, PieceChain::single(Piece::from_static(b"done")))
                .unwrap();
            if target == "/queued-close" {
                responder.close_connection().unwrap();
            }
        }
        reap_io_until(&io, &mut rig, "response closes HTTP/1.0 keep-alive", |r| {
            r.source.state.enter().conn.is_none()
        });
        let mut wire = String::new();
        client.read_to_string(&mut wire).unwrap();
        assert_eq!(wire.matches("connection: close\r\n").count(), 1, "{wire}");
        assert!(!wire.contains("keep-alive"));
        assert!(wire.ends_with(if target == "/early-close" {
            "early"
        } else {
            "done"
        }));
        assert!(replies.poll().is_none());
    }
}
