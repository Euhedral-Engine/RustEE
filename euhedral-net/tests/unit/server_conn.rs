use std::sync::OnceLock;
use std::sync::atomic::AtomicU32;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::QueueIngestSink;
use euhedral_graph::testing::StepClock;

use crate::frame::{
    CommunicationMethod, DetachedResponder, RouteDecision, ServerInbound, ServerResponder,
};
use crate::message::RequestHead;
use crate::station::timeout_tests::Capture;

use super::super::QueueFrameSink;
use super::super::test_support::FailReposter;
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
    source: Arc<ConnGroupSource<S>>,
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
        let sink = Arc::new(QueueIngestSink::new());
        let barrier = StopBarrier::new(1, sink.clone());
        let source = ConnGroupSource::new(
            0,
            false,
            Arc::new(config),
            service,
            io,
            Clock::stepped(Arc::clone(&clock)),
            Arc::new(QueueFrameSink(sink)),
            Arc::new(HttpServerCounters::new()),
            Arc::clone(&barrier),
        );
        let queue = MpscQueue::<FrameBox>::with_pool(16, 2);
        let frames = queue.consumer();
        source.clone().add_downstream(Arc::new(Capture {
            producer: queue.producer(),
        }));
        Self {
            source,
            barrier,
            frames,
            clock,
        }
    }
}

#[test]
fn an_idle_shard_is_visited_without_taking_its_key_or_entering_its_state() {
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
fn an_idle_shard_runs_a_due_drain_limit_once_a_stop_has_started() {
    let mut rig = Rig::new();
    {
        let mut state = rig.source.state.enter();
        let at = state.clock.now() + Duration::from_secs(10);
        state.drain_limit = Some(state.timeouts.arm(at, ShardTimer::DrainLimit).generation);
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
fn a_control_message_wakes_an_idle_shard_before_any_stop_starts() {
    let mut rig = Rig::new();
    rig.source
        .post_control(ShardControl::DrainOrStop(StopPolicy::immediate()));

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
    let io = AsyncIo::open().expect("open AsyncIo");
    let rig = Rig::with_io(Arc::downgrade(&io));
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");

    assert!(rig.barrier.begin_stop());
    let mut state = rig.source.state.enter();
    let slot = rig
        .source
        .on_accept_socket(&mut state, accepted.into())
        .expect("accept the socket into the shard");
    // A keep-alive response has completed and its bytes are still waiting to be sent.
    state
        .conns
        .get_mut(slot)
        .expect("connection")
        .tx_plain
        .push(Piece::from_static(
            b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n",
        ));

    let mut touched = Vec::new();
    rig.source
        .on_drain_or_stop(&mut state, StopPolicy::default(), &mut touched);

    // The send finishes, and the next visit has to close the connection.
    state.conns.get_mut(slot).expect("connection").tx_plain = PieceChain::empty();
    rig.source.drive_conn(&mut state, slot);

    assert!(
        state.conns.get(slot).is_none(),
        "a connection that finished sending after the stop outlived it"
    );
    drop(client);
}

/// A service whose every classified request posts a request on the next connection to the shard, as a stream of
/// clients that never stops would.
#[derive(Clone)]
struct Reposter {
    shard: Arc<OnceLock<Weak<ConnGroupSource<Reposter>>>>,
    classified: Arc<AtomicU32>,
    conns: Arc<OnceLock<Vec<(usize, u32)>>>,
}

const REQUEST: &[u8] = b"GET / HTTP/1.1\r\nHost: x\r\n\r\n";

fn post_request<S: HttpService>(shard: &ConnGroupSource<S>, (conn_slot, conn_gen): (usize, u32)) {
    shard.post_control(ShardControl::RecvDone {
        conn_slot,
        conn_gen,
        done: IoDone {
            buf: IoBuf {
                bytes: REQUEST.to_vec(),
                filled: REQUEST.len(),
            },
            result: Ok(REQUEST.len()),
        },
    });
}

impl HttpService for Reposter {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        let seen = self.classified.fetch_add(1, Ordering::Relaxed) as usize;
        let conns = self.conns.get().expect("conns");
        if let Some(&next) = conns.get(seen + 1) {
            let shard = self.shard.get().and_then(Weak::upgrade).expect("shard");
            post_request(&shard, next);
        }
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

#[test]
fn a_stream_of_control_posts_does_not_hold_a_due_drain_limit_back() {
    let io = AsyncIo::open().expect("open AsyncIo");
    let service = Reposter {
        shard: Arc::new(OnceLock::new()),
        classified: Arc::new(AtomicU32::new(0)),
        conns: Arc::new(OnceLock::new()),
    };
    let mut rig = Rig::with_service(service.clone(), Arc::downgrade(&io));
    service
        .shard
        .set(Arc::downgrade(&rig.source))
        .expect("set shard once");
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut clients = Vec::new();
    let mut conns = Vec::new();
    for _ in 0..3 {
        clients
            .push(std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect"));
        let (accepted, _) = listener.accept().expect("accept");
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted.into())
            .expect("accept the socket into the shard");
        conns.push((slot, state.conns.get(slot).expect("connection").conn_gen));
    }
    {
        let mut state = rig.source.state.enter();
        let at = state.clock.now() + Duration::from_secs(10);
        state.drain_limit = Some(state.timeouts.arm(at, ShardTimer::DrainLimit).generation);
    }
    post_request(&rig.source, conns[0]);
    service.conns.set(conns).expect("set conns once");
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
    let io = AsyncIo::open().expect("open AsyncIo");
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
    let mut clients = Vec::new();
    let mut slots = Vec::new();
    for _ in 0..3 {
        clients
            .push(std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect"));
        let (accepted, _) = listener.accept().expect("accept");
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted.into())
            .expect("accept the socket into the shard");
        slots.push((slot, state.conns.get(slot).expect("connection").conn_gen));
    }
    // One visit classifies a request on each connection, which opens a stream on it.
    for &slot in &slots {
        post_request(&rig.source, slot);
    }
    rig.source.request(1);
    let key = rig.frames.poll().expect("the posted requests were ignored");
    DefaultExecutor::new().run(key);
    let tokens: Vec<StreamToken> = {
        let state = rig.source.state.enter();
        slots
            .iter()
            .map(|&(slot, _)| {
                let conn = state.conns.get(slot).expect("connection");
                let gen_id = *conn.streams.keys().next().expect("a stream per connection");
                StreamToken::new(u32::try_from(slot).expect("slot"), gen_id)
            })
            .collect()
    };
    reposter
        .tokens
        .set(tokens.clone())
        .expect("set tokens once");
    {
        let mut state = rig.source.state.enter();
        let at = state.clock.now() + Duration::from_secs(10);
        state.drain_limit = Some(state.timeouts.arm(at, ShardTimer::DrainLimit).generation);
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

    rig.source.request(1);
    // The request frames of the first visit are still queued ahead of the key.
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

fn post_bytes<S: HttpService>(
    shard: &ConnGroupSource<S>,
    (conn_slot, conn_gen): (usize, u32),
    bytes: &[u8],
) {
    shard.post_control(ShardControl::RecvDone {
        conn_slot,
        conn_gen,
        done: IoDone {
            buf: IoBuf {
                bytes: bytes.to_vec(),
                filled: bytes.len(),
            },
            result: Ok(bytes.len()),
        },
    });
}

fn run_visit_and_ready_frames<S: HttpService>(rig: &mut Rig<S>) {
    rig.source.request(16);
    while let Some(frame) = rig.frames.poll() {
        DefaultExecutor::new().run(frame);
        rig.source.request(16);
    }
}

fn reap_io_into_shard<S: HttpService>(io: &AsyncIo, rig: &mut Rig<S>) -> usize {
    let reaped = io.reap();
    let mut frames = Vec::new();
    io.pull(&mut |f| frames.push(f), &mut |_| false, 64);
    for frame in frames {
        DefaultExecutor::new().run(frame);
    }
    run_visit_and_ready_frames(rig);
    reaped
}

fn conn_rx_limit<S: HttpService>(rig: &Rig<S>, slot: usize) -> Option<Duration> {
    let state = rig.source.state.enter();
    let conn = state.conns.get(slot).expect("active connection");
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
    let io = AsyncIo::open().expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx = detached_q.consumer();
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
    let c1 = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted1.into())
            .expect("accept 1");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };

    // 1. Newly accepted idle HTTP/1.1 connection uses idle_limit.
    assert_eq!(conn_rx_limit(&rig, c1.0), Some(idle_limit));

    // 2. Partial request headers use header_read_limit.
    post_bytes(&rig.source, c1, b"POST /slow HTTP/1.1\r\n");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(conn_rx_limit(&rig, c1.0), Some(header_limit));

    // 3. Complete headers + partial body (!request_ended) uses body_read_limit.
    post_bytes(&rig.source, c1, b"Host: x\r\nContent-Length: 5\r\n\r\nhe");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(conn_rx_limit(&rig, c1.0), Some(body_limit));

    // 4. Remaining body bytes arrive -> request_ended == true while DetachedResponder holds reply:
    //    rx_read_limit MUST disarm to None so slow computation is never aborted by body_read_limit.
    post_bytes(&rig.source, c1, b"llo");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig, c1.0),
        None,
        "body_read_limit must disarm once HTTP/1.1 request_ended is true"
    );

    let mut d1 = detached_rx.poll().expect("detached responder for /slow");
    rig.clock.advance_by(body_limit * 2);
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
        conn_rx_limit(&rig, c1.0),
        Some(idle_limit),
        "idle_limit resumes once HTTP/1.1 response completes"
    );

    // 5. Part (b): with body_read_limit = Some(Duration::ZERO), a client that stalls mid-body
    //    (!request_ended) arms LimitPassed on AsyncIo and aborts the connection deterministically.
    let io_zero = AsyncIo::open().expect("open AsyncIo");
    let detached_q2 = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx2 = detached_q2.consumer();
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
    let c2 = {
        let mut state = rig_zero.source.state.enter();
        let slot = rig_zero
            .source
            .on_accept_socket(&mut state, accepted2.into())
            .expect("accept 2");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };
    post_bytes(
        &rig_zero.source,
        c2,
        b"POST /upload HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n",
    );
    run_visit_and_ready_frames(&mut rig_zero);
    let d2 = detached_rx2
        .poll()
        .expect("detached responder for stalled /upload");
    rig_zero.clock.advance_by(Duration::from_secs(1));
    reap_io_into_shard(&io_zero, &mut rig_zero);
    assert!(
        d2.is_canceled(),
        "stalled mid-body read timeout must cancel stream"
    );
}

#[cfg(feature = "http2")]
#[test]
fn h2_body_read_limit_disarms_once_all_active_request_bodies_end_and_aborts_stalled_body() {
    use crate::message::{Authority, Method, Scheme};
    use crate::proto::h2::H2Config;

    let io = AsyncIo::open().expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx = detached_q.consumer();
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
    let c1 = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted1.into())
            .expect("accept 1");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };

    // DetectingH2c uses header_read_limit until preface arrives.
    assert_eq!(conn_rx_limit(&rig, c1.0), Some(header_limit));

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

    // Send H2 client preface + SETTINGS -> idle H2 connection uses idle_limit.
    let preface = drain_h2(&mut h2_client);
    post_bytes(&rig.source, c1, &preface);
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(conn_rx_limit(&rig, c1.0), Some(idle_limit));

    // Stream 1 finishes request immediately (end_stream = true), while Stream 3 stays mid-body
    // (end_stream = false): because Stream 3 has !request_ended, rx_read_limit is body_limit.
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
    post_bytes(&rig.source, c1, &wire_open);
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig, c1.0),
        Some(body_limit),
        "body_read_limit must stay armed while Stream 3 still has !request_ended"
    );

    // Finish Stream 3's request body -> all active H2 streams now have request_ended == true,
    // so rx_read_limit MUST disarm to None while server responses are still computing.
    h2_client
        .send_data(s3, PieceChain::single(Piece::from_static(b"payload")), true)
        .unwrap();
    let wire_fin = drain_h2(&mut h2_client);
    post_bytes(&rig.source, c1, &wire_fin);
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        conn_rx_limit(&rig, c1.0),
        None,
        "body_read_limit must disarm once every active H2 stream has request_ended == true"
    );

    let mut d_first = detached_rx.poll().expect("detached 1");
    let mut d_second = detached_rx.poll().expect("detached 2");
    rig.clock.advance_by(body_limit * 2);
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
        conn_rx_limit(&rig, c1.0),
        Some(idle_limit),
        "idle_limit resumes once all active H2 streams complete"
    );

    // Part (b): H2 client stalls mid-body (!request_ended) with body_read_limit = Duration::ZERO.
    let io_zero = AsyncIo::open().expect("open AsyncIo");
    let detached_q2 = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx2 = detached_q2.consumer();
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
    let c2 = {
        let mut state = rig_zero.source.state.enter();
        let slot = rig_zero
            .source
            .on_accept_socket(&mut state, accepted2.into())
            .expect("accept 2");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };
    let mut h2_stalled = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let _ = h2_stalled.open_request(&req_open, false).unwrap();
    let stalled_wire = drain_h2(&mut h2_stalled);
    post_bytes(&rig_zero.source, c2, &stalled_wire);
    run_visit_and_ready_frames(&mut rig_zero);
    let d_stalled = detached_rx2.poll().expect("stalled H2 detached responder");

    rig_zero.clock.advance_by(Duration::from_secs(1));
    reap_io_into_shard(&io_zero, &mut rig_zero);
    assert!(
        d_stalled.is_canceled(),
        "stalled H2 body read timeout must cancel active stream"
    );
}
