use std::sync::OnceLock;
use std::sync::atomic::AtomicU32;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use euhedral_graph::testing::StepClock;
use euhedral_io::AsyncIoOptions;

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
    notify_sink: Arc<QueueIngestSink>,
    notify_frames: Consumer<FrameBox, Single>,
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
        let notify_queue = MpscQueue::<FrameBox>::with_pool(16, 2);
        let notify_frames = notify_queue.consumer();
        sink.delegate().add_downstream(Arc::new(Capture {
            producer: notify_queue.producer(),
        }));
        let barrier = StopBarrier::new(1, sink.clone());
        let source = ConnGroupSource::new(
            0,
            false,
            Arc::new(config),
            service,
            io,
            Clock::stepped(Arc::clone(&clock)),
            Arc::new(QueueFrameSink(sink.clone())),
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
            notify_sink: sink,
            notify_frames,
            clock,
        }
    }

    fn poll_notify_frame(&mut self) -> Option<FrameBox> {
        self.notify_sink.delegate().request(16);
        self.notify_frames.poll()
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
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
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
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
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

fn reap_io_until<S: HttpService>(
    io: &AsyncIo,
    rig: &mut Rig<S>,
    what: &str,
    mut pred: impl FnMut(&mut Rig<S>) -> bool,
) {
    let deadline = Instant::now() + Duration::from_secs(5);
    while !pred(rig) {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        reap_io_into_shard(io, rig);
    }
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
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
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
    let io_zero = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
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
    let io_zero = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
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
    let mut detached_rx1 = detached_q1.consumer();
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
    let c_idle = {
        let mut state = rig_idle.source.state.enter();
        let slot = rig_idle
            .source
            .on_accept_socket(&mut state, accepted_idle.into())
            .expect("accept idle");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };
    post_bytes(
        &rig_idle.source,
        c_idle,
        b"GET /slow HTTP/1.1\r\nHost: x\r\n\r\n",
    );
    run_visit_and_ready_frames(&mut rig_idle);
    let mut d_idle = detached_rx1.poll().expect("detached responder");
    {
        let state = rig_idle.source.state.enter();
        let conn = state.conns.get(c_idle.0).expect("active conn");
        assert!(conn.in_flight_rx.is_some());
        assert_eq!(conn.in_flight_rx_limit, None);
    }
    reap_io_into_shard(&io_idle, &mut rig_idle);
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
        |r| r.source.state.enter().conns.get(c_idle.0).is_none(),
    );

    // (b) Pipelined partial HTTP/1.1 bytes in rx_leftover after request 1 completes cancel
    //     limit: None, re-arm Some(header_read_limit = Duration::ZERO), emit 408, and close.
    let io_hdr = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q2 = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx2 = detached_q2.consumer();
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
    let c_hdr = {
        let mut state = rig_hdr.source.state.enter();
        let slot = rig_hdr
            .source
            .on_accept_socket(&mut state, accepted_hdr.into())
            .expect("accept hdr");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };
    post_bytes(
        &rig_hdr.source,
        c_hdr,
        b"GET /slow HTTP/1.1\r\nHost: x\r\n\r\nGET /incomplete HTTP/1.1\r\n",
    );
    run_visit_and_ready_frames(&mut rig_hdr);
    let mut d_hdr = detached_rx2.poll().expect("detached responder for req 1");
    {
        let state = rig_hdr.source.state.enter();
        let conn = state.conns.get(c_hdr.0).expect("active conn");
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
        |r| r.source.state.enter().conns.get(c_hdr.0).is_none(),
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

    // (a) Multiplexed H2 where unfinished stream 1 (!request_ended) fails via ResponderDropped
    //     while finished stream 3 (request_ended == true) remains active: cancels Some(body_limit)
    //     (tested with Duration::ZERO!) and re-arms None so stream 3 survives, responds 200, and
    //     then re-arms Some(idle_limit = Duration::ZERO) to close cleanly on idle timeout!
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx = detached_q.consumer();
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
    let c = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted.into())
            .expect("accept");
        (slot, state.conns.get(slot).unwrap().conn_gen)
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
    assert_eq!((s1, s3), (1, 3));
    let wire = drain_h2(&mut h2_client);
    post_bytes(&rig.source, c, &wire);
    run_visit_and_ready_frames(&mut rig);

    let d1 = detached_rx.poll().expect("detached stream 1");
    let mut d3 = detached_rx.poll().expect("detached stream 3");
    let first_rx_op = {
        let state = rig.source.state.enter();
        let conn = state.conns.get(c.0).expect("active conn");
        assert_eq!(conn.in_flight_rx_limit, Some(Duration::ZERO));
        conn.in_flight_rx.expect("in_flight_rx armed")
    };

    // Unfinished stream 1 fails on server side (no RecvDone!): rx_read_limit changes from
    // Some(body_limit) -> None, canceling first_rx_op and re-arming a fresh recv with limit: None.
    drop(d1);
    run_visit_and_ready_frames(&mut rig);
    reap_io_until(
        &io,
        &mut rig,
        "H2 unfinished stream 1 failure to cancel body_limit recv and re-arm limit: None",
        |r| {
            let state = r.source.state.enter();
            state.conns.get(c.0).is_some_and(|conn| {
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

    // Also verify H2Conn removed stream 1 after emitting 500 + RST_STREAM(NO_ERROR).
    {
        let state = rig.source.state.enter();
        let conn = state.conns.get(c.0).expect("active conn");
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

    // Stream 3 completes via DetachedResponder::respond: rx_read_limit changes from
    // None -> Some(idle_limit = Duration::ZERO), canceling the None recv and closing on idle timeout!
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
        |r| r.source.state.enter().conns.get(c.0).is_none(),
    );

    // (b) When a ClientStream response already completed (response_done == true) while
    //     !request_ended and a subsequent FailFromFrame arrives, the completed 200 response is
    //     preserved (not overwritten with 500 or INTERNAL_ERROR) and the open H2 stream is cleaned
    //     up with RST_STREAM(NO_ERROR).
    let io_done = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q_done = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx_done = detached_q_done.consumer();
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
    let c_done = {
        let mut state = rig_done.source.state.enter();
        let slot = rig_done
            .source
            .on_accept_socket(&mut state, accepted_done.into())
            .expect("accept done");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };
    let mut h2_client_done = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let sid_done = h2_client_done.open_request(&req_open, false).unwrap();
    let wire_done = drain_h2(&mut h2_client_done);
    post_bytes(&rig_done.source, c_done, &wire_done);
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
        assert_eq!(state.conns.get(c_done.0).unwrap().streams.len(), 1);
        rig_done
            .source
            .on_fail_from_frame(&mut state, tok_done, ServerErrorOrigin::HandlerFailed);
        rig_done.source.drive_conn(&mut state, c_done.0);
        let conn = state.conns.get(c_done.0).unwrap();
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
        reap_io_into_shard(&io_done, &mut rig_done);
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

#[test]
fn shard_next_stream_gen_prevents_stale_token_collision_when_conn_slot_zero_is_reused() {
    use std::io::{Read, Write};

    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::bounded(8));
    let mut detached_rx = detached_q.consumer();
    let mut rig = Rig::with_service(
        DetachingReadLimitService {
            detached: Arc::clone(&detached_q),
        },
        Arc::downgrade(&io),
    );

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut client_a =
        std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("conn A");
    let (accepted_a, _) = listener.accept().expect("accept A");
    let slot_a = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted_a.into())
            .expect("slot A");
        rig.source.drive_conn(&mut state, slot);
        slot
    };
    assert_eq!(slot_a, 0);

    client_a
        .write_all(b"POST /upload HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n")
        .expect("write A");
    let mut d_a_opt = None;
    reap_io_until(&io, &mut rig, "Connection A StreamOpen", |_| {
        if d_a_opt.is_none() {
            d_a_opt = detached_rx.poll();
        }
        d_a_opt.is_some()
    });
    let d_a = d_a_opt.unwrap();
    let tok_a = d_a.token();
    assert_eq!(tok_a.conn_slot(), 0);
    assert_eq!(tok_a.stream_gen_id(), 1);

    // Abort Connection A (mid-body peer EOF -> abort_conn) so slot 0 is freed.
    drop(client_a);
    reap_io_until(
        &io,
        &mut rig,
        "Connection A EOF abort and slot 0 removal",
        |r| r.source.state.enter().conns.get(0).is_none(),
    );
    assert!(d_a.is_canceled());
    drop(d_a);

    // Accept Connection B into reused Slab slot 0.
    let mut client_b =
        std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("conn B");
    client_b
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout B");
    let (accepted_b, _) = listener.accept().expect("accept B");
    let slot_b = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted_b.into())
            .expect("slot B");
        rig.source.drive_conn(&mut state, slot);
        slot
    };
    assert_eq!(slot_b, 0, "Connection B must reuse Slab slot 0");

    client_b
        .write_all(b"GET /slow HTTP/1.1\r\nHost: x\r\n\r\n")
        .expect("write B");
    let mut d_b_opt = None;
    reap_io_until(&io, &mut rig, "Connection B request", |_| {
        if d_b_opt.is_none() {
            d_b_opt = detached_rx.poll();
        }
        d_b_opt.is_some()
    });
    let mut d_b = d_b_opt.unwrap();
    let tok_b = d_b.token();
    assert_eq!(tok_b.conn_slot(), 0);
    assert_ne!(
        tok_a, tok_b,
        "reused conn_slot 0 must receive a distinct StreamToken"
    );
    assert_eq!(tok_b.stream_gen_id(), 2);

    // Simulate a racing worker preempted after `!is_canceled()` offering Connection A's stale
    // StreamToken via OutboundCmd::Respond and ControlEvent::FailFromFrame.
    rig.source
        .outbound_tx
        .offer(OutboundCmd::Respond {
            token: tok_a,
            head: ResponseHead::new(299),
            body: PieceChain::single(Piece::from_static(b"stale-a")),
            end_stream: true,
        })
        .expect("offer stale Respond");
    let _ = rig
        .source
        .frame_control_tx
        .offer(ControlEvent::FailFromFrame {
            token: tok_a,
            origin: ServerErrorOrigin::ResponderDropped,
        });
    rig.source.events_pending.fetch_add(2, Ordering::Release);
    run_visit_and_ready_frames(&mut rig);

    // Connection B's stream must remain completely untouched.
    assert!(!d_b.is_canceled());
    {
        let state = rig.source.state.enter();
        let conn_b = state.conns.get(0).expect("Connection B active");
        assert!(conn_b.tx_plain.is_empty() && conn_b.tx_wire.is_empty());
        assert_eq!(conn_b.h1_active_gen, Some(tok_b.stream_gen_id()));
    }

    d_b.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"conn-b-ok")),
    )
    .expect("Connection B respond");
    run_visit_and_ready_frames(&mut rig);
    let mut wire_b = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(5);
    while !String::from_utf8_lossy(&wire_b).ends_with("conn-b-ok") {
        assert!(
            Instant::now() < deadline,
            "timed out reading Connection B response"
        );
        reap_io_into_shard(&io, &mut rig);
        let mut tmp = [0u8; 256];
        if let Ok(n) = client_b.read(&mut tmp)
            && n > 0
        {
            wire_b.extend_from_slice(&tmp[..n]);
        }
    }
    let wire_str = String::from_utf8_lossy(&wire_b);
    assert!(wire_str.starts_with("HTTP/1.1 200 OK") && !wire_str.contains("299"));

    {
        let mut state = rig.source.state.enter();
        state.next_stream_gen = u32::MAX;
        assert_eq!(state.alloc_stream_gen(), u32::MAX);
        assert_eq!(state.alloc_stream_gen(), 1);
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
    let mut detached_rx = detached_q.consumer();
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
    let c = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted.into())
            .expect("accept");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };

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
    post_bytes(&rig.source, c, &wire);
    run_visit_and_ready_frames(&mut rig);

    let mut d1 = detached_rx.poll().expect("detached s1");
    let mut d3 = detached_rx.poll().expect("detached s3");

    // Open (!request_ended) ClientStream s1 answered via send_error(422, ...): cancels
    // cancel_handle, emits 422 + END_STREAM + RST_STREAM(NO_ERROR), and removes s1 immediately.
    d1.send_error(
        422,
        ServerErrorOrigin::HandlerFailed,
        HeaderList::new(),
        PieceChain::single(Piece::from_static(b"invalid-stream")),
    )
    .expect("send_error 422 on open ClientStream");
    // Completed-request stream s3 answered via send_error(503, ...) removes s3 without canceling.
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
        let conn = state.conns.get(c.0).expect("active conn");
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
        reap_io_into_shard(&io, &mut rig);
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
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::with_pool(8, 1));
    let mut detached_rx = detached_q.consumer();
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
    let _client1 = std::net::TcpStream::connect(addr).expect("connect c1");
    let (acc1, _) = listener.accept().expect("accept c1");
    let mut client2 = std::net::TcpStream::connect(addr).expect("connect c2");
    client2
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    let (acc2, _) = listener.accept().expect("accept c2");

    let (c1, c2) = {
        let mut state = rig.source.state.enter();
        let slot1 = rig
            .source
            .on_accept_socket(&mut state, acc1.into())
            .expect("accept c1");
        let slot2 = rig
            .source
            .on_accept_socket(&mut state, acc2.into())
            .expect("accept c2");
        (
            (slot1, state.conns.get(slot1).unwrap().conn_gen),
            (slot2, state.conns.get(slot2).unwrap().conn_gen),
        )
    };

    let req = b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n";
    post_bytes(&rig.source, c1, req);
    post_bytes(&rig.source, c2, req);
    run_visit_and_ready_frames(&mut rig);

    let mut d1 = detached_rx.poll().expect("detached c1");
    let mut d2 = detached_rx.poll().expect("detached c2");
    let s1 = d1.open_stream(ResponseHead::new(200)).expect("open s1");
    let s2 = d2.open_stream(ResponseHead::new(200)).expect("open s2");
    assert_eq!(s1.max_tx_bytes(), Some(16));
    assert_eq!(s2.max_tx_bytes(), Some(16));

    // Submit chunked headers on c1 and capture its real OpId, then let the header send reap.
    run_visit_and_ready_frames(&mut rig);
    let held_op = {
        let st = rig.source.state.enter();
        st.conns
            .get(c1.0)
            .expect("c1 active")
            .in_flight_tx
            .expect("c1 header send in flight")
    };
    reap_io_until(&io, &mut rig, "c1 header send completes", |r| {
        let st = r.source.state.enter();
        st.conns
            .get(c1.0)
            .is_some_and(|c| c.in_flight_tx.is_none() && c.tx_wire.is_empty())
    });

    // Mark c1's in_flight_tx occupied so subsequent wire bytes stay buffered in tx_wire.
    {
        let mut st = rig.source.state.enter();
        let conn1 = st.conns.get_mut(c1.0).expect("c1 active");
        conn1.in_flight_tx = Some(held_op);
    }

    // Send 12 bytes on c1 -> accepted, then 8 more -> QueueFull (12 + 8 > 16).
    s1.send_pieces(PieceChain::single(Piece::from_static(b"0123456789ab")))
        .expect("send 12 bytes on c1");
    assert_eq!(s1.unsent_bytes(), 12);
    let refused = s1
        .send_pieces(PieceChain::single(Piece::from_static(b"abcdefgh")))
        .expect_err("exceeding max_stream_tx_bytes must refuse");
    assert_eq!(refused.reason, RefuseReason::QueueFull);
    assert_eq!(refused.payload.len_bytes(), 8);
    assert_eq!(s1.unsent_bytes(), 12);

    // Arm on_writable requiring 12 free bytes (target unsent <= 4).
    s1.on_writable(
        12,
        FrameBox::new(FrameHeader::new(0xBEEF_0001), WakeupTagFrame),
    )
    .expect("arm on_writable");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(
        s1.unsent_bytes(),
        12,
        "stalled c1 must keep unsent_bytes pinned while in_flight_tx is busy"
    );
    assert!(
        rig.poll_notify_frame().is_none(),
        "must not wake while stalled"
    );

    // Healthy sibling c2 on the SAME shard streams and finishes cleanly with zero HOL blocking.
    s2.send_pieces(PieceChain::single(Piece::from_static(b"sibling-ok!")))
        .expect("send on sibling c2");
    s2.complete().expect("complete sibling c2");
    reap_io_until(&io, &mut rig, "sibling c2 finishes TX", |r| {
        let st = r.source.state.enter();
        st.conns.get(c2.0).is_some_and(|c| {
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
        reap_io_into_shard(&io, &mut rig);
        let n = client2.read(&mut tmp).expect("read sibling c2");
        c2_wire.extend_from_slice(&tmp[..n]);
    }
    // c1 is still stalled and pinned at 12 bytes.
    assert_eq!(s1.unsent_bytes(), 12);
    assert!(rig.poll_notify_frame().is_none());

    // Now complete c1's queued wire bytes via SendVecDone.
    let wire_len = {
        let mut st = rig.source.state.enter();
        let conn1 = st.conns.get_mut(c1.0).expect("c1");
        let len = conn1.tx_wire.len_bytes();
        conn1.tx_wire = PieceChain::empty();
        conn1.tx_wire_submitted = conn1.tx_wire_submitted.saturating_add(len as u64);
        len
    };
    assert!(wire_len > 12);
    rig.source.post_control(ShardControl::SendDone {
        conn_slot: c1.0,
        conn_gen: c1.1,
        done: Box::new(IoDoneVectored {
            buf: VectoredBuf::new(),
            result: Ok(wire_len),
        }),
    });
    run_visit_and_ready_frames(&mut rig);

    assert_eq!(s1.unsent_bytes(), 0);
    let woke = rig
        .poll_notify_frame()
        .expect("on_writable must fire once wire bytes drain");
    assert_eq!(woke.header().id_hash(), 0xBEEF_0001);
}

#[test]
fn escalate_now_closes_stalled_stream_tx_budget_clears_credits_and_wakes_on_writable() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let detached_q = Arc::new(MpscQueue::<DetachedResponder>::with_pool(8, 1));
    let mut detached_rx = detached_q.consumer();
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
    let c = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, acc.into())
            .expect("accept");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };

    let req = b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n";
    post_bytes(&rig.source, c, req);
    run_visit_and_ready_frames(&mut rig);

    let mut d = detached_rx.poll().expect("detached responder");
    let sender = d.open_stream(ResponseHead::new(200)).expect("open stream");

    // Let response headers submit and finish, capturing a real OpId to stall subsequent TX.
    run_visit_and_ready_frames(&mut rig);
    let held_op = {
        let st = rig.source.state.enter();
        st.conns
            .get(c.0)
            .expect("conn active")
            .in_flight_tx
            .expect("header send in flight")
    };
    reap_io_until(&io, &mut rig, "header send completes", |r| {
        let st = r.source.state.enter();
        st.conns
            .get(c.0)
            .is_some_and(|conn| conn.in_flight_tx.is_none() && conn.tx_wire.is_empty())
    });

    {
        let mut st = rig.source.state.enter();
        st.conns.get_mut(c.0).expect("conn active").in_flight_tx = Some(held_op);
    }

    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"0123456789ab")))
        .expect("send 12 bytes");
    run_visit_and_ready_frames(&mut rig);
    assert_eq!(sender.unsent_bytes(), 12);
    {
        let st = rig.source.state.enter();
        let conn = st.conns.get(c.0).expect("conn active");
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
        rig.poll_notify_frame().is_none(),
        "must remain parked before EscalateNow"
    );

    rig.source.post_control(ShardControl::EscalateNow);
    run_visit_and_ready_frames(&mut rig);

    assert_eq!(sender.unsent_bytes(), 0);
    assert!(sender.is_canceled());
    let woke = rig
        .poll_notify_frame()
        .expect("on_writable wakeup frame must fire on EscalateNow");
    assert_eq!(woke.header().id_hash(), 0xBEEF_0003);

    {
        let st = rig.source.state.enter();
        if let Some(conn) = st.conns.get(c.0) {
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
    let mut detached_rx = detached_q.consumer();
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
    let c = {
        let mut state = rig.source.state.enter();
        let slot = rig
            .source
            .on_accept_socket(&mut state, accepted.into())
            .expect("accept");
        (slot, state.conns.get(slot).unwrap().conn_gen)
    };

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
    post_bytes(&rig.source, c, &wire);
    run_visit_and_ready_frames(&mut rig);
    h2_client.credit_stream_recv(sid3, 4096);
    let wu3 = drain_h2(&mut h2_client);
    post_bytes(&rig.source, c, &wu3);
    run_visit_and_ready_frames(&mut rig);

    let mut d1 = detached_rx.poll().expect("detached s1");
    let mut d3 = detached_rx.poll().expect("detached s3");
    let s1 = d1.open_stream(ResponseHead::new(200)).expect("open s1");
    let s3 = d3.open_stream(ResponseHead::new(200)).expect("open s3");

    // Exhaust stream 1's 1-byte send window and wait for wire send to release it.
    s1.send_pieces(PieceChain::single(Piece::from_static(b"X")))
        .expect("exhaust 1-byte window");
    reap_io_until(&io, &mut rig, "s1 1-byte chunk flushed", |r| {
        s1.unsent_bytes() == 0
            && r.source
                .state
                .enter()
                .conns
                .get(c.0)
                .unwrap()
                .in_flight_tx
                .is_none()
    });

    // Now stream 1's H2 send_window == 0: 16 bytes stay buffered inside H2Conn.
    s1.send_pieces(PieceChain::single(Piece::from_static(b"0123456789abcdef")))
        .expect("queue 16 bytes into H2Conn");
    reap_io_into_shard(&io, &mut rig);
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

    s1.on_writable(
        16,
        FrameBox::new(FrameHeader::new(0xBEEF_0002), WakeupTagFrame),
    )
    .expect("arm s1 on_writable");
    assert!(rig.poll_notify_frame().is_none());

    // Sibling stream 3 on the SAME H2 connection streams and completes without blocking.
    s3.send_pieces(PieceChain::single(Piece::from_static(b"h2-sibling-ok")))
        .expect("send on s3");
    s3.complete().expect("complete s3");
    reap_io_until(&io, &mut rig, "s3 completes TX", |r| {
        let st = r.source.state.enter();
        st.conns.get(c.0).is_some_and(|conn| {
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
        reap_io_into_shard(&io, &mut rig);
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
    assert!(rig.poll_notify_frame().is_none());

    // Send WINDOW_UPDATE for stream 1 -> H2Conn drains 16 bytes -> on_send_done releases -> wakes.
    h2_client.credit_stream_recv(sid1, 1024);
    let wu_wire = drain_h2(&mut h2_client);
    post_bytes(&rig.source, c, &wu_wire);
    reap_io_until(&io, &mut rig, "s1 drains after WINDOW_UPDATE", |_| {
        s1.unsent_bytes() == 0
    });

    let woke = rig
        .poll_notify_frame()
        .expect("on_writable must fire after H2 WINDOW_UPDATE drains stream 1");
    assert_eq!(woke.header().id_hash(), 0xBEEF_0002);

    s1.complete().expect("complete s1");
    let mut s1_done = false;
    while !s1_done {
        assert!(Instant::now() < deadline, "timed out reading s1 completion");
        reap_io_into_shard(&io, &mut rig);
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
