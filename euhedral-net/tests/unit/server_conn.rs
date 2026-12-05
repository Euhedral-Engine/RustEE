use std::sync::OnceLock;
use std::sync::atomic::AtomicU32;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::QueueIngestSink;
use euhedral_graph::testing::StepClock;

use crate::error::ErrorReplyFormatter;
use crate::frame::{CommunicationMethod, RouteDecision, ServerInbound, ServerResponder};
use crate::message::RequestHead;
use crate::station::timeout_tests::Capture;

use super::super::QueueFrameSink;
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

/// An error formatter that offers a failure for the next stream every time it runs, as a stream of failing
/// handlers would.
pub(crate) struct FailReposter {
    pub(crate) frame_control: OnceLock<Producer<ControlEvent, Multi>>,
    pub(crate) tokens: OnceLock<Vec<StreamToken>>,
    pub(crate) formatted: AtomicU32,
}

impl FailReposter {
    pub(crate) fn new() -> Arc<Self> {
        Arc::new(Self {
            frame_control: OnceLock::new(),
            tokens: OnceLock::new(),
            formatted: AtomicU32::new(0),
        })
    }
}

impl ErrorReplyFormatter for Arc<FailReposter> {
    fn format_error(&self, _ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        let seen = self.formatted.fetch_add(1, Ordering::Relaxed) as usize;
        let tokens = self.tokens.get().expect("tokens");
        if let Some(&token) = tokens.get(seen + 1) {
            let _ = self.frame_control.get().expect("frame control").offer(
                ControlEvent::FailFromFrame {
                    token,
                    origin: ServerErrorOrigin::HandlerFailed,
                },
            );
        }
        ErrorReply::status_only(500)
    }
}

#[test]
fn a_stream_of_frame_control_posts_does_not_hold_a_due_drain_limit_back() {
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
