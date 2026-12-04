use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::QueueIngestSink;
use euhedral_graph::testing::StepClock;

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

struct Rig {
    source: Arc<ConnGroupSource<NoService>>,
    barrier: Arc<StopBarrier>,
    frames: Consumer<FrameBox, Single>,
    clock: Arc<StepClock>,
}

impl Rig {
    fn new() -> Self {
        Self::with_io(Weak::new())
    }

    fn with_io(io: Weak<AsyncIo>) -> Self {
        let clock = StepClock::new();
        let sink = Arc::new(QueueIngestSink::new());
        let barrier = StopBarrier::new(1, sink.clone());
        let source = ConnGroupSource::new(
            0,
            false,
            Arc::new(HttpServerConfig::default()),
            NoService,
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
        state.drain_limit = Some(state.timeouts.arm(at, ShardTimer::DrainLimit));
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
fn a_connection_left_idle_after_a_stop_began_is_closed_by_its_next_visit() {
    // A stop that arrives while a response is still in flight finds the connection busy and
    // leaves it open; once the response is flushed, only the visit itself can close it.
    let io = AsyncIo::open().expect("open AsyncIo");
    let rig = Rig::with_io(Arc::downgrade(&io));
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let client = std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
    let (accepted, _) = listener.accept().expect("accept");

    let mut state = rig.source.state.enter();
    let slot = rig
        .source
        .on_accept_socket(&mut state, accepted.into())
        .expect("accept the socket into the shard");
    state.stop_policy = Some(StopPolicy::immediate());
    assert!(
        state.conns.get(slot).is_some_and(|c| !c.closing_after_tx),
        "the connection starts open"
    );

    rig.source.drive_conn(&mut state, slot);

    assert!(
        state.conns.get(slot).is_none(),
        "an idle connection outlived the stop"
    );
    drop(client);
}
