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
    _clock: Arc<StepClock>,
}

impl Rig {
    fn new() -> Self {
        let clock = StepClock::new();
        let sink = Arc::new(QueueIngestSink::new());
        let barrier = StopBarrier::new(1, sink.clone());
        let source = ConnGroupSource::new(
            0,
            false,
            Arc::new(HttpServerConfig::default()),
            NoService,
            Weak::new(),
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
            _clock: clock,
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
#[should_panic(expected = "nested entry")]
fn an_idle_shard_enters_its_state_once_a_stop_has_started() {
    let rig = Rig::new();
    assert!(rig.barrier.begin_stop());
    let _inside = rig.source.state.enter();

    rig.source.request(1);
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
