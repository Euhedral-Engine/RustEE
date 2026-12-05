use std::net::{Ipv4Addr, SocketAddr};
use std::time::Duration;

use euhedral_core::frames::FrameHeader;
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::QueueIngestSink;
use euhedral_data_structures::queues::MpscQueue;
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

#[allow(
    clippy::disallowed_methods,
    reason = "test driver: runs the frame a worker would, to check its lifecycle"
)]
#[test]
fn the_accept_backoff_ends_at_its_deadline_and_not_before() {
    const BACKOFF: Duration = Duration::from_millis(100);
    let clock = StepClock::new();
    let io = AsyncIo::open().expect("open AsyncIo");
    let sink = Arc::new(QueueIngestSink::new());
    let config = Arc::new(HttpServerConfig {
        accept_backoff: BACKOFF,
        ..HttpServerConfig::default()
    });
    let (source, _) = TcpListenerSource::bind_and_start(
        SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        config,
        NoService,
        Weak::new(),
        Arc::downgrade(&io),
        Clock::stepped(Arc::clone(&clock)),
        Arc::new(QueueFrameSink(sink.clone())),
        Arc::new(HttpServerCounters::new()),
        StopBarrier::new(1, sink),
        Vec::new(),
    )
    .expect("bind listener");
    let queue = MpscQueue::<FrameBox>::with_pool(16, 2);
    let mut frames = queue.consumer();
    source.clone().add_downstream(Arc::new(Capture {
        producer: queue.producer(),
    }));
    let mut visit = || {
        source.request(1);
        if let Some(key) = frames.poll() {
            DefaultExecutor::new().run(key);
        }
    };
    let accepting = || source.state.enter().accept_op.is_some();

    source
        .station
        .post(ListenerEvent::Accepted(Err(io::Error::other(
            "accept failed",
        ))));
    visit();
    clock.advance_by(BACKOFF - Duration::from_millis(1));
    visit();
    assert!(!accepting(), "accepting again before the back-off ended");
    clock.advance_by(Duration::from_millis(1));
    visit();
    assert!(accepting(), "never accepted again after the back-off");
}
