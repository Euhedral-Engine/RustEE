use euhedral_core::frames::FrameError;
use std::net::TcpStream;
use std::net::{Ipv4Addr, SocketAddr};
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use euhedral_core::frames::FrameHeader;
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_graph::testing::StepClock;
use euhedral_io::AsyncIoOptions;

use crate::frame::{CommunicationMethod, RouteDecision, ServerInbound, ServerResponder};
use crate::message::RequestHead;
use crate::station::timeout_tests::Capture;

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

#[test]
fn the_accept_backoff_ends_at_its_deadline_and_not_before() {
    const BACKOFF: Duration = Duration::from_millis(100);
    let clock = StepClock::new();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let config = Arc::new(HttpServerConfig {
        accept_backoff: BACKOFF,
        ..HttpServerConfig::default()
    });
    let (source, _) = TcpListenerSource::bind_and_start(
        SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        config,
        NoService,
        Weak::new(),
        Weak::new(),
        Arc::downgrade(&io),
        Clock::stepped(Arc::clone(&clock)),
        Arc::new(HttpServerCounters::new()),
        StopBarrier::new(1),
        Arc::new(OnceLock::new()),
        Arc::new(AtomicBool::new(false)),
    )
    .expect("bind listener");
    let (_, queue_producer, mut frames) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    source.clone().add_downstream(Arc::new(Capture {
        producer: queue_producer,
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

#[test]
fn refusing_a_connection_keeps_shutdown_pending_until_the_listener_finishes() {
    for completed_during_ingest in [false, true] {
        let barrier = StopBarrier::new(1);
        let counters = Arc::new(HttpServerCounters::new());
        let conn = TcpConnSource::new(
            0,
            Arc::new(HttpServerConfig::default()),
            #[cfg(feature = "tls")]
            None,
            NoService,
            Weak::new(),
            Clock::wall(),
            counters,
            barrier.clone(),
        )
        .expect("prepare refused connection");
        barrier.add_component();
        barrier.add_intake();
        if completed_during_ingest {
            conn.complete();
        }

        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let _client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (stream, _) = listener.accept().unwrap();
        let (_, returned) = TcpListenerSource::refuse_connection(&conn, stream.into()).unwrap_err();
        assert!(TcpStream::from(returned).peer_addr().is_ok());

        assert!(barrier.begin_stop());
        barrier.intake_done();
        barrier.component_done();
        assert!(
            !barrier.is_intake_closed(),
            "the listener still owns its intake unit"
        );
        barrier.intake_done();
        barrier.component_done();
        assert!(barrier.is_intake_closed());
    }
}

#[test]
fn dropping_the_manual_driver_closes_its_listener_while_a_handle_remains() {
    let mut server = super::super::EuhedralHttpServer::serve_manual(
        HttpServerConfig {
            tcp_bind: Some(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))),
            ..HttpServerConfig::default()
        },
        AsyncIoOptions::default(),
        Clock::wall(),
        NoService,
    )
    .expect("open manual server");
    let handle = server.handle().clone();
    let addr = handle.tcp_addr().unwrap();
    let budget = std::num::NonZeroU64::new(16).unwrap();
    server.drive(budget);
    assert_eq!(
        server.driver.as_ref().unwrap().io().pending(),
        1,
        "the accept was submitted"
    );
    drop(server);

    let rebound = TcpListener::bind(addr).expect("the former listener was closed");
    assert_eq!(handle.tcp_addr(), rebound.local_addr().ok());
}

#[test]
#[expect(
    clippy::disallowed_methods,
    reason = "TEST: wait for a real kernel acknowledgment with a hang guard"
)]
fn a_retired_manual_owner_does_not_keep_the_restarted_listener() {
    let mut old = super::super::EuhedralHttpServer::serve_manual(
        HttpServerConfig {
            tcp_bind: Some(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))),
            ..HttpServerConfig::default()
        },
        AsyncIoOptions::default(),
        Clock::wall(),
        NoService,
    )
    .unwrap();
    let addr = old.handle().tcp_addr().unwrap();
    let mut completion = old.handle().detach(StopPolicy::immediate()).unwrap();
    let budget = std::num::NonZeroU64::new(32).unwrap();
    let deadline = std::time::Instant::now() + Duration::from_secs(10);
    let sockets = loop {
        old.drive(budget);
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "the original server did not release the listener"
        );
        std::thread::yield_now();
    };
    let new = super::super::EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        NoService,
    )
    .unwrap();
    drop(new);
    let rebound = TcpListener::bind(addr).expect("the restarted listener was closed");
    assert_eq!(old.drive(budget), 0);
    assert_eq!(old.handle().tcp_addr(), rebound.local_addr().ok());
}

#[test]
#[expect(
    clippy::disallowed_methods,
    reason = "TEST: wait for a real kernel acknowledgment with a hang guard"
)]
fn detach_reports_failure_if_the_bound_listener_was_already_closed() {
    let mut server = super::super::EuhedralHttpServer::serve_manual(
        HttpServerConfig {
            tcp_bind: Some(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))),
            ..HttpServerConfig::default()
        },
        AsyncIoOptions::default(),
        Clock::wall(),
        NoService,
    )
    .unwrap();
    let addr = server.handle().tcp_addr().unwrap();
    let io = Arc::clone(server.driver.as_ref().unwrap().io());
    let budget = std::num::NonZeroU64::new(32).unwrap();
    server.drive(budget);
    assert_eq!(io.pending(), 1);
    io.kill_all_and_complete();

    let deadline = std::time::Instant::now() + Duration::from_secs(10);
    let rebound = loop {
        server.drive(budget);
        match TcpListener::bind(addr) {
            Ok(listener) => break listener,
            Err(error) if error.kind() == io::ErrorKind::AddrInUse => {
                assert!(
                    std::time::Instant::now() < deadline,
                    "the canceled accept never closed the old listener"
                );
                std::thread::yield_now();
            }
            Err(error) => panic!("rebind failed: {error}"),
        }
    };
    let mut completion = server.handle().detach(StopPolicy::immediate()).unwrap();
    server.drive(budget);
    assert!(completion.is_failed());
    assert!(completion.try_take().is_none());
    assert_eq!(rebound.local_addr().unwrap(), addr);
}
