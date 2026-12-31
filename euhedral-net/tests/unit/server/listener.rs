use crate::server::EuhedralHttpServer;
use std::net::TcpStream;
use std::net::{Ipv4Addr, SocketAddr};
use std::num::NonZeroU64;
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameError, FrameHeader};
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::utils::spin_wait::await_while;
use euhedral_data_structures::queues::{MpscQueue, Multi, Producer};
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
fn detach_retains_the_client_when_stop_precedes_a_successful_accept_completion() {
    let mut server = EuhedralHttpServer::serve_manual(
        HttpServerConfig {
            tcp_bind: Some(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))),
            ..HttpServerConfig::default()
        },
        AsyncIoOptions::default(),
        Clock::wall(),
        NoService,
    )
    .unwrap();
    let handle = server.handle().clone();
    let budget = NonZeroU64::new(16).unwrap();
    server.drive(budget);
    let io = Arc::clone(server.driver.as_ref().unwrap().io());
    assert_eq!(io.pending(), 1);
    let _client = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();

    // Hold the completed accept outside the driver until the listener runs Stop.
    let deadline = Instant::now() + Duration::from_secs(10);
    await_while(|| {
        assert!(Instant::now() < deadline, "accept was never reaped");
        io.reap() == 0
    });
    let mut held = None;
    io.pull(&mut |frame| held = Some(frame), &mut |_| false, 1);
    let held = held.expect("the completed accept was not queued");
    assert!(held.downcast_ref::<AcceptIoFrame<NoService>>().is_some());
    let mut completion = handle.detach(StopPolicy::default()).unwrap();
    assert_eq!(server.drive(budget), 1);
    assert!(!handle.is_intake_closed());
    DefaultExecutor::new().run(held);

    let sockets = loop {
        server.drive(budget);
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            Instant::now() < deadline,
            "detach never returned the listener"
        );
    };
    assert!(handle.is_intake_closed());
    assert_eq!(handle.counters().accepted(), 0);
    let restarted = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        NoService,
    )
    .unwrap();
    assert_eq!(restarted.handle().counters().active_tcp_connections(), 1);
}

#[test]
fn closing_idle_admission_keeps_a_racing_accept_and_returns_a_racing_adoption() {
    let mut server = EuhedralHttpServer::serve_manual(
        HttpServerConfig {
            tcp_bind: Some(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))),
            ..HttpServerConfig::default()
        },
        AsyncIoOptions::default(),
        Clock::wall(),
        NoService,
    )
    .unwrap();
    let handle = server.handle().clone();
    let budget = NonZeroU64::new(16).unwrap();
    server.drive(budget);
    let io = Arc::clone(server.driver.as_ref().unwrap().io());
    let peer = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    await_while(|| {
        assert!(Instant::now() < deadline, "accept was never reaped");
        io.reap() == 0
    });

    // Step between the idle claim and publication of the stop event.
    handle.counters().close_idle_admissions().unwrap();
    let other = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let other_peer = TcpStream::connect(other.local_addr().unwrap()).unwrap();
    let (adopted, _) = other.accept().unwrap();
    let (error, returned) = server.adopt_tcp(adopted).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::NotConnected);
    assert_eq!(
        returned.peer_addr().unwrap(),
        other_peer.local_addr().unwrap()
    );
    server.drive(budget);
    assert_eq!(io.pending(), 0, "the listener submitted another accept");
    assert_eq!(handle.counters().accepted(), 0);
    assert_eq!(handle.counters().rejected_at_cap(), 0);

    let mut completion = handle.detach(StopPolicy::immediate()).unwrap();
    let mut sockets = loop {
        server.drive(budget);
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            Instant::now() < deadline,
            "detach never returned the racing client"
        );
    };
    assert_eq!(
        sockets.take_accepted_tcp().unwrap().peer_addr().unwrap(),
        peer.local_addr().unwrap()
    );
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
    let mut sockets = None;
    await_while(|| {
        old.drive(budget);
        sockets = completion.try_take();
        if sockets.is_none() {
            assert!(
                std::time::Instant::now() < deadline,
                "the original server did not release the listener"
            );
        }
        sockets.is_none()
    });
    let sockets = sockets.unwrap();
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
    let mut rebound = None;
    await_while(|| {
        server.drive(budget);
        match TcpListener::bind(addr) {
            Ok(listener) => rebound = Some(listener),
            Err(error) if error.kind() == io::ErrorKind::AddrInUse => {
                assert!(
                    std::time::Instant::now() < deadline,
                    "the canceled accept never closed the old listener"
                );
            }
            Err(error) => panic!("rebind failed: {error}"),
        }
        rebound.is_none()
    });
    let rebound = rebound.unwrap();
    let mut completion = server.handle().detach(StopPolicy::immediate()).unwrap();
    server.drive(budget);
    assert!(completion.is_failed());
    assert!(completion.try_take().is_none());
    assert_eq!(rebound.local_addr().unwrap(), addr);
}

struct RecordClosed {
    handle: super::super::HttpServerHandle,
    tx: Producer<(&'static str, bool, u64), Multi>,
    name: &'static str,
}

impl Frame for RecordClosed {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.tx
            .offer((
                self.name,
                self.handle.is_intake_closed(),
                self.handle.counters().active_tcp_connections(),
            ))
            .unwrap();
        Ok(())
    }
}

#[test]
fn dropping_the_manual_driver_closes_admitted_sockets_and_delivers_queued_callbacks() {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let addr = listener.local_addr().unwrap();
    let _peer = TcpStream::connect(addr).unwrap();
    let (stream, _) = listener.accept().unwrap();
    let mut server = super::super::EuhedralHttpServer::serve_manual_with_listener(
        HttpServerConfig::default(),
        listener,
        AsyncIoOptions::default(),
        Clock::wall(),
        NoService,
    )
    .unwrap();
    let handle = server.handle().clone();
    server.adopt_tcp(stream).unwrap();
    assert_eq!(handle.counters().active_tcp_connections(), 1);

    let (_, tx, mut rx) = MpscQueue::with_pool_and_handles(4, 1);
    let closed = |name| {
        FrameBox::new(
            FrameHeader::new(0),
            RecordClosed {
                handle: handle.clone(),
                tx: tx.clone(),
                name,
            },
        )
    };
    handle.on_intake_closed(closed("intake"));
    handle.stop(closed("stopped"));
    drop(server);

    assert_eq!(rx.poll().unwrap(), ("intake", true, 0));
    assert_eq!(rx.poll().unwrap(), ("stopped", true, 0));
    assert!(rx.poll().is_none());
    assert!(handle.is_intake_closed());
    assert_eq!(handle.counters().active_tcp_connections(), 0);
}
