use super::h1_wire::{h1_read_exact_body, h1_read_head, h1_read_next_chunk};
#[cfg(feature = "http3")]
use super::h3_wire::H3LoopbackClient;
use super::rig::ServerRig;
use super::service::TestService;
#[cfg(feature = "http3")]
use super::support::udp_config;
use super::support::{
    PATIENCE, SignalFrame, loopback_ephemeral, recv_patience, start_lattice, tcp_config,
    write_all_eintr,
};
#[cfg(feature = "http3")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "http3")]
use super::tls::make_quic_tls_server_config;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_graph::clock::Clock;
use euhedral_io::AsyncIoOptions;
use euhedral_net::ManualHttpServer;
#[cfg(feature = "http3")]
use euhedral_net::message::Method;
use euhedral_net::message::ResponseHead;
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::server::{EuhedralHttpServer, HttpServerConfig, HttpServerSockets, StopPolicy};
use std::io;
use std::io::Read;
use std::net::{TcpListener, TcpStream};
use std::num::NonZeroU64;
#[cfg(feature = "http3")]
use std::sync::Arc;
use std::sync::mpsc;
use std::thread::{self, ThreadId};
use std::time::{Duration, Instant};

fn drive_http_until<T>(
    server: &mut ManualHttpServer,
    what: &str,
    mut ready: impl FnMut() -> Option<T>,
) -> T {
    let deadline = Instant::now() + PATIENCE;
    let budget = NonZeroU64::MIN;
    loop {
        if let Some(value) = ready() {
            return value;
        }
        assert!(Instant::now() < deadline, "{what}");
        assert!(server.drive(budget) <= budget.get());
    }
}

const UNARY_REQUEST: &[u8] = b"GET /unary HTTP/1.1\r\nHost: localhost\r\n\r\n";
const GATED_REQUEST: &[u8] = b"GET /gated-detached HTTP/1.1\r\nHost: localhost\r\n\r\n";

fn assert_handoff_response(client: &mut impl Read) {
    let mut buf = Vec::new();
    let response = h1_read_head(client, &mut buf);
    assert_eq!(response.status, 200);
    assert_eq!(h1_read_exact_body(client, &mut buf, 6), b"unary:");
}

fn drive_handoff_response(server: &mut ManualHttpServer, client: &mut TcpStream) {
    use std::io::Cursor;

    let mut response = Vec::new();
    drive_http_until(server, "manual server did not finish the response", || {
        let mut chunk = [0; 512];
        match client.read(&mut chunk) {
            Ok(0) => panic!("manual server closed before completing the response"),
            Ok(n) => response.extend_from_slice(&chunk[..n]),
            Err(err)
                if matches!(
                    err.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                ) => {}
            Err(err) => panic!("reading manual server response failed: {err}"),
        }
        response.ends_with(b"\r\n\r\nunary:").then_some(())
    });
    assert_handoff_response(&mut Cursor::new(response));
}

fn detach_with_queued_accept() -> (HttpServerSockets, TcpStream) {
    let mut server = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let handle = server.handle().clone();
    let addr = handle.tcp_addr().unwrap();
    let budget = NonZeroU64::MIN;
    let deadline = Instant::now() + PATIENCE;
    while server.drive(budget) == 0 {
        assert!(
            Instant::now() < deadline,
            "listener never started accepting"
        );
    }
    let mut client = TcpStream::connect(addr).unwrap();
    write_all_eintr(&mut client, UNARY_REQUEST).unwrap();
    client.set_nonblocking(true).unwrap();

    // The only outstanding work is the accept. Run its completion but leave the
    // resulting event queued for the listener until detach has claimed intake.
    while server.drive(budget) == 0 {
        assert!(Instant::now() < deadline, "accept completion never arrived");
    }
    assert_eq!(handle.counters().accepted(), 0);
    let mut completion = handle.detach(StopPolicy::immediate()).unwrap();
    let sockets = drive_http_until(&mut server, "detach never returned the listener", || {
        completion.try_take()
    });
    assert!(completion.try_take().is_none());
    assert!(handle.is_intake_closed());
    assert_eq!(handle.counters().accepted(), 0);
    assert_eq!(handle.counters().active_tcp_connections(), 0);
    (sockets, client)
}

#[test]
fn taking_the_accepted_client_transfers_its_unread_request_once() {
    let (mut sockets, client) = detach_with_queued_accept();
    let mut stream = sockets.take_accepted_tcp().expect("saved client");
    assert!(sockets.take_accepted_tcp().is_none());
    assert_eq!(stream.peer_addr().unwrap(), client.local_addr().unwrap());
    #[cfg(unix)]
    {
        let (listener, udp) = sockets.into_std();
        assert_eq!(
            listener.unwrap().local_addr().unwrap(),
            client.peer_addr().unwrap()
        );
        assert!(udp.is_none());
    }
    #[cfg(windows)]
    drop(sockets);

    stream.set_nonblocking(false).unwrap();
    stream.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut request = [0; UNARY_REQUEST.len()];
    stream
        .read_exact(&mut request)
        .expect("the first request remained unread");
    assert_eq!(&request, UNARY_REQUEST);
}

#[test]
fn a_restarted_listener_serves_the_client_accepted_during_detach() {
    let (sockets, mut client) = detach_with_queued_accept();
    let (error, sockets) = EuhedralHttpServer::serve_manual_with_sockets(
        tcp_config(loopback_ephemeral()),
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .expect_err("conflicting bind address must return both sockets");
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    let mut restarted = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    drive_handoff_response(&mut restarted, &mut client);
    assert_eq!(restarted.handle().counters().accepted(), 1);
    assert_eq!(restarted.handle().counters().requests(), 1);
}

#[test]
fn try_detach_keeps_an_adopted_connection_serving_and_can_be_retried() {
    let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
    let addr = listener.local_addr().unwrap();
    let mut client = TcpStream::connect(addr).unwrap();
    let (stream, _) = listener.accept().unwrap();
    let mut server = EuhedralHttpServer::serve_manual_with_listener(
        HttpServerConfig {
            max_connections: 1,
            ..HttpServerConfig::default()
        },
        listener,
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let handle = server.handle().clone();
    server.adopt_tcp(stream).unwrap();
    let policy = StopPolicy::immediate();
    assert_eq!(
        handle.try_detach(policy).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    assert!(!handle.is_intake_closed());

    let extra = TcpListener::bind(loopback_ephemeral()).unwrap();
    let _peer = TcpStream::connect(extra.local_addr().unwrap()).unwrap();
    let (other, _) = extra.accept().unwrap();
    assert_eq!(
        server.adopt_tcp(other).unwrap_err().0.kind(),
        io::ErrorKind::WouldBlock
    );
    assert_eq!(handle.counters().rejected_at_cap(), 1);
    write_all_eintr(&mut client, UNARY_REQUEST).unwrap();
    client.set_nonblocking(true).unwrap();
    drive_handoff_response(&mut server, &mut client);
    drop(client);
    drive_http_until(&mut server, "the adopted connection never closed", || {
        (handle.counters().active_connections() == 0).then_some(())
    });

    let mut completion = handle.try_detach(policy).unwrap();
    assert!(handle.try_detach(policy).is_err());
    assert!(handle.detach(policy).is_err());
    let sockets = drive_http_until(&mut server, "idle retry never detached", || {
        completion.try_take()
    });
    let restarted = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    assert_eq!(restarted.handle().tcp_addr(), Some(addr));
    assert_eq!(restarted.handle().counters().accepted(), 0);
}

#[test]
fn try_detach_leaves_a_quiet_bidi_stream_ready_for_its_next_message() {
    let server = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let lattice = start_lattice();
    let handle = server.attach(&lattice).unwrap();
    let mut client = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(
        &mut client,
        b"POST /bidi HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n",
    )
    .unwrap();
    let mut buf = Vec::new();
    assert_eq!(h1_read_head(&mut client, &mut buf).status, 200);
    assert_eq!(
        h1_read_next_chunk(&mut client, &mut buf).0.as_deref(),
        Some(b"echo:a".as_slice())
    );

    assert_eq!(
        handle
            .try_detach(StopPolicy::immediate())
            .unwrap_err()
            .kind(),
        io::ErrorKind::WouldBlock
    );
    write_all_eintr(&mut client, b"1\r\nb\r\n0\r\n\r\n").unwrap();
    assert_eq!(
        h1_read_next_chunk(&mut client, &mut buf).0.as_deref(),
        Some(b"echo:b".as_slice())
    );
    assert!(h1_read_next_chunk(&mut client, &mut buf).0.is_none());
    let (stopped, rx) = SignalFrame::pair();
    handle.stop_now(stopped);
    recv_patience(&rx, "stop after busy detach refusal");
    lattice.close().wait();
}

#[cfg(feature = "http3")]
#[test]
fn try_detach_keeps_a_quic_connection_available_for_another_request() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x93; 32], [0x94; 32], b"EuhedralTestCA-TryDetach");
    let tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let server = EuhedralHttpServer::serve_manual(
        udp_config(loopback_ephemeral(), tls),
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let lattice = start_lattice();
    let handle = server.attach(&lattice).unwrap();
    let mut client = H3LoopbackClient::connect(handle.udp_addr().unwrap(), ca);
    for _ in 0..2 {
        let stream = client.send_request(Method::Get, "/unary", true);
        client.drive_until("the QUIC peer never received its response", |client| {
            client.streams.get(&stream).is_some_and(|s| s.ended)
        });
        assert_eq!(client.streams[&stream].body, b"unary:");
        assert_eq!(handle.counters().active_quic_connections(), 1);
        assert_eq!(
            handle
                .try_detach(StopPolicy::immediate())
                .unwrap_err()
                .kind(),
            io::ErrorKind::WouldBlock
        );
    }
    let mut completion = handle.detach(StopPolicy::immediate()).unwrap();
    let deadline = Instant::now() + PATIENCE;
    while completion.try_take().is_none() {
        assert!(!completion.is_failed());
        assert!(
            Instant::now() < deadline,
            "forced detach never returned the UDP socket"
        );
        thread::yield_now();
    }
    assert_eq!(handle.counters().active_quic_connections(), 0);
    lattice.close().wait();
}

#[test]
fn attach_then_detach_retires_its_sources_before_the_lattice_closes() {
    let lattice = start_lattice();
    let before_attach = lattice.registry().upstream_handle_count();
    let server = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let handle = server.attach(&lattice).unwrap();
    let kept_handle = handle.clone();
    let addr = kept_handle.tcp_addr().unwrap();
    assert_eq!(
        lattice.registry().upstream_handle_count(),
        before_attach + 1
    );

    let mut completion = handle.detach(StopPolicy::immediate()).unwrap();
    let deadline = Instant::now() + PATIENCE;
    let sockets = loop {
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            !completion.is_failed(),
            "the live lattice interrupted detach"
        );
        assert!(
            Instant::now() < deadline,
            "detach did not retire its sources"
        );
        std::thread::yield_now();
    };

    assert!(kept_handle.is_intake_closed());
    assert_eq!(lattice.registry().upstream_handle_count(), before_attach);
    assert!(lattice.start().is_ok());
    let restarted = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    assert_eq!(restarted.handle().tcp_addr(), Some(addr));
    lattice.close().wait();
}

#[test]
fn live_manual_connections_survive_attach_refusal_and_lattice_handoff() {
    let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
    let addr = listener.local_addr().unwrap();
    let mut client = TcpStream::connect(addr).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    let (stream, _) = listener.accept().unwrap();
    let service = TestService::new();
    let gate = service.set_detached_gate();
    let (error, listener) = EuhedralHttpServer::serve_manual_with_listener(
        tcp_config(loopback_ephemeral()),
        listener,
        AsyncIoOptions::default(),
        Clock::wall(),
        service.clone(),
    )
    .expect_err("a bind address conflicts with a pre-bound listener");
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(listener.local_addr().unwrap(), addr);
    let mut server = EuhedralHttpServer::serve_manual_with_listener(
        HttpServerConfig::default(),
        listener,
        AsyncIoOptions::default(),
        Clock::wall(),
        service.clone(),
    )
    .unwrap();
    server.adopt_tcp(stream).expect("adopt the accepted client");
    write_all_eintr(&mut client, GATED_REQUEST).unwrap();
    let adopted_responder = drive_http_until(
        &mut server,
        "adopted request did not reach the service",
        || gate.try_recv().ok(),
    );

    let gate = service.set_detached_gate();
    let mut listener_client = TcpStream::connect(addr).unwrap();
    listener_client.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut listener_client, GATED_REQUEST).unwrap();
    let listener_responder = drive_http_until(
        &mut server,
        "listener-accepted request did not reach the service",
        || gate.try_recv().ok(),
    );

    let closed = start_lattice();
    closed.close().wait();
    let server = match server.attach(&closed) {
        Err((_, server)) => server,
        Ok(_) => panic!("closed lattice accepted the live server"),
    };
    assert_eq!(server.handle().tcp_addr(), Some(addr));

    let lattice = start_lattice();
    let handle = match server.attach(&lattice) {
        Ok(handle) => handle,
        Err((err, _)) => panic!("attach to running lattice failed: {err}"),
    };
    for (mut responder, client) in [
        (adopted_responder, &mut client),
        (listener_responder, &mut listener_client),
    ] {
        responder
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"unary:")),
            )
            .unwrap();
        assert_handoff_response(client);
    }

    write_all_eintr(&mut client, UNARY_REQUEST).unwrap();
    assert_handoff_response(&mut client);
    let (stopped, rx) = SignalFrame::pair();
    handle.stop_now(stopped);
    assert!(handle.detach(StopPolicy::immediate()).is_err());
    recv_patience(&rx, "attached server stopped");
    lattice.close().wait();
}

struct LateCallback {
    intake: bool,
    tx: mpsc::Sender<(bool, ThreadId)>,
}

impl Frame for LateCallback {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.tx.send((self.intake, thread::current().id())).unwrap();
        Ok(())
    }
}

#[test]
fn detached_listener_restarts_after_the_old_lattice_closes() {
    let service = TestService::new();
    let gate = service.set_detached_gate();
    let server = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        service,
    )
    .unwrap();
    let lattice = start_lattice();
    let handle = match server.attach(&lattice) {
        Ok(handle) => handle,
        Err((err, _)) => panic!("attach to running lattice failed: {err}"),
    };
    let clone = handle.clone();
    let addr = handle.tcp_addr().unwrap();
    let mut client = TcpStream::connect(addr).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut client, GATED_REQUEST).unwrap();
    let mut responder = recv_patience(&gate, "request held during detach");

    let policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let (intake_closed, intake_rx) = SignalFrame::pair();
    handle.on_intake_closed(intake_closed);
    let mut completion = clone.detach(policy).expect("detach bound listener");
    recv_patience(&intake_rx, "detach closed intake");
    assert!(
        handle.detach(policy).is_err(),
        "second detach claimed the listener"
    );
    assert!(
        completion.try_take().is_none(),
        "detach released an active request"
    );
    let (stopped, stopped_rx) = SignalFrame::pair();
    handle.stop_with(policy, stopped);
    responder
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"unary:")),
        )
        .unwrap();
    assert_handoff_response(&mut client);
    recv_patience(&stopped_rx, "detaching server stopped");
    let deadline = Instant::now() + PATIENCE;
    let sockets = loop {
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            Instant::now() < deadline,
            "detached listener did not become available"
        );
        std::thread::yield_now();
    };
    assert!(
        completion.try_take().is_none(),
        "detached listener was returned twice"
    );
    lattice.close().wait();

    let registering_thread = thread::current().id();
    let (tx, rx) = mpsc::channel();
    clone.on_intake_closed(FrameBox::new(
        FrameHeader::new(7),
        LateCallback {
            intake: true,
            tx: tx.clone(),
        },
    ));
    assert_eq!(rx.try_recv().unwrap(), (true, registering_thread));
    handle.stop_now(FrameBox::new(
        FrameHeader::new(7),
        LateCallback {
            intake: false,
            tx: tx.clone(),
        },
    ));
    assert_eq!(rx.try_recv().unwrap(), (false, registering_thread));
    assert_eq!(rx.try_recv(), Err(mpsc::TryRecvError::Empty));

    let service = TestService::new();
    let gate = service.set_detached_gate();
    let (error, sockets) = EuhedralHttpServer::serve_manual_with_sockets(
        tcp_config(loopback_ephemeral()),
        sockets,
        Clock::wall(),
        service.clone(),
    )
    .expect_err("a bind address conflicts with detached sockets");
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    let mut client = TcpStream::connect(addr).unwrap();
    write_all_eintr(&mut client, GATED_REQUEST).unwrap();

    let mut server = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        service,
    )
    .unwrap();
    assert_eq!(server.handle().tcp_addr(), Some(addr));
    let responder = drive_http_until(
        &mut server,
        "restarted listener did not serve the client",
        || gate.try_recv().ok(),
    );
    let handle = server.handle().clone();
    let mut completion = handle.detach(StopPolicy::immediate()).unwrap();
    let sockets = drive_http_until(
        &mut server,
        "immediate detach did not release the listener",
        || completion.try_take(),
    );
    assert!(responder.is_canceled());

    let refusal_listener = TcpListener::bind(loopback_ephemeral()).unwrap();
    let mut peer = TcpStream::connect(refusal_listener.local_addr().unwrap()).unwrap();
    let (stream, _) = refusal_listener.accept().unwrap();
    stream.set_read_timeout(Some(PATIENCE)).unwrap();
    let (_, mut returned) = server
        .adopt_tcp(stream)
        .expect_err("a detaching server must refuse a new connection");
    write_all_eintr(&mut peer, b"owner").unwrap();
    let mut payload = [0; 5];
    returned.read_exact(&mut payload).unwrap();
    assert_eq!(&payload, b"owner");

    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        let (tcp, udp) = sockets.into_std();
        assert_eq!(tcp.unwrap().local_addr().unwrap(), addr);
        assert!(udp.is_none());
    }
    #[cfg(windows)]
    drop(sockets);
}

#[test]
fn manual_drop_cancels_active_responders_and_closes_queued_requests() {
    let service = TestService::new();
    let gate = service.set_detached_gate();
    let mut server = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        service,
    )
    .unwrap();
    let handle = server.handle().clone();
    let addr = handle.tcp_addr().unwrap();
    let mut first = TcpStream::connect(addr).unwrap();
    write_all_eintr(&mut first, GATED_REQUEST).unwrap();
    let responder = drive_http_until(&mut server, "first handler held its response", || {
        gate.try_recv().ok()
    });
    assert!(!responder.is_canceled());

    let mut second = TcpStream::connect(addr).unwrap();
    write_all_eintr(&mut second, GATED_REQUEST).unwrap();
    drive_http_until(
        &mut server,
        "second request reached the ready queue",
        || (handle.counters().requests() == 2).then_some(()),
    );
    assert!(
        gate.try_recv().is_err(),
        "the second handler has not executed"
    );
    assert_eq!(handle.counters().active_tcp_connections(), 2);
    drop(server);

    assert!(responder.is_canceled());
    assert!(
        gate.try_recv().is_err(),
        "drop did not execute the queued handler"
    );
    assert!(handle.is_intake_closed());
    assert_eq!(handle.counters().active_tcp_connections(), 0);
}

#[cfg(feature = "http3")]
#[test]
fn detached_http3_socket_restarts_on_its_bound_address() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x91; 32], [0x92; 32], b"EuhedralTestCA-Detach");
    let tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let mut server = EuhedralHttpServer::serve_manual(
        udp_config(loopback_ephemeral(), Arc::clone(&tls)),
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let addr = server.handle().udp_addr().unwrap();
    let mut completion = server.handle().detach(StopPolicy::immediate()).unwrap();
    let sockets = drive_http_until(
        &mut server,
        "detach did not release the QUIC socket",
        || completion.try_take(),
    );
    let config = HttpServerConfig {
        quic_tls: Some(tls),
        ..HttpServerConfig::default()
    };
    let server = EuhedralHttpServer::serve_manual_with_sockets(
        config,
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    assert_eq!(server.handle().udp_addr(), Some(addr));
    let lattice = start_lattice();
    let handle = match server.attach(&lattice) {
        Ok(handle) => handle,
        Err((err, _)) => panic!("attach to running lattice failed: {err}"),
    };
    let mut client = H3LoopbackClient::connect(addr, ca);
    let stream = client.send_request(Method::Get, "/unary", true);
    client.drive_until(
        "restarted QUIC socket did not serve the request",
        |client| client.streams.get(&stream).is_some_and(|state| state.ended),
    );
    assert_eq!(client.streams[&stream].status, Some(200));
    assert_eq!(client.streams[&stream].body, b"unary:");
    let (stopped, rx) = SignalFrame::pair();
    handle.stop_now(stopped);
    recv_patience(&rx, "restarted HTTP/3 server stopped");
    lattice.close().wait();
}

#[cfg(feature = "http3")]
#[test]
fn immediate_http3_stop_cancels_open_streams_and_releases_active_connections() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x97; 32], [0x98; 32], b"EuhedralTestCA-StopCount");
    let tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let gate = service.set_detached_gate();
    let clock = euhedral_graph::testing::StepClock::new();
    let rig = ServerRig::start_stepped(udp_config(loopback_ephemeral(), tls), service, clock);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);
    client.send_request(Method::Get, "/gated-detached", true);
    let responder = recv_patience(&gate, "HTTP/3 handler held the response");
    assert_eq!(rig.handle.counters().active_quic_connections(), 1);

    let (stopped, stopped_rx) = SignalFrame::pair();
    rig.handle.stop_now(stopped);
    recv_patience(&stopped_rx, "HTTP/3 server stopped with an open stream");
    assert!(responder.is_canceled());
    assert_eq!(rig.handle.counters().active_quic_connections(), 0);
    rig.teardown_after_stopped();
}

#[cfg(any(target_os = "linux", target_os = "android"))]
#[test]
fn legacy_detach_preserves_the_listener_and_a_client_queued_before_restart() {
    let rig = ServerRig::start(tcp_config(loopback_ephemeral()), TestService::new());
    let addr = rig.tcp_addr();
    let mut completion = rig.handle.detach(StopPolicy::immediate()).unwrap();
    let deadline = Instant::now() + PATIENCE;
    let sockets = loop {
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            Instant::now() < deadline,
            "legacy listener was not released"
        );
        std::thread::yield_now();
    };
    rig.teardown_after_stopped();

    // A connection queued before restart can only be served by the original listener.
    let mut client = TcpStream::connect(addr).unwrap();
    write_all_eintr(&mut client, UNARY_REQUEST).unwrap();
    client.set_nonblocking(true).unwrap();
    let mut server = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    drive_handoff_response(&mut server, &mut client);
    let (stopped, rx) = SignalFrame::pair();
    server.handle().stop_now(stopped);
    drive_http_until(&mut server, "manual server did not stop", || {
        rx.try_recv().ok()
    });
}

#[cfg(windows)]
#[test]
fn windows_legacy_detach_refusal_leaves_the_server_running() {
    let rig = ServerRig::start(tcp_config(loopback_ephemeral()), TestService::new());
    assert!(rig.handle.detach(StopPolicy::immediate()).is_err());
    let mut client = TcpStream::connect(rig.tcp_addr()).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut client, UNARY_REQUEST).unwrap();
    assert_handoff_response(&mut client);
    let (stopped, rx) = SignalFrame::pair();
    rig.handle.stop_now(stopped);
    recv_patience(&rx, "legacy server stopped");
    rig.teardown_after_stopped();
}

use euhedral_graph::testing::StepClock;
use euhedral_net::server::HttpServerDetach;

fn admitted_client(config: HttpServerConfig, clock: Clock) -> (ManualHttpServer, TcpStream) {
    let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
    let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    client.set_write_timeout(Some(PATIENCE)).unwrap();
    let (stream, _) = listener.accept().unwrap();
    let mut server = EuhedralHttpServer::serve_manual_with_listener(
        config,
        listener,
        AsyncIoOptions::default(),
        clock,
        TestService::new(),
    )
    .unwrap();
    server.adopt_tcp(stream).unwrap();
    assert_eq!(server.handle().counters().active_tcp_connections(), 1);
    (server, client)
}

fn detach_admitted_client(server: &mut ManualHttpServer, policy: StopPolicy) -> HttpServerDetach {
    let completion = server.handle().detach(policy).unwrap();
    // No accept was armed. Visit every source for the stop and its connection events.
    server.drive(NonZeroU64::MAX);
    server.drive(NonZeroU64::MAX);
    assert!(!server.handle().is_intake_closed());
    completion
}

#[test]
fn detach_serves_the_first_request_and_closes_before_the_next() {
    let (mut server, mut client) = admitted_client(
        HttpServerConfig::default(),
        Clock::stepped(StepClock::new()),
    );
    let handle = server.handle().clone();
    let mut completion = detach_admitted_client(&mut server, StopPolicy::default());
    assert!(completion.try_take().is_none());
    let mut bytes =
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\none".to_vec();
    bytes.extend_from_slice(UNARY_REQUEST);
    write_all_eintr(&mut client, &bytes).unwrap();
    let mut sockets = drive_http_until(&mut server, "first response did not drain", || {
        completion.try_take()
    });
    assert!(sockets.take_accepted_tcp().is_none());
    assert!(handle.is_intake_closed());
    assert_eq!(handle.counters().active_tcp_connections(), 0);
    assert_eq!(handle.counters().requests(), 1);
    let mut buf = Vec::new();
    let head = h1_read_head(&mut client, &mut buf);
    assert_eq!(head.status, 200);
    assert_eq!(head.header("connection"), Some("close"));
    assert_eq!(h1_read_exact_body(&mut client, &mut buf, 9), b"unary:one");
}

#[test]
fn detach_holds_a_silent_client_only_until_the_drain_deadline() {
    let clock = StepClock::new();
    let (mut server, _client) =
        admitted_client(HttpServerConfig::default(), Clock::stepped(clock.clone()));
    let handle = server.handle().clone();
    let mut completion = detach_admitted_client(
        &mut server,
        StopPolicy {
            drain_limit: Some(Duration::from_secs(1)),
            ..StopPolicy::default()
        },
    );
    clock.advance_by(Duration::from_millis(999));
    server.drive(NonZeroU64::MAX);
    assert!(!handle.is_intake_closed());
    assert_eq!(handle.counters().active_tcp_connections(), 1);
    clock.advance_by(Duration::from_millis(1));
    drive_http_until(&mut server, "silent client outlived detach", || {
        completion.try_take()
    });
    assert!(handle.is_intake_closed());
    assert_eq!(handle.counters().active_tcp_connections(), 0);
}

#[test]
fn stop_and_immediate_detach_close_idle_clients_without_a_first_request() {
    let clock = Clock::stepped(StepClock::new());
    let (mut server, _client) = admitted_client(HttpServerConfig::default(), clock.clone());
    let (stopped, rx) = SignalFrame::pair();
    server.handle().stop_with(StopPolicy::default(), stopped);
    drive_http_until(&mut server, "ordinary stop waited for a request", || {
        rx.try_recv().ok()
    });
    assert_eq!(server.handle().counters().active_tcp_connections(), 0);

    let (mut server, _client) = admitted_client(HttpServerConfig::default(), clock);
    let mut completion = server.handle().detach(StopPolicy::immediate()).unwrap();
    drive_http_until(&mut server, "immediate detach waited for a request", || {
        completion.try_take()
    });
    assert_eq!(server.handle().counters().active_tcp_connections(), 0);
}

#[test]
fn detach_closes_a_keep_alive_client_after_its_first_response() {
    let (mut server, mut client) = admitted_client(
        HttpServerConfig::default(),
        Clock::stepped(StepClock::new()),
    );
    write_all_eintr(&mut client, UNARY_REQUEST).unwrap();
    client.set_nonblocking(true).unwrap();
    drive_handoff_response(&mut server, &mut client);
    let mut completion = server.handle().detach(StopPolicy::default()).unwrap();
    drive_http_until(&mut server, "detach waited for a second request", || {
        completion.try_take()
    });
    assert_eq!(server.handle().counters().requests(), 1);
    assert_eq!(server.handle().counters().active_tcp_connections(), 0);
}

#[test]
fn detach_keeps_the_original_deadline_while_bidi_data_flows() {
    let clock = StepClock::new();
    let (mut server, mut client) =
        admitted_client(HttpServerConfig::default(), Clock::stepped(clock.clone()));
    let handle = server.handle().clone();
    let mut completion = detach_admitted_client(
        &mut server,
        StopPolicy {
            drain_limit: Some(Duration::from_secs(3)),
            ..StopPolicy::default()
        },
    );
    clock.advance_by(Duration::from_secs(1));
    write_all_eintr(
        &mut client,
        b"POST /bidi HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\na",
    )
    .unwrap();
    client.set_nonblocking(true).unwrap();
    for expected in [b"echo:a", b"echo:b"] {
        let mut response = Vec::new();
        drive_http_until(&mut server, "bidi echo never arrived", || {
            let mut buf = [0; 512];
            match client.read(&mut buf) {
                Ok(0) => panic!("bidi stream closed early"),
                Ok(n) => response.extend_from_slice(&buf[..n]),
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::Interrupted | io::ErrorKind::WouldBlock
                    ) => {}
                Err(e) => panic!("reading bidi echo failed: {e}"),
            }
            response
                .windows(expected.len())
                .any(|bytes| bytes == expected)
                .then_some(())
        });
        assert!(handle.is_intake_closed());
        assert!(completion.try_take().is_none());
        clock.advance_by(Duration::from_secs(1));
        if expected == b"echo:a" {
            write_all_eintr(&mut client, b"b").unwrap();
        }
    }
    drive_http_until(
        &mut server,
        "bidi activity extended the drain deadline",
        || completion.try_take(),
    );
    assert_eq!(handle.counters().active_tcp_connections(), 0);
}

#[cfg(all(feature = "tls", feature = "http2"))]
#[test]
fn detach_allows_tls_negotiation_and_the_first_http2_response() {
    use super::h2_wire::{H2DrainOutcome, H2LoopbackClient};
    use super::test_certs::make_test_ca_and_leaf_cert;
    use super::tls::{make_rustls_client_config, make_tcp_tls_server_config};
    use euhedral_net::message::Method;
    use euhedral_net::tls::{AlpnProtocol, TlsOffloadMode};
    use rustls::{ClientConnection, StreamOwned};

    let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x61; 32], [0x62; 32], b"DetachCA");
    let cfg = HttpServerConfig {
        tls: Some(make_tcp_tls_server_config(
            ca.clone(),
            leaf,
            key,
            vec![AlpnProtocol::Http2],
            TlsOffloadMode::UserspaceOnly,
        )),
        ..HttpServerConfig::default()
    };
    let (mut server, client) = admitted_client(cfg, Clock::stepped(StepClock::new()));
    let mut completion = detach_admitted_client(
        &mut server,
        StopPolicy {
            drain_limit: None,
            ..StopPolicy::default()
        },
    );
    let lattice = start_lattice();
    let handle = server.attach(&lattice).unwrap();
    let conn = ClientConnection::new(
        make_rustls_client_config(ca, &[b"h2"]),
        "localhost".try_into().unwrap(),
    )
    .unwrap();
    let mut h2 = H2LoopbackClient::new(StreamOwned::new(conn, client));
    let sid = h2.send_request(Method::Get, "/unary", true);
    assert_eq!(h2.stream.conn.alpn_protocol(), Some(b"h2".as_slice()));
    assert_eq!(
        h2.drain_read_only_until("first response and GOAWAY", |c| {
            c.goaway_seen && c.streams.get(&sid).is_some_and(|s| s.ended)
        }),
        H2DrainOutcome::Matched
    );
    assert_eq!(h2.h2.goaway_received().unwrap().0, sid);
    assert_eq!(h2.streams[&sid].status, Some(200));
    assert_eq!(h2.streams[&sid].body, b"unary:");
    let deadline = Instant::now() + PATIENCE;
    while completion.try_take().is_none() {
        assert!(Instant::now() < deadline, "HTTP/2 detach did not complete");
        thread::yield_now();
    }
    assert!(handle.is_intake_closed());
    lattice.close().wait();
}

#[test]
fn detach_counts_time_before_the_first_drive_against_the_drain_limit() {
    let clock = StepClock::new();
    let (mut server, _client) =
        admitted_client(HttpServerConfig::default(), Clock::stepped(clock.clone()));
    let handle = server.handle().clone();
    let limit = Duration::from_secs(1);
    let mut completion = handle
        .detach(StopPolicy {
            drain_limit: Some(limit),
            ..StopPolicy::default()
        })
        .unwrap();
    clock.advance_by(limit);
    server.drive(NonZeroU64::MAX);
    server.drive(NonZeroU64::MAX);
    assert!(handle.is_intake_closed());
    drive_http_until(
        &mut server,
        "idle client received a fresh drain interval",
        || completion.try_take(),
    );
    assert_eq!(handle.counters().active_tcp_connections(), 0);
}
