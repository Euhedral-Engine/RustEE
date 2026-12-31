use super::h1_wire::h1_exchange_fixed;
#[cfg(feature = "http2")]
use super::h2_wire::H2LoopbackClient;
use super::rig::ServerRig;
use super::service::TestService;
use super::support::{
    PATIENCE, SignalFrame, loopback_ephemeral, read_eintr, recv_patience, start_lattice, tcp_config,
};
#[cfg(feature = "http3")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "http3")]
use super::tls::make_quic_tls_server_config;
use euhedral_graph::clock::Clock;
use euhedral_io::{AsyncIo, AsyncIoOptions};
#[cfg(feature = "http2")]
use euhedral_net::message::Method;
#[cfg(feature = "http2")]
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::server::{
    EuhedralHttpServer, HttpServerConfig, HttpServerConfigError, StopPolicy,
};
use std::io;
#[cfg(feature = "http3")]
use std::net::UdpSocket;
use std::net::{IpAddr, Ipv6Addr, SocketAddr, TcpListener, TcpStream};
use std::time::{Duration, Instant};

#[test]
fn tcp_max_connections_burst_never_exceeds_cap() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_connections = 2;
    let rig = ServerRig::start(cfg, service);

    // Hold 2 active connections at the cap.
    let mut held = Vec::new();
    for _ in 0..2 {
        let mut s = TcpStream::connect(rig.tcp_addr()).unwrap();
        s.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        let (head, body) = h1_exchange_fixed(
            &mut s,
            &mut buf,
            b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nhi",
        );
        assert_eq!(head.status, 200);
        assert_eq!(body, b"unary:hi");
        held.push(s);
    }
    assert_eq!(rig.handle.counters().active_tcp_connections(), 2);

    // Burst 6 additional simultaneous connections; every single one must be rejected at the cap
    // and active_tcp_connections must NEVER exceed 2.
    let mut burst = Vec::new();
    for _ in 0..6 {
        let s = TcpStream::connect(rig.tcp_addr()).unwrap();
        s.set_read_timeout(Some(PATIENCE)).unwrap();
        burst.push(s);
        assert!(
            rig.handle.counters().active_tcp_connections() <= 2,
            "active_tcp_connections exceeded cap during burst"
        );
    }
    for mut s in burst {
        let mut tmp = [0u8; 16];
        let res = read_eintr(&mut s, &mut tmp);
        assert!(
            matches!(res, Ok(0) | Err(_)),
            "burst excess connection must be closed, got {res:?}"
        );
        assert!(rig.handle.counters().active_tcp_connections() <= 2);
    }
    assert!(
        rig.handle.counters().rejected_at_cap() >= 6,
        "expected at least 6 rejected_at_cap, got {}",
        rig.handle.counters().rejected_at_cap()
    );

    drop(held);
    let deadline = Instant::now() + PATIENCE;
    while rig.handle.counters().active_tcp_connections() != 0 {
        assert!(
            Instant::now() < deadline,
            "active_tcp_connections never returned to 0 after closing held sockets"
        );
        std::thread::yield_now();
    }

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn partial_startup_udp_bind_failure_leaks_no_tcp_listener_or_ops() {
    // Occupy a loopback UDP port so QUIC bind fails deterministically while TCP bind succeeds.
    let occupied_udp = UdpSocket::bind(loopback_ephemeral()).expect("bind occupied udp");
    let occupied_addr = occupied_udp.local_addr().unwrap();

    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x81; 32], [0x82; 32], b"EuhedralTestCA-Fail");
    let quic_tls = make_quic_tls_server_config(ca, leaf, key);

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");

    let cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        udp_bind: Some(occupied_addr),
        quic_tls: Some(quic_tls),
        ..HttpServerConfig::default()
    };
    let err = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), TestService::new())
        .expect_err("serve must fail when udp_bind is already occupied");
    assert_eq!(err.kind(), io::ErrorKind::AddrInUse);

    // Zero AsyncIo ops may be pending (no leaked TCP accept op or listener).
    assert_eq!(
        io.pending(),
        0,
        "partial startup failure must leave zero pending AsyncIo ops"
    );

    drop(occupied_udp);
    io.complete_gracefully();
    lattice.close().wait();
}

#[test]
fn serve_with_listener_validates_config_serves_h1_h2_ipv6_and_rolls_back_on_error() {
    // 1. Config validation refuses max_stream_tx_bytes == Some(0).
    let zero_tx_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        max_stream_tx_bytes: Some(0),
        ..HttpServerConfig::default()
    };
    assert_eq!(
        zero_tx_cfg.validate(),
        Err(HttpServerConfigError::ZeroMaxStreamTxBytes)
    );

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");

    // 2. serve_with_listener refuses conflicting tcp_bind == Some(_) with InvalidInput.
    let prebound_conflict = TcpListener::bind(loopback_ephemeral()).expect("bind conflict");
    let conflict_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let err = EuhedralHttpServer::serve_with_listener(
        conflict_cfg,
        prebound_conflict,
        &lattice,
        &io,
        Clock::wall(),
        TestService::new(),
    )
    .expect_err("conflicting tcp_bind must be refused");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(
        err.into_inner()
            .and_then(|e| e.downcast::<HttpServerConfigError>().ok())
            .map(|e| *e),
        Some(HttpServerConfigError::ConflictingTcpBind)
    );
    assert_eq!(
        io.pending(),
        0,
        "refused startup must leak zero AsyncIo ops"
    );

    // 3. serve_with_listener refuses ZeroMaxStreamTxBytes cleanly without touching sockets.
    let prebound_zero = TcpListener::bind(loopback_ephemeral()).expect("bind zero");
    let zero_cfg = HttpServerConfig {
        max_stream_tx_bytes: Some(0),
        ..HttpServerConfig::default()
    };
    let err_zero = EuhedralHttpServer::serve_with_listener(
        zero_cfg,
        prebound_zero,
        &lattice,
        &io,
        Clock::wall(),
        TestService::new(),
    )
    .expect_err("ZeroMaxStreamTxBytes must be refused");
    assert_eq!(err_zero.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(io.pending(), 0);

    // 4. Startup failure after adopting pre-bound TCP listener (e.g. UDP bind conflict) leaks 0 ops.
    #[cfg(feature = "http3")]
    {
        let occupied_udp = UdpSocket::bind(loopback_ephemeral()).expect("occupy udp port");
        let occupied_addr = occupied_udp.local_addr().unwrap();
        let (ca, leaf, key) =
            make_test_ca_and_leaf_cert([0xA1; 32], [0xA2; 32], b"EuhedralTestCA-PreboundErr");
        let quic_tls = make_quic_tls_server_config(ca, leaf, key);
        let prebound_ok = TcpListener::bind(loopback_ephemeral()).expect("bind tcp");
        let bad_udp_cfg = HttpServerConfig {
            udp_bind: Some(occupied_addr),
            quic_tls: Some(quic_tls),
            ..HttpServerConfig::default()
        };
        let err_udp = EuhedralHttpServer::serve_with_listener(
            bad_udp_cfg,
            prebound_ok,
            &lattice,
            &io,
            Clock::wall(),
            TestService::new(),
        )
        .expect_err("occupied UDP port must fail startup");
        assert!(
            matches!(
                err_udp.kind(),
                io::ErrorKind::AddrInUse | io::ErrorKind::PermissionDenied
            ),
            "unexpected UDP bind error: {err_udp:?}"
        );
        assert_eq!(
            io.pending(),
            0,
            "UDP bind failure must leak zero AsyncIo ops"
        );
        drop(occupied_udp);
    }

    // 5. Serve HTTP/1.1 and HTTP/2 over a caller-bound IPv4 TcpListener with graceful stop.
    let prebound_v4 = TcpListener::bind(loopback_ephemeral()).expect("bind v4");
    let expected_v4 = prebound_v4.local_addr().expect("v4 local_addr");
    #[cfg_attr(not(feature = "http2"), allow(unused_mut))]
    let mut cfg_v4 = HttpServerConfig {
        stop_policy: StopPolicy {
            drain_limit: None,
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        },
        ..HttpServerConfig::default()
    };
    #[cfg(feature = "http2")]
    {
        cfg_v4.h2.enable_h2c_prior_knowledge = true;
    }
    let handle_v4 = EuhedralHttpServer::serve_with_listener(
        cfg_v4,
        prebound_v4,
        &lattice,
        &io,
        Clock::wall(),
        TestService::new(),
    )
    .expect("serve_with_listener v4");
    assert_eq!(handle_v4.tcp_addr(), Some(expected_v4));

    let mut tcp = TcpStream::connect(expected_v4).expect("connect v4");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();
    let (head, body) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 8\r\nConnection: close\r\n\r\nprebound",
    );
    assert_eq!(head.status, 200);
    assert_eq!(body, b"unary:prebound");
    drop(tcp);

    #[cfg(feature = "http2")]
    {
        let tcp_h2 = TcpStream::connect(expected_v4).expect("connect h2 v4");
        tcp_h2.set_nodelay(true).unwrap();
        tcp_h2.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp_h2.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut h2 = H2LoopbackClient::new(tcp_h2);
        let sid = h2.send_request(Method::Post, "/unary", false);
        h2.h2
            .send_data(
                sid,
                PieceChain::single(Piece::from_static(b"h2-prebound")),
                true,
            )
            .expect("h2 send_data");
        h2.flush_out();
        h2.drive_until("h2 prebound unary reply", |c| {
            c.streams.get(&sid).is_some_and(|s| s.ended)
        });
        assert_eq!(h2.streams[&sid].status, Some(200));
        assert_eq!(h2.streams[&sid].body, b"unary:h2-prebound");
        drop(h2);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle_v4.stop(stopped_frame);
    recv_patience(&stopped_rx, "v4 graceful stop");
    assert_eq!(io.pending(), 0);
    drop(handle_v4);

    // 6. Serve HTTP/1.1 over a caller-bound IPv6 TcpListener if IPv6 loopback is available.
    if let Ok(prebound_v6) = TcpListener::bind(SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 0))
    {
        let expected_v6 = prebound_v6.local_addr().expect("v6 local_addr");
        let cfg_v6 = HttpServerConfig {
            stop_policy: StopPolicy {
                drain_limit: None,
                goaway_rtt_grace: Duration::ZERO,
                stop_linger_limit: Duration::ZERO,
                signal_active_streams: true,
            },
            ..HttpServerConfig::default()
        };
        let handle_v6 = EuhedralHttpServer::serve_with_listener(
            cfg_v6,
            prebound_v6,
            &lattice,
            &io,
            Clock::wall(),
            TestService::new(),
        )
        .expect("serve_with_listener v6");
        assert_eq!(handle_v6.tcp_addr(), Some(expected_v6));

        let mut tcp6 = TcpStream::connect(expected_v6).expect("connect v6");
        tcp6.set_nodelay(true).unwrap();
        tcp6.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp6.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf6 = Vec::new();
        let (head6, body6) = h1_exchange_fixed(
            &mut tcp6,
            &mut buf6,
            b"GET /unary HTTP/1.1\r\nHost: [::1]\r\nConnection: close\r\n\r\n",
        );
        assert_eq!(head6.status, 200);
        assert_eq!(body6, b"unary:");
        drop(tcp6);

        let (stopped_v6, stopped_v6_rx) = SignalFrame::pair();
        handle_v6.stop(stopped_v6);
        recv_patience(&stopped_v6_rx, "v6 graceful stop");
        assert_eq!(io.pending(), 0);
        drop(handle_v6);
    }

    io.complete_gracefully();
    lattice.close().wait();
}

#[test]
fn an_accept_backoff_outside_the_startup_clock_range_refuses_server_startup() {
    let lattice = start_lattice();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let occupied = TcpListener::bind(loopback_ephemeral()).unwrap();
    let config = HttpServerConfig {
        accept_backoff: Duration::MAX,
        tcp_bind: Some(occupied.local_addr().unwrap()),
        ..HttpServerConfig::default()
    };
    let err = EuhedralHttpServer::serve(
        config,
        &lattice,
        &io,
        Clock::stepped(euhedral_graph::testing::StepClock::new()),
        TestService::new(),
    )
    .expect_err("unrepresentable backoff must refuse before binding");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(
        err.get_ref()
            .and_then(|err| err.downcast_ref::<HttpServerConfigError>()),
        Some(&HttpServerConfigError::AcceptBackoffOutOfRange),
    );
    assert_eq!(io.pending(), 0);
    lattice.close().wait();
}
