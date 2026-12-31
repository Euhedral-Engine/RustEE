use super::h1_wire::{h1_read_head, h1_read_next_chunk};
#[cfg(feature = "http2")]
use super::h2_wire::H2LoopbackClient;
#[cfg(feature = "http3")]
use super::h3_wire::H3LoopbackClient;
#[cfg(any(feature = "http2", feature = "http3"))]
use super::rig::ServerRig;
#[cfg(feature = "http2")]
use super::rig::connect_h2c;
#[cfg(any(feature = "http2", feature = "http3"))]
use super::service::TestService;
#[cfg(feature = "http2")]
use super::support::read_until_peer_closed;
#[cfg(feature = "http2")]
use super::support::tcp_config;
#[cfg(feature = "http3")]
use super::support::udp_config;
use super::support::{
    PATIENCE, SignalFrame, loopback_ephemeral, recv_patience, start_lattice, write_all_eintr,
};
#[cfg(feature = "http3")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "http3")]
use super::tls::{make_quic_tls_server_config, make_rustls_client_config};
use euhedral_core::frames::{FrameError, FrameHeader};
use euhedral_graph::clock::Clock;
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_graph::testing::StepClock;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use euhedral_net::error::RefuseReason;
use euhedral_net::frame::{
    CommunicationMethod, DetachedResponder, HttpService, RouteDecision, ServerInbound,
    ServerResponder,
};
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::message::{HeaderName, HeaderValue, KnownHeader, Method, Scheme, Version};
use euhedral_net::message::{RequestHead, ResponseHead};
use euhedral_net::piece::{Piece, PieceChain};
#[cfg(feature = "http2")]
use euhedral_net::proto::h2::frame::H2ErrorCode;
#[cfg(feature = "http2")]
use euhedral_net::proto::h2::{H2Config, H2Conn, H2Role};
#[cfg(feature = "http3")]
use euhedral_net::proto::h3::frame::H3ErrorCode;
#[cfg(feature = "http3")]
use euhedral_net::proto::h3::{H3Config, H3EndpointCore, H3Role};
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::server::StopPolicy;
use euhedral_net::server::{EuhedralHttpServer, HttpServerConfig};
#[cfg(feature = "http3")]
use quinn_proto::crypto::rustls::QuicClientConfig;
#[cfg(feature = "http3")]
use quinn_proto::{ClientConfig as QuinnClientConfig, EndpointConfig, TransportConfig};
#[cfg(any(feature = "http2", feature = "http3"))]
use std::collections::HashMap;
use std::io;
#[cfg(feature = "http2")]
use std::io::Write;
use std::net::TcpStream;
#[cfg(feature = "http3")]
use std::net::UdpSocket;
use std::sync::{Arc, Mutex, mpsc};
#[cfg(any(feature = "http2", feature = "http3"))]
use std::time::Duration;
use std::time::Instant;

#[derive(Clone)]
struct BackpressureStreamService {
    tx: Arc<Mutex<mpsc::Sender<DetachedResponder>>>,
}

impl HttpService for BackpressureStreamService {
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
            let _ = self.tx.lock().unwrap().send(d);
        }
        Ok(())
    }
}

#[test]
fn server_stream_tx_backpressure_h1_h2_and_h3_bound_unsent_and_wake_on_writable() {
    let (stream_tx, stream_rx) = mpsc::channel();
    let service = BackpressureStreamService {
        tx: Arc::new(Mutex::new(stream_tx)),
    };

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");

    const CAP: usize = 8 * 1024;
    #[cfg_attr(not(any(feature = "http2", feature = "http3")), allow(unused_mut))]
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        max_stream_tx_bytes: Some(CAP),
        ..HttpServerConfig::default()
    };
    #[cfg(feature = "http2")]
    {
        cfg.h2.enable_h2c_prior_knowledge = true;
    }
    #[cfg(feature = "http3")]
    let h3_ca = {
        let (ca, leaf, key) =
            make_test_ca_and_leaf_cert([0xB1; 32], [0xB2; 32], b"EuhedralTestCA-H3Backpressure");
        cfg.udp_bind = Some(loopback_ephemeral());
        cfg.quic_tls = Some(make_quic_tls_server_config(ca.clone(), leaf, key));
        ca
    };

    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve BackpressureStreamService");
    let tcp_addr = handle.tcp_addr().unwrap();

    // 1. HTTP/1.1 slow reader: stop reading until kernel TCP buffers + max_stream_tx_bytes fill.
    {
        let mut tcp = TcpStream::connect(tcp_addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(&mut tcp, b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n").unwrap();

        let mut detached = recv_patience(&stream_rx, "h1 backpressure responder");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open h1 stream");
        assert_eq!(sender.max_tx_bytes(), Some(CAP));

        let mut expected_total: usize = 0;
        let mut refused_piece: Option<PieceChain> = None;
        for i in 0u32..4096 {
            let chunk = vec![(i & 0xFF) as u8; 4096];
            match sender.send_pieces(PieceChain::single(Piece::from(chunk))) {
                Ok(()) => {
                    expected_total += 4096;
                    assert!(sender.unsent_bytes() <= CAP);
                }
                Err(refused) => {
                    assert_eq!(refused.reason, RefuseReason::QueueFull);
                    assert_eq!(refused.payload.len_bytes(), 4096);
                    assert!(sender.unsent_bytes() <= CAP);
                    refused_piece = Some(refused.payload);
                    break;
                }
            }
        }
        let refused_piece = refused_piece.expect("stalled H1 reader must trigger QueueFull");
        let (wake_frame, wake_rx) = SignalFrame::pair();
        sender
            .on_writable(4096 + 6, wake_frame)
            .expect("arm h1 on_writable");

        // Resume reading on client socket until on_writable fires.
        let mut buf = Vec::new();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 200);
        let mut received_total: usize = 0;
        let deadline = Instant::now() + PATIENCE;
        loop {
            if wake_rx.try_recv().is_ok() {
                break;
            }
            if received_total >= expected_total {
                recv_patience(&wake_rx, "h1 on_writable after draining client");
                break;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for h1 on_writable"
            );
            let (chunk, _) = h1_read_next_chunk(&mut tcp, &mut buf);
            let data = chunk.expect("stream not completed yet");
            received_total += data.len();
        }

        // Send the previously refused chunk + final marker and complete cleanly.
        sender
            .send_pieces(refused_piece)
            .expect("resend refused chunk after on_writable");
        expected_total += 4096;
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"h1-end")))
            .expect("final chunk");
        expected_total += 6;
        sender.complete().expect("complete h1 stream");

        let mut tail = Vec::new();
        loop {
            let (chunk, _) = h1_read_next_chunk(&mut tcp, &mut buf);
            match chunk {
                Some(data) => {
                    received_total += data.len();
                    tail = data;
                }
                None => break,
            }
        }
        assert_eq!(received_total, expected_total);
        assert!(tail.ends_with(b"h1-end"));
        drop(tcp);
    }

    // 2. HTTP/2 slow reader: tiny initial_stream_window_bytes stalls H2Conn deterministically.
    #[cfg(feature = "http2")]
    {
        let tcp_h2 = TcpStream::connect(tcp_addr).unwrap();
        tcp_h2.set_nodelay(true).unwrap();
        tcp_h2.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp_h2.set_write_timeout(Some(PATIENCE)).unwrap();
        let h2_cfg = H2Config {
            initial_stream_window_bytes: 4096,
            stream_window_update_threshold: 2048,
            ..H2Config::default()
        };
        let mut h2 = H2LoopbackClient {
            stream: tcp_h2,
            h2: H2Conn::new(H2Role::Client, h2_cfg).expect("h2 client"),
            events: Vec::new(),
            streams: HashMap::new(),
            goaway_seen: false,
        };
        h2.flush_out();
        let sid = h2.send_request(Method::Get, "/stream", true);

        let mut detached = recv_patience(&stream_rx, "h2 backpressure responder");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open h2 stream");

        let mut expected_total: usize = 0;
        let mut refused_piece: Option<PieceChain> = None;
        for i in 0u32..512 {
            let chunk = vec![(i & 0xFF) as u8; 2048];
            match sender.send_pieces(PieceChain::single(Piece::from(chunk))) {
                Ok(()) => {
                    expected_total += 2048;
                    assert!(sender.unsent_bytes() <= CAP);
                }
                Err(refused) => {
                    assert_eq!(refused.reason, RefuseReason::QueueFull);
                    assert_eq!(refused.payload.len_bytes(), 2048);
                    assert!(sender.unsent_bytes() <= CAP);
                    refused_piece = Some(refused.payload);
                    break;
                }
            }
        }
        let refused_piece = refused_piece.expect("stalled H2 reader must trigger QueueFull");
        let (wake_frame, wake_rx) = SignalFrame::pair();
        sender
            .on_writable(2048 + 6, wake_frame)
            .expect("arm h2 on_writable");

        let deadline = Instant::now() + PATIENCE;
        loop {
            if wake_rx.try_recv().is_ok() {
                break;
            }
            if h2.streams.get(&sid).map_or(0, |s| s.body.len()) >= expected_total {
                recv_patience(&wake_rx, "h2 on_writable after draining client");
                break;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for h2 on_writable"
            );
            h2.pump_once();
        }

        sender
            .send_pieces(refused_piece)
            .expect("resend refused h2 chunk");
        expected_total += 2048;
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"h2-end")))
            .expect("final h2 chunk");
        expected_total += 6;
        sender.complete().expect("complete h2 stream");

        h2.drive_until("h2 backpressure stream completes", |c| {
            c.streams.get(&sid).is_some_and(|s| s.ended)
        });
        assert_eq!(h2.streams[&sid].body.len(), expected_total);
        assert!(h2.streams[&sid].body.ends_with(b"h2-end"));
        drop(h2);
    }

    // 3. HTTP/3 slow reader: small QUIC stream_receive_window stalls H3Conn deterministically.
    #[cfg(feature = "http3")]
    {
        let udp_addr = handle.udp_addr().unwrap();
        let sock = UdpSocket::bind(loopback_ephemeral()).expect("bind client udp");
        sock.set_read_timeout(Some(Duration::from_millis(50)))
            .expect("udp read timeout");
        let client_tls = make_rustls_client_config(h3_ca, &[b"h3"]);
        let quic_crypto = QuicClientConfig::try_from(client_tls).expect("QuicClientConfig");
        let mut quinn_client = QuinnClientConfig::new(Arc::new(quic_crypto));
        let mut transport = TransportConfig::default();
        transport.max_idle_timeout(Some(Duration::from_secs(30).try_into().unwrap()));
        transport.stream_receive_window(4096u32.into());
        transport.receive_window(8192u32.into());
        quinn_client.transport_config(Arc::new(transport));

        let mut core = H3EndpointCore::new(
            H3Role::Client,
            Arc::new(EndpointConfig::default()),
            None,
            H3Config::default(),
            false,
            None,
        )
        .expect("client H3EndpointCore");
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let c_handle = core
            .connect(
                Instant::now(),
                quinn_client,
                udp_addr,
                "localhost",
                &mut events,
                &mut transmits,
            )
            .expect("h3 connect");
        let mut h3 = H3LoopbackClient {
            sock,
            core,
            handle: c_handle,
            conn_lost: false,
            connected: false,
            goaway_seen: false,
            streams: HashMap::new(),
        };
        h3.flush_transmits(&mut transmits);
        h3.process_events(&mut events);
        h3.drive_until("h3 backpressure connected", |c| c.connected);

        let sid = h3.send_request(Method::Get, "/stream", true);
        let mut detached = recv_patience(&stream_rx, "h3 backpressure responder");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open h3 stream");

        let mut expected_total: usize = 0;
        let mut refused_piece: Option<PieceChain> = None;
        for i in 0u32..512 {
            let chunk = vec![(i & 0xFF) as u8; 2048];
            match sender.send_pieces(PieceChain::single(Piece::from(chunk))) {
                Ok(()) => {
                    expected_total += 2048;
                    assert!(sender.unsent_bytes() <= CAP);
                }
                Err(refused) => {
                    assert_eq!(refused.reason, RefuseReason::QueueFull);
                    assert_eq!(refused.payload.len_bytes(), 2048);
                    assert!(sender.unsent_bytes() <= CAP);
                    refused_piece = Some(refused.payload);
                    break;
                }
            }
        }
        let refused_piece = refused_piece.expect("stalled H3 reader must trigger QueueFull");
        let (wake_frame, wake_rx) = SignalFrame::pair();
        sender
            .on_writable(2048 + 6, wake_frame)
            .expect("arm h3 on_writable");

        let deadline = Instant::now() + PATIENCE;
        loop {
            if wake_rx.try_recv().is_ok() {
                break;
            }
            if h3.streams.get(&sid).map_or(0, |s| s.body.len()) >= expected_total {
                recv_patience(&wake_rx, "h3 on_writable after draining client");
                break;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for h3 on_writable"
            );
            h3.pump_once();
        }

        sender
            .send_pieces(refused_piece)
            .expect("resend refused h3 chunk");
        expected_total += 2048;
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"h3-end")))
            .expect("final h3 chunk");
        expected_total += 6;
        sender.complete().expect("complete h3 stream");

        h3.drive_until("h3 backpressure stream completes", |c| {
            c.streams.get(&sid).is_some_and(|s| s.ended)
        });
        assert_eq!(h3.streams[&sid].body.len(), expected_total);
        assert!(h3.streams[&sid].body.ends_with(b"h3-end"));
        drop(h3);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "backpressure server stop");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

#[cfg(feature = "http2")]
#[test]
fn h2_burst_of_small_sends_is_bounded_only_by_bytes_and_on_writable_wakes_the_sender() {
    let stepped = Clock::stepped(StepClock::new());
    let (stream_tx, stream_rx) = mpsc::channel();
    let service = BackpressureStreamService {
        tx: Arc::new(Mutex::new(stream_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(
        &lattice,
        AsyncIoOptions {
            clock: stepped.clone(),
            positional_io: true,
            ..AsyncIoOptions::default()
        },
    )
    .expect("open AsyncIo");

    const CAP: usize = 8 * 1024;
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        max_stream_tx_bytes: Some(CAP),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, stepped, service)
        .expect("serve burst service");

    let tcp = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    // Match the client H2Conn's local receive window to the CAP-byte raw WINDOW_UPDATE sent below
    // so receiving the full burst in a single read never drops recv_window below zero.
    let h2_cfg = H2Config {
        initial_stream_window_bytes: CAP as u32,
        stream_window_update_threshold: (CAP / 2) as u32,
        ..H2Config::default()
    };
    let mut h2 = H2LoopbackClient {
        stream: tcp,
        h2: H2Conn::new(H2Role::Client, h2_cfg).expect("h2 client"),
        events: Vec::new(),
        streams: HashMap::new(),
        goaway_seen: false,
    };
    h2.flush_out();
    // Shut the peer's stream window to zero before the request, so no body byte leaves until
    // the window is opened below: the server reads this SETTINGS before the request.
    h2.stream
        .write_all(&[0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0])
        .expect("send zero stream window");
    let sid = h2.send_request(Method::Get, "/stream", true);

    let mut detached = recv_patience(&stream_rx, "burst responder");
    let sender = detached
        .open_stream(ResponseHead::new(200))
        .expect("open stream");

    // One-byte sends while no byte can leave: only the byte budget may refuse, never a count, so
    // exactly CAP sends are accepted.
    let mut sent: usize = 0;
    loop {
        match sender.send_pieces(PieceChain::single(Piece::from_static(b"x"))) {
            Ok(()) => sent += 1,
            Err(refused) => {
                assert_eq!(refused.reason, RefuseReason::QueueFull);
                break;
            }
        }
        assert!(sent <= 1 << 20, "byte budget never refused the burst");
    }
    assert_eq!(
        sent, CAP,
        "the burst was refused before the byte budget was full"
    );
    assert_eq!(sender.unsent_bytes(), CAP);

    let (wake_frame, wake_rx) = SignalFrame::pair();
    sender
        .on_writable(1024, wake_frame)
        .expect("arm on_writable");
    // Open the stream window: the connection sends, and the freed bytes wake the sender.
    let mut window_update = vec![0, 0, 4, 8, 0];
    window_update.extend_from_slice(&sid.to_be_bytes());
    window_update.extend_from_slice(&(CAP as u32).to_be_bytes());
    h2.stream
        .write_all(&window_update)
        .expect("open stream window");
    let deadline = Instant::now() + PATIENCE;
    loop {
        if wake_rx.try_recv().is_ok() {
            break;
        }
        if h2.streams.get(&sid).map_or(0, |s| s.body.len()) >= sent {
            recv_patience(&wake_rx, "on_writable after draining client");
            break;
        }
        assert!(Instant::now() < deadline, "on_writable never woke");
        h2.pump_once();
    }
    sender.complete().expect("complete stream");
    h2.drive_until("burst stream completes", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });
    assert_eq!(h2.streams[&sid].body.len(), sent);
    drop(h2);

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "burst server stop");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_early_response_and_413_on_unfinished_uploads_reset_stream_and_drain_cleanly() {
    let clock = Arc::new(StepClock::new());
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.h2.max_concurrent_streams = 2;
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

    let mut client = connect_h2c(&rig);

    // 1. RouteDecision::EarlyResponse (401 "denied") on an unfinished POST stream.
    let s1 = client.send_request(Method::Post, "/expect-reject", false);
    client.drive_until("early 401 response and RST_STREAM(NO_ERROR)", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended && s.reset)
    });
    assert_eq!(client.streams[&s1].status, Some(401));
    assert_eq!(client.streams[&s1].body, b"denied");

    // 2. Content-Length > max_body_bytes (413) on an unfinished POST stream.
    let mut cl_head = RequestHead::new(Method::Post, Piece::from_static(b"/limit-body"))
        .with_version(Version::Http2)
        .with_scheme(Scheme::Http);
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::Host),
        HeaderValue::from_static("localhost").unwrap(),
    );
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::ContentLength),
        HeaderValue::from_static("1024").unwrap(),
    );
    let s3 = client.h2.open_request(&cl_head, false).unwrap();
    client.flush_out();
    client.drive_until(
        "Content-Length 413 response and RST_STREAM(NO_ERROR)",
        |c| c.streams.get(&s3).is_some_and(|s| s.ended && s.reset),
    );
    assert_eq!(client.streams[&s3].status, Some(413));

    // 3. Mid-body DATA exceeding max_body_bytes (16) on an unfinished POST stream. Because
    //    max_concurrent_streams == 2, opening this third stream proves s1 and s3 freed their slots.
    let s5 = client.send_request(Method::Post, "/limit-body", false);
    client
        .h2
        .send_data(
            s5,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
        )
        .unwrap();
    client.flush_out();
    client.drive_until("mid-body 413 response and RST_STREAM(NO_ERROR)", |c| {
        c.streams.get(&s5).is_some_and(|s| s.ended && s.reset)
    });
    assert_eq!(client.streams[&s5].status, Some(413));
    assert_eq!(client.h2.active_stream_count(), 0);

    // Graceful stop with drain_limit: None must complete while the client keeps TCP open (no
    // HalfClosedLocal streams remain to stall h2.is_drained()).
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("graceful GOAWAY after early rejections", |c| c.goaway_seen);
    read_until_peer_closed(&mut client.stream);
    recv_patience(
        &stopped_rx,
        "graceful stop drains cleanly after early rejections",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_early_response_and_413_on_unfinished_uploads_stop_sending_and_drain_cleanly() {
    let clock = Arc::new(StepClock::new());
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xb1; 32], [0xb2; 32], b"EuhedralTestCA-EarlyH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, TestService::new(), Arc::clone(&clock));
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);
    let h3_no_error = H3ErrorCode::NoError as u64;

    // 1. RouteDecision::EarlyResponse (401 "denied") on an unfinished POST stream.
    let s0 = client.send_request(Method::Post, "/expect-reject", false);
    client.drive_until("h3 early 401 and STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s0)
            .is_some_and(|s| s.ended && s.send_stopped == Some(h3_no_error))
    });
    assert_eq!(client.streams[&s0].status, Some(401));
    assert_eq!(client.streams[&s0].body, b"denied");

    // 2. Content-Length > max_body_bytes (413) on an unfinished POST stream.
    let mut cl_head = RequestHead::new(Method::Post, Piece::from_static(b"/limit-body"))
        .with_version(Version::Http3)
        .with_scheme(Scheme::Https);
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::Host),
        HeaderValue::from_static("localhost").unwrap(),
    );
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::ContentLength),
        HeaderValue::from_static("1024").unwrap(),
    );
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    let s4 = client
        .core
        .open_request(
            client.handle,
            Instant::now(),
            &cl_head,
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 Content-Length 413 and STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.ended && s.send_stopped == Some(h3_no_error))
    });
    assert_eq!(client.streams[&s4].status, Some(413));

    // 3. Mid-body DATA exceeding max_body_bytes (16) on an unfinished POST stream.
    let s8 = client.send_request(Method::Post, "/limit-body", false);
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    client
        .core
        .send_data(
            client.handle,
            Instant::now(),
            s8,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 mid-body 413 and STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s8)
            .is_some_and(|s| s.ended && s.send_stopped == Some(h3_no_error))
    });
    assert_eq!(client.streams[&s8].status, Some(413));
    assert_eq!(
        client
            .core
            .h3_conn(client.handle)
            .unwrap()
            .active_stream_count(),
        0
    );

    // Graceful stop with drain_limit: None must complete cleanly.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful GOAWAY and close", |c| c.conn_lost);
    drop(client);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop drains cleanly after early rejections",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_mid_body_limit_after_open_stream_resets_and_drains_cleanly() {
    let clock = Arc::new(StepClock::new());
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.h2.max_concurrent_streams = 1;
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, TestService::new(), Arc::clone(&clock));
    let mut client = connect_h2c(&rig);

    // 1. Bidi stream opens response headers (response_head_sent = true, response_done = false),
    //    then client upload exceeds max_body_bytes (16) -> server resets stream with
    //    ENHANCE_YOUR_CALM instead of leaking it in H2Conn::streams.
    let s1 = client.send_request(Method::Post, "/bidi-limit", false);
    client.drive_until("h2 bidi-limit 200 head", |c| {
        c.streams.get(&s1).is_some_and(|s| s.status == Some(200))
    });
    client
        .h2
        .send_data(
            s1,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
        )
        .unwrap();
    client.flush_out();
    client.drive_until("h2 bidi-limit reset with ENHANCE_YOUR_CALM", |c| {
        c.streams.get(&s1).is_some_and(|s| s.reset)
    });
    assert_eq!(
        client.streams[&s1].reset_raw_code,
        Some(H2ErrorCode::EnhanceYourCalm as u32)
    );
    assert_eq!(client.h2.active_stream_count(), 0);

    // 2. Bidi stream finishes response early (response_done = true), then client upload exceeds
    //    max_body_bytes -> server stops recv with NO_ERROR without attempting a second 413.
    let s3 = client.send_request(Method::Post, "/bidi-limit-done", false);
    client.drive_until("h2 bidi-limit-done finished 200 response", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.streams[&s3].body, b"bidi-early-unary");
    client
        .h2
        .send_data(
            s3,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
        )
        .unwrap();
    client.flush_out();
    client.drive_until("h2 bidi-limit-done RST_STREAM(NO_ERROR)", |c| {
        c.streams.get(&s3).is_some_and(|s| s.reset)
    });
    assert_eq!(
        client.streams[&s3].reset_raw_code,
        Some(H2ErrorCode::NoError as u32)
    );
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.h2.active_stream_count(), 0);

    // 3. With max_concurrent_streams = 1, a follow-up request proves zero slots leaked.
    let s5 = client.send_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(s5, PieceChain::single(Piece::from_static(b"ok")), true)
        .unwrap();
    client.flush_out();
    client.drive_until("h2 follow-up unary succeeds", |c| {
        c.streams.get(&s5).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s5].status, Some(200));
    assert_eq!(client.streams[&s5].body, b"unary:ok");

    // 4. Graceful stop with drain_limit: None must complete cleanly while TCP stays open.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful GOAWAY after bidi over-limit", |c| {
        c.goaway_seen
    });
    read_until_peer_closed(&mut client.stream);
    recv_patience(
        &stopped_rx,
        "h2 graceful stop drains cleanly after bidi mid-body limit",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_mid_body_limit_after_open_stream_resets_and_drains_cleanly() {
    let clock = Arc::new(StepClock::new());
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xc1; 32], [0xc2; 32], b"EuhedralTestCA-BidiLimitH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, TestService::new(), Arc::clone(&clock));
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    // 1. Bidi stream opens response headers (response_head_sent = true, response_done = false),
    //    then client upload exceeds max_body_bytes (16) -> server resets stream with
    //    H3_EXCESSIVE_LOAD instead of leaking it in H3Conn::streams.
    let s0 = client.send_request(Method::Post, "/bidi-limit", false);
    client.drive_until("h3 bidi-limit 200 head", |c| {
        c.streams.get(&s0).is_some_and(|s| s.status == Some(200))
    });
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    client
        .core
        .send_data(
            client.handle,
            Instant::now(),
            s0,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 bidi-limit reset with H3_EXCESSIVE_LOAD", |c| {
        c.streams.get(&s0).is_some_and(|s| s.reset)
    });
    assert_eq!(
        client.streams[&s0].reset_raw_code,
        Some(H3ErrorCode::ExcessiveLoad as u64)
    );
    assert_eq!(
        client
            .core
            .h3_conn(client.handle)
            .unwrap()
            .active_stream_count(),
        0
    );

    // 2. Bidi stream finishes response early (response_done = true), then client upload exceeds
    //    max_body_bytes -> server sends STOP_SENDING(H3_NO_ERROR) without sending a second 413.
    let s4 = client.send_request(Method::Post, "/bidi-limit-done", false);
    client.drive_until("h3 bidi-limit-done finished 200 response", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(client.streams[&s4].body, b"bidi-early-unary");
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    client
        .core
        .send_data(
            client.handle,
            Instant::now(),
            s4,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 bidi-limit-done STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.send_stopped == Some(H3ErrorCode::NoError as u64))
    });
    assert!(!client.streams[&s4].reset);
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(
        client
            .core
            .h3_conn(client.handle)
            .unwrap()
            .active_stream_count(),
        0
    );

    // 3. Graceful stop with drain_limit: None completes cleanly.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful GOAWAY and close", |c| c.conn_lost);
    drop(client);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop drains cleanly after bidi mid-body limit",
    );
    rig.teardown_after_stopped();
}
