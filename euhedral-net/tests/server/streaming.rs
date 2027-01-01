use super::h1_wire::{h1_exchange_fixed, h1_read_exact_body, h1_read_head, h1_read_next_chunk};
#[cfg(feature = "http2")]
use super::h2_wire::H2LoopbackClient;
#[cfg(feature = "http3")]
use super::h3_wire::H3LoopbackClient;
use super::rig::ServerRig;
use super::service::{AsyncDetachedOp, TestService, chain_to_vec, head_path, piece_from_vec};
#[cfg(feature = "http3")]
use super::support::udp_config;
use super::support::{
    PATIENCE, SignalFrame, loopback_ephemeral, read_eintr, recv_patience, start_lattice,
    tcp_config, write_all_eintr,
};
#[cfg(feature = "http3")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "http3")]
use super::tls::make_quic_tls_server_config;
use euhedral_core::frames::{FrameError, FrameHeader};
use euhedral_graph::clock::Clock;
use euhedral_io::{AsyncIo, AsyncIoOptions};
#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
use euhedral_net::conn_info::ConnInfoHandle;
#[cfg(feature = "http2")]
use euhedral_net::error::RefuseReason;
use euhedral_net::error::{ErrorReply, ErrorReplyContext, ErrorReplyFormatter, ServerErrorOrigin};
#[cfg(feature = "http2")]
use euhedral_net::frame::ServerStreamSender;
use euhedral_net::frame::{
    CommunicationMethod, DetachedResponder, HttpService, RouteDecision, ServerInbound,
    ServerResponder,
};
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::message::Method;
use euhedral_net::message::{HeaderList, RequestHead, ResponseHead};
use euhedral_net::piece::{Piece, PieceChain};
#[cfg(feature = "http2")]
use euhedral_net::proto::h2::{H2Config, H2Conn, H2Role};
#[cfg(feature = "http3")]
use euhedral_net::proto::h3::frame::H3ErrorCode;
#[cfg(feature = "http2")]
use euhedral_net::server::HttpServerConfig;
use euhedral_net::server::{
    EuhedralHttpServer, HttpServerLiveDetach, ManualHttpServer, StopPolicy,
};
#[cfg(feature = "http2")]
use std::collections::HashMap;
#[cfg(feature = "http2")]
use std::io::{Read, Write};
use std::net::{Shutdown, TcpStream};
#[cfg(feature = "http2")]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(feature = "http2")]
#[test]
fn h2_bidi_early_response_and_server_reset_drain_cleanly() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    // 1. Server resets a Bidi stream BEFORE client sends END_STREAM.
    let s_reset = client.send_request(Method::Post, "/bidi-reset", false);
    client.drive_until("h2 bidi-reset receives StreamReset", |c| {
        c.streams.get(&s_reset).is_some_and(|s| s.reset)
    });

    // 2. Server completes response on a Bidi stream BEFORE client sends END_STREAM.
    let s_early = client.send_request(Method::Post, "/bidi-early-done", false);
    client.drive_until("h2 bidi-early-done response finishes", |c| {
        c.streams
            .get(&s_early)
            .is_some_and(|s| s.ended && s.body == b"early-ok")
    });
    // Client now sends trailing END_STREAM on its half; server must remove the stream cleanly.
    client
        .h2
        .send_data(s_early, PieceChain::empty(), true)
        .unwrap();
    client.flush_out();

    // Graceful stop must drain immediately without hitting the 10s drain_limit.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    drop(client);

    recv_patience(
        &stopped_rx,
        "h2 graceful stop after bidi reset + early done",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_bidi_early_response_and_server_reset_drain_cleanly() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x71; 32], [0x72; 32], b"EuhedralTestCA-Bidi");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    // 1. Server resets a Bidi stream BEFORE client sends FIN.
    let s_reset = client.send_request(Method::Post, "/bidi-reset", false);
    client.drive_until("h3 bidi-reset receives StreamReset", |c| {
        c.streams.get(&s_reset).is_some_and(|s| s.reset)
    });

    // 2. Server completes response on a Bidi stream BEFORE client sends FIN.
    let s_early = client.send_request(Method::Post, "/bidi-early-done", false);
    client.drive_until("h3 bidi-early-done response finishes", |c| {
        c.streams
            .get(&s_early)
            .is_some_and(|s| s.ended && s.body == b"early-ok")
    });
    // Client closes its send half after server already completed response.
    client.send_data(s_early, b"", true);

    // Confirm server processed client FIN by completing one tiny unary request, then call
    // graceful stop: because neither Bidi stream leaked in QuicState.streams, stop completes
    // immediately without waiting for the 10s drain_limit!
    let s_sync = client.send_request(Method::Post, "/unary", false);
    client.send_data(s_sync, b"sync", true);
    client.drive_until("h3 sync unary completes", |c| {
        c.streams.get(&s_sync).is_some_and(|s| s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    drop(client);

    recv_patience(
        &stopped_rx,
        "h3 graceful stop after bidi reset + early done",
    );
    rig.teardown_after_stopped();
}

#[test]
fn h1_respond_on_server_stream_and_bidi_preserves_keep_alive_and_drains_cleanly() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();

    // 1. Unary 200 reply via responder.respond() on a ServerStream route.
    let (head1, body1) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /server-stream-unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nping",
    );
    assert_eq!(head1.status, 200);
    assert_eq!(body1, b"ss-unary:ping");

    // 2. Early 422 unary error via responder.respond() on a ServerStream route (same connection).
    let (head2, body2) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /server-stream-reject HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\nbad",
    );
    assert_eq!(head2.status, 422);
    assert_eq!(body2, b"ss-bad-body");

    // 3. Unary 200 reply via responder.respond() on a Bidi route (same keep-alive connection).
    let (head3, body3) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /bidi-unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nbidi",
    );
    assert_eq!(head3.status, 200);
    assert_eq!(body3, b"bidi-unary:bidi");

    // 4. Subsequent keep-alive request on the same connection proves h1_active_gen cleared cleanly.
    let (head4, body4) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 5\r\n\r\nafter",
    );
    assert_eq!(head4.status, 200);
    assert_eq!(body4, b"unary:after");

    // 5. Graceful drain settles while tcp remains connected with drain_limit: None.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(
        &stopped_rx,
        "h1 graceful stop after ServerStream/Bidi respond",
    );
    drop(tcp);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2_respond_on_server_stream_and_bidi_delivers_end_stream_and_drains() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    // 1. ServerStream route calling responder.respond(200, ...).
    let s1 = client.send_request(Method::Post, "/server-stream-unary", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"h2")), true)
        .unwrap();
    client.drive_until("h2 ServerStream unary respond END_STREAM", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"ss-unary:h2");

    // 2. ServerStream route calling responder.respond(422, ...).
    let s2 = client.send_request(Method::Post, "/server-stream-reject", true);
    client.drive_until("h2 ServerStream 422 respond END_STREAM", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s2].status, Some(422));
    assert_eq!(client.streams[&s2].body, b"ss-bad-body");

    // 3. Bidi route calling responder.respond() both after multi-frame END_STREAM and early before END_STREAM.
    let s3 = client.send_request(Method::Post, "/bidi-unary", false);
    client
        .h2
        .send_data(s3, PieceChain::single(Piece::from_static(b"fu")), false)
        .unwrap();
    client.flush_out();
    client
        .h2
        .send_data(s3, PieceChain::single(Piece::from_static(b"ll")), true)
        .unwrap();
    client.drive_until("h2 Bidi unary respond END_STREAM", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.streams[&s3].body, b"bidi-unary:full");

    let s4 = client.send_request(Method::Post, "/bidi-unary-early", false);
    client.drive_until("h2 Bidi early unary respond END_STREAM", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(client.streams[&s4].body, b"bidi-early-unary");
    client.h2.send_data(s4, PieceChain::empty(), true).unwrap();
    client.flush_out();

    let s_sync = client.queue_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(s_sync, PieceChain::single(Piece::from_static(b"ok")), true)
        .unwrap();
    client.flush_out();
    client.drive_until("h2 sync unary", |c| {
        c.streams.get(&s_sync).is_some_and(|s| s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h2 graceful stop after ServerStream/Bidi respond",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_respond_on_server_stream_and_bidi_delivers_fin_and_drains() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x91; 32], [0x92; 32], b"EuhedralTestCA-RespondH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let s1 = client.send_request(Method::Post, "/server-stream-unary", false);
    client.send_data(s1, b"h3", true);
    client.drive_until("h3 ServerStream unary respond FIN", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"ss-unary:h3");

    let s2 = client.send_request(Method::Post, "/server-stream-reject", true);
    client.drive_until("h3 ServerStream 422 respond FIN", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s2].status, Some(422));
    assert_eq!(client.streams[&s2].body, b"ss-bad-body");

    let s3 = client.send_request(Method::Post, "/bidi-unary", false);
    client.send_data(s3, b"full", true);
    client.drive_until("h3 Bidi unary respond FIN", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.streams[&s3].body, b"bidi-unary:full");

    let s4 = client.send_request(Method::Post, "/bidi-unary-early", false);
    client.drive_until("h3 Bidi early unary respond FIN", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(client.streams[&s4].body, b"bidi-early-unary");
    client.send_data(s4, b"", true);

    let s_sync = client.send_request(Method::Post, "/unary", false);
    client.send_data(s_sync, b"ok", true);
    client.drive_until("h3 sync unary", |c| {
        c.streams.get(&s_sync).is_some_and(|s| s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop after ServerStream/Bidi respond",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[test]
fn h1_detached_responder_async_lattice_completion_read_limit_and_unanswered_drop() {
    let service = TestService::new();
    let detached_rx = service.set_detached_gate();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = Some(Duration::ZERO);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service.clone());

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();

    // 1. Async respond, open_stream, and send_error executed on downstream lattice frames.
    let (h1, b1) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /async-unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nwork",
    );
    assert_eq!(h1.status, 200);
    assert_eq!(b1, b"async-unary:work");

    write_all_eintr(
        &mut tcp,
        b"GET /async-server-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();
    let hs = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(hs.status, 200);
    let mut streamed = Vec::new();
    while let (Some(chunk), _) = h1_read_next_chunk(&mut tcp, &mut buf) {
        streamed.extend_from_slice(&chunk);
    }
    assert_eq!(streamed, b"async-c1:async-c2");

    let (he, be) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"GET /async-error HTTP/1.1\r\nHost: localhost\r\n\r\n",
    );
    assert_eq!(he.status, 503);
    assert_eq!(be, b"async-503");

    // 2. With body_read_limit = Duration::ZERO, once request_ended == true the server disarms
    //    body_read_limit; completing a barrier request on a second connection proves the pending
    //    post-request recv never aborts the active response.
    write_all_eintr(
        &mut tcp,
        b"POST /gated-detached HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nslow",
    )
    .unwrap();
    let detached = recv_patience(&detached_rx, "h1 gated DetachedResponder");
    {
        let mut barrier = TcpStream::connect(rig.tcp_addr()).unwrap();
        barrier.set_nodelay(true).unwrap();
        barrier.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut bbuf = Vec::new();
        let (bh, bb) = h1_exchange_fixed(
            &mut barrier,
            &mut bbuf,
            b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nok",
        );
        assert_eq!(bh.status, 200);
        assert_eq!(bb, b"unary:ok");
    }
    assert!(
        !detached.is_canceled(),
        "complete request must not time out on body_read_limit while computing response"
    );
    service.schedule_async_detached(
        0x1543,
        detached,
        AsyncDetachedOp::Respond {
            status: 200,
            body: b"delayed-ok".to_vec(),
        },
    );
    let hd = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(hd.status, 200);
    let cl: usize = hd
        .headers
        .iter()
        .find(|(k, _)| k == "content-length")
        .unwrap()
        .1
        .parse()
        .unwrap();
    let bd = h1_read_exact_body(&mut tcp, &mut buf, cl);
    assert_eq!(bd, b"delayed-ok");

    // Stalled mid-body client (!request_ended) still hits body_read_limit and aborts.
    {
        let mut stalled = TcpStream::connect(rig.tcp_addr()).unwrap();
        stalled.set_nodelay(true).unwrap();
        stalled.set_read_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(
            &mut stalled,
            b"POST /client-stream HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhalf!\r\n",
        )
        .unwrap();
        let mut tmp = [0u8; 64];
        let res = read_eintr(&mut stalled, &mut tmp);
        assert!(
            matches!(res, Ok(0) | Err(_)),
            "stalled mid-body HTTP/1.1 connection must abort on body_read_limit, got {res:?}"
        );
    }

    // 3. Dropping an unanswered DetachedResponder emits 500 across all 4 CommunicationMethods.
    for req in [
        b"GET /async-drop-unary HTTP/1.1\r\nHost: localhost\r\n\r\n".as_slice(),
        b"GET /async-drop-ss HTTP/1.1\r\nHost: localhost\r\n\r\n".as_slice(),
        b"POST /async-drop-cs HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\ncs"
            .as_slice(),
        b"POST /async-drop-bidi HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nbd"
            .as_slice(),
    ] {
        let mut s = TcpStream::connect(rig.tcp_addr()).unwrap();
        s.set_nodelay(true).unwrap();
        s.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut sbuf = Vec::new();
        let (head, _) = h1_exchange_fixed(&mut s, &mut sbuf, req);
        assert_eq!(head.status, 500);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(
        &stopped_rx,
        "h1 graceful stop after detached responder tests",
    );
    drop(tcp);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2_detached_responder_async_lattice_completion_read_limit_and_unanswered_drop() {
    let service = TestService::new();
    let detached_rx = service.set_detached_gate();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = Some(Duration::ZERO);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    // 1. Async respond, open_stream, and send_error on downstream lattice frames.
    //    Queue unary request + data into one single write so request_ended == true on arrival.
    let s1 = client.queue_request(Method::Post, "/async-unary", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"h2")), true)
        .unwrap();
    client.flush_out();
    let s2 = client.send_request(Method::Get, "/async-server-stream", true);
    let s3 = client.send_request(Method::Get, "/async-error", true);
    client.drive_until("h2 async respond/open_stream/send_error complete", |c| {
        [s1, s2, s3]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"async-unary:h2");
    assert_eq!(client.streams[&s2].status, Some(200));
    assert_eq!(client.streams[&s2].body, b"async-c1:async-c2");
    assert_eq!(client.streams[&s3].status, Some(503));
    assert_eq!(client.streams[&s3].body, b"async-503");

    // 2. With body_read_limit = Duration::ZERO, a complete H2 request (end_stream = true) disarms
    //    body_read_limit while DetachedResponder holds the reply open.
    let s_slow = client.send_request(Method::Get, "/gated-detached", true);
    let detached = recv_patience(&detached_rx, "h2 gated DetachedResponder");
    {
        let btcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        btcp.set_nodelay(true).unwrap();
        btcp.set_read_timeout(Some(PATIENCE)).unwrap();
        btcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut bclient = H2LoopbackClient::new(btcp);
        let sb = bclient.send_request(Method::Get, "/async-error", true);
        bclient.drive_until("h2 barrier request", |c| {
            c.streams.get(&sb).is_some_and(|s| s.ended)
        });
    }
    assert!(
        !detached.is_canceled(),
        "complete H2 request must not time out on body_read_limit while computing response"
    );
    service.schedule_async_detached(
        0x2543,
        detached,
        AsyncDetachedOp::Respond {
            status: 200,
            body: b"h2-delayed-ok".to_vec(),
        },
    );
    client.drive_until("h2 delayed detached response", |c| {
        c.streams.get(&s_slow).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s_slow].status, Some(200));
    assert_eq!(client.streams[&s_slow].body, b"h2-delayed-ok");

    // Stalled mid-body H2 stream (end_stream = false) still hits body_read_limit and aborts.
    {
        let stcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        stcp.set_nodelay(true).unwrap();
        stcp.set_read_timeout(Some(PATIENCE)).unwrap();
        stcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut sclient = H2LoopbackClient::new(stcp);
        let _ = sclient.send_request(Method::Post, "/client-stream", false);
        let mut raw_stream = sclient.stream;
        let deadline = Instant::now() + PATIENCE;
        let mut tmp = [0u8; 256];
        loop {
            assert!(
                Instant::now() < deadline,
                "stalled H2 mid-body connection never closed on body_read_limit"
            );
            match read_eintr(&mut raw_stream, &mut tmp) {
                Ok(0) | Err(_) => break,
                Ok(_) => continue,
            }
        }
    }

    // 3. Dropping an unanswered DetachedResponder emits 500 across all 4 CommunicationMethods,
    //    including open ClientStream and Bidi streams (end_stream = false) on a connection with
    //    body_read_limit = None so only RST_STREAM(NO_ERROR) closes the open protocol streams.
    let mut cfg_open = tcp_config(loopback_ephemeral());
    cfg_open.h2.enable_h2c_prior_knowledge = true;
    cfg_open.h2.max_concurrent_streams = 2;
    cfg_open.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig_open = ServerRig::start(cfg_open, TestService::new());
    let tcp_open = TcpStream::connect(rig_open.tcp_addr()).unwrap();
    tcp_open.set_nodelay(true).unwrap();
    tcp_open.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp_open.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client_open = H2LoopbackClient::new(tcp_open);

    let d1 = client.send_request(Method::Get, "/async-drop-unary", true);
    let d2 = client.send_request(Method::Get, "/async-drop-ss", true);
    let d3 = client.send_request(Method::Post, "/async-drop-cs", true);
    let d4 = client.send_request(Method::Post, "/async-drop-bidi", true);
    client.drive_until("h2 unanswered DetachedResponder 500s", |c| {
        [d1, d2, d3, d4]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [d1, d2, d3, d4] {
        assert_eq!(client.streams[&id].status, Some(500));
    }

    // Open ClientStream and Bidi with end_stream = false (exceeding max_concurrent_streams = 2
    // across responder-dropped 500s AND detached.send_error(422, ...) to prove slots are freed!)
    // and keep client_open connected through stop().
    for _ in 0..2 {
        let o_cs = client_open.send_request(Method::Post, "/async-drop-cs", false);
        let o_bd = client_open.send_request(Method::Post, "/async-drop-bidi", false);
        client_open.drive_until(
            "h2 open end_stream=false /async-drop-cs and /async-drop-bidi 500 + RST_STREAM",
            |c| {
                [o_cs, o_bd].iter().all(|id| {
                    c.streams
                        .get(id)
                        .is_some_and(|s| s.status == Some(500) && s.ended && s.reset)
                })
            },
        );
    }

    let e_cs = client_open.queue_request(Method::Post, "/async-error-cs", false);
    client_open
        .h2
        .send_data(
            e_cs,
            PieceChain::single(Piece::from_static(b"partial-cs")),
            false,
        )
        .unwrap();
    let e_bd = client_open.queue_request(Method::Post, "/async-error-bidi", false);
    client_open
        .h2
        .send_data(
            e_bd,
            PieceChain::single(Piece::from_static(b"partial-bidi")),
            false,
        )
        .unwrap();
    client_open.flush_out();
    client_open.drive_until(
        "h2 open end_stream=false /async-error-cs and /async-error-bidi 422 + RST_STREAM",
        |c| {
            [e_cs, e_bd].iter().all(|id| {
                c.streams
                    .get(id)
                    .is_some_and(|s| s.status == Some(422) && s.ended && s.reset)
            })
        },
    );
    assert_eq!(client_open.streams[&e_cs].body, b"async-cs-422");
    assert_eq!(client_open.streams[&e_bd].body, b"async-bidi-422");

    let (stopped_open_frame, stopped_open_rx) = SignalFrame::pair();
    rig_open.handle.stop(stopped_open_frame);
    client_open.drive_until("h2 open-stream graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_open_rx,
        "h2 graceful stop while client_open remains connected",
    );
    drop(client_open);
    rig_open.teardown_after_stopped();

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h2 graceful stop while client remains connected",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_detached_responder_async_lattice_completion_and_unanswered_drop() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x93; 32], [0x94; 32], b"EuhedralTestCA-DetachedH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let s1 = client.send_request(Method::Post, "/async-unary", false);
    client.send_data(s1, b"h3", true);
    let s2 = client.send_request(Method::Get, "/async-server-stream", true);
    let s3 = client.send_request(Method::Get, "/async-error", true);
    client.drive_until("h3 async respond/open_stream/send_error complete", |c| {
        [s1, s2, s3]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"async-unary:h3");
    assert_eq!(client.streams[&s2].status, Some(200));
    assert_eq!(client.streams[&s2].body, b"async-c1:async-c2");
    assert_eq!(client.streams[&s3].status, Some(503));
    assert_eq!(client.streams[&s3].body, b"async-503");

    let d1 = client.send_request(Method::Get, "/async-drop-unary", true);
    let d2 = client.send_request(Method::Get, "/async-drop-ss", true);
    let d3 = client.send_request(Method::Post, "/async-drop-cs", true);
    let d4 = client.send_request(Method::Post, "/async-drop-bidi", true);
    client.drive_until("h3 unanswered DetachedResponder 500s", |c| {
        [d1, d2, d3, d4]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [d1, d2, d3, d4] {
        assert_eq!(client.streams[&id].status, Some(500));
    }

    // Open ClientStream and Bidi with end_stream = false (no client FIN) and verify both
    // ResponderDropped (500) and detached.send_error(422, ...) deliver FIN + STOP_SENDING
    // (H3_NO_ERROR, raw code 0x0100), plus graceful drain while connected.
    let o_cs = client.send_request(Method::Post, "/async-drop-cs", false);
    client.send_data(o_cs, b"partial-cs", false);
    let o_bd = client.send_request(Method::Post, "/async-drop-bidi", false);
    client.send_data(o_bd, b"partial-bidi", false);
    let e_cs = client.send_request(Method::Post, "/async-error-cs", false);
    client.send_data(e_cs, b"partial-err-cs", false);
    let e_bd = client.send_request(Method::Post, "/async-error-bidi", false);
    client.send_data(e_bd, b"partial-err-bidi", false);
    client.drive_until("h3 open end_stream=false 500 and 422 + STOP_SENDING", |c| {
        [o_cs, o_bd].iter().all(|id| {
            c.streams.get(id).is_some_and(|s| {
                s.status == Some(500)
                    && s.ended
                    && s.send_stopped == Some(H3ErrorCode::NoError as u64)
            })
        }) && [e_cs, e_bd].iter().all(|id| {
            c.streams.get(id).is_some_and(|s| {
                s.status == Some(422)
                    && s.ended
                    && s.send_stopped == Some(H3ErrorCode::NoError as u64)
            })
        })
    });
    assert_eq!(client.streams[&e_cs].body, b"async-cs-422");
    assert_eq!(client.streams[&e_bd].body, b"async-bidi-422");

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop while client remains connected",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[derive(Clone)]
struct PeerEofTestService {
    detached_tx: Arc<Mutex<mpsc::Sender<DetachedResponder>>>,
    stream_tx: Arc<Mutex<mpsc::Sender<DetachedResponder>>>,
}

impl HttpService for PeerEofTestService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        let method = if head.target.as_slice() == b"/stream" {
            CommunicationMethod::ServerStream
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
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::Request { head, .. } = inbound {
            match head.target.as_slice() {
                b"/detached" => {
                    if let Some(d) = responder.take() {
                        let _ = self.detached_tx.lock().unwrap().send(d);
                    }
                }
                b"/stream" => {
                    if let Some(d) = responder.take() {
                        let _ = self.stream_tx.lock().unwrap().send(d);
                    }
                }
                b"/pipe" => {
                    let body = if responder.is_peer_eof() {
                        Piece::from_static(b"eof=true")
                    } else {
                        Piece::from_static(b"eof=false")
                    };
                    let _ = responder.respond(ResponseHead::new(200), PieceChain::single(body));
                }
                _ => {
                    let _ = responder.respond(ResponseHead::new(404), PieceChain::empty());
                }
            }
        }
        Ok(())
    }
}

#[test]
fn h1_peer_eof_notifies_detached_preserves_half_closed_stream_and_fires_on_pipelined() {
    let (detached_tx, detached_rx) = mpsc::channel();
    let (stream_tx, stream_rx) = mpsc::channel();
    let service = PeerEofTestService {
        detached_tx: Arc::new(Mutex::new(detached_tx)),
        stream_tx: Arc::new(Mutex::new(stream_tx)),
    };

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = tcp_config(loopback_ephemeral());
    // Cap pipelining to 1 so sub-test (c) deterministically holds `/pipe` in `rx_leftover` until
    // `/detached` finishes after the client's FIN.
    cfg.max_h1_pipelined_requests = 1;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve PeerEofTestService");
    let addr = handle.tcp_addr().unwrap();

    // (a) DetachedResponder: client shutdown(Write) after request_ended fires on_peer_eof and
    //     sets is_peer_eof() == true WITHOUT canceling is_canceled().
    {
        let mut tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(
            &mut tcp,
            b"GET /detached HTTP/1.1\r\nHost: localhost\r\n\r\n",
        )
        .unwrap();

        let mut detached = recv_patience(&detached_rx, "detached responder (a)");
        assert!(!detached.is_peer_eof());
        assert!(!detached.is_canceled());
        let (eof_frame, eof_rx) = SignalFrame::pair();
        detached
            .on_peer_eof(eof_frame)
            .expect("register on_peer_eof");

        tcp.shutdown(Shutdown::Write).expect("client half-close");
        recv_patience(&eof_rx, "on_peer_eof wakeup on detached responder");
        assert!(detached.is_peer_eof());
        assert!(!detached.is_canceled());

        detached
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"after-eof")),
            )
            .expect("respond after peer EOF");

        let mut buf = Vec::new();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 200);
        let cl: usize = head.header("content-length").unwrap().parse().unwrap();
        assert_eq!(h1_read_exact_body(&mut tcp, &mut buf, cl), b"after-eof");
        let mut eof = [0u8; 8];
        assert_eq!(read_eintr(&mut tcp, &mut eof).unwrap(), 0);
    }

    // (b) Half-closed ServerStream: client half-closes after request, server observes
    //     is_peer_eof() == true on ServerStreamSender and still streams all chunks cleanly.
    {
        let mut tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(&mut tcp, b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n").unwrap();
        tcp.shutdown(Shutdown::Write).expect("client half-close");

        let mut detached = recv_patience(&stream_rx, "stream responder (b)");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open ServerStream");
        let (eof_frame, eof_rx) = SignalFrame::pair();
        sender.on_peer_eof(eof_frame).expect("register on_peer_eof");
        recv_patience(&eof_rx, "on_peer_eof wakeup on ServerStreamSender");
        assert!(sender.is_peer_eof());
        assert!(!sender.is_canceled());

        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"chunk-1|")))
            .expect("chunk 1");
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2|")))
            .expect("chunk 2");
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"chunk-3")))
            .expect("chunk 3");
        sender.complete().expect("complete stream");

        let mut buf = Vec::new();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 200);
        let mut body = Vec::new();
        loop {
            let (chunk, _) = h1_read_next_chunk(&mut tcp, &mut buf);
            match chunk {
                Some(c) => body.extend_from_slice(&c),
                None => break,
            }
        }
        assert_eq!(body, b"chunk-1|chunk-2|chunk-3");
        let mut eof = [0u8; 8];
        assert_eq!(read_eintr(&mut tcp, &mut eof).unwrap(), 0);
    }

    // (c) Pipelined request parsed from rx_leftover after FIN sees is_peer_eof() == true immediately.
    {
        let mut tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(
            &mut tcp,
            b"GET /detached HTTP/1.1\r\nHost: localhost\r\n\r\n\
              GET /pipe HTTP/1.1\r\nHost: localhost\r\n\r\n",
        )
        .unwrap();
        tcp.shutdown(Shutdown::Write).expect("client half-close");

        let mut first = recv_patience(&detached_rx, "first pipelined request");
        let (eof_frame, eof_rx) = SignalFrame::pair();
        first.on_peer_eof(eof_frame).expect("register on_peer_eof");
        recv_patience(&eof_rx, "peer EOF observed before responding to request 1");
        assert!(first.is_peer_eof());
        assert!(!first.is_canceled());

        // Responding to request 1 triggers pump_h1_rx on /pipe while conn.peer_eof is already true.
        first
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"first-ok")),
            )
            .expect("respond request 1");

        let mut buf = Vec::new();
        let head1 = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head1.status, 200);
        let cl1: usize = head1.header("content-length").unwrap().parse().unwrap();
        assert_eq!(h1_read_exact_body(&mut tcp, &mut buf, cl1), b"first-ok");

        let head2 = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head2.status, 200);
        let cl2: usize = head2.header("content-length").unwrap().parse().unwrap();
        assert_eq!(
            h1_read_exact_body(&mut tcp, &mut buf, cl2),
            b"eof=true",
            "pipelined request after FIN must observe is_peer_eof() == true immediately"
        );
        let mut eof = [0u8; 8];
        assert_eq!(read_eintr(&mut tcp, &mut eof).unwrap(), 0);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "peer-eof server stop");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

/// What a stream's state saw, reported when the state is dropped.
#[cfg(feature = "http2")]
#[derive(Debug, PartialEq, Eq)]
struct StateReport {
    name: String,
    opened_first: bool,
    bytes: usize,
    aborted: bool,
    ended: bool,
}

#[cfg(feature = "http2")]
struct Tally {
    name: String,
    opened: bool,
    saw_open_first: Option<bool>,
    bytes: usize,
    aborted: bool,
    ended: bool,
    sender: Option<ServerStreamSender>,
    reports: mpsc::Sender<StateReport>,
}

#[cfg(feature = "http2")]
impl Drop for Tally {
    fn drop(&mut self) {
        let _ = self.reports.send(StateReport {
            name: std::mem::take(&mut self.name),
            opened_first: self.saw_open_first == Some(true),
            bytes: self.bytes,
            aborted: self.aborted,
            ended: self.ended,
        });
    }
}

#[cfg(feature = "http2")]
#[derive(Clone)]
struct StateService {
    reports: Arc<Mutex<mpsc::Sender<StateReport>>>,
}

#[cfg(feature = "http2")]
impl HttpService for StateService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::Bidi,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn open_stream_state(
        &self,
        head: &RequestHead,
    ) -> Option<euhedral_net::stream_state::StreamState> {
        Some(euhedral_net::stream_state::StreamState::new(Tally {
            name: head_path(head).to_owned(),
            opened: false,
            saw_open_first: None,
            bytes: 0,
            aborted: false,
            ended: false,
            sender: None,
            reports: self.reports.lock().unwrap().clone(),
        }))
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let sender = if matches!(inbound, ServerInbound::StreamOpen { .. }) {
            Some(
                responder
                    .open_stream(ResponseHead::new(200))
                    .map_err(|_| FrameError::failed("open_stream refused"))?,
            )
        } else {
            None
        };
        let mut kill = None;
        let mut finish = None;
        responder
            .with_state::<Tally, _>(|tally| {
                let is_open = matches!(inbound, ServerInbound::StreamOpen { .. });
                tally.saw_open_first.get_or_insert(is_open);
                tally.opened |= is_open;
                match inbound {
                    ServerInbound::StreamData { pieces, end_stream } => {
                        tally.bytes += pieces.len_bytes();
                        if *end_stream {
                            tally.ended = true;
                            finish = tally.sender.take();
                        }
                        // Tells the peer its bytes were seen, so its reset or loss cannot overtake them.
                        if (tally.name == "/reset" && tally.bytes >= 4
                            || tally.name == "/lost" && tally.bytes >= 3)
                            && let Some(sender) = &tally.sender
                        {
                            let _ =
                                sender.send_pieces(PieceChain::single(Piece::from_static(b"k")));
                        }
                        if tally.name == "/kill" && tally.bytes >= 2 {
                            kill = tally.sender.as_ref().map(|s| s.cancel_handle());
                        }
                    }
                    ServerInbound::StreamAborted { .. } => tally.aborted = true,
                    _ => {}
                }
                if sender.is_some() {
                    tally.sender = sender;
                }
            })
            .map_err(|_| FrameError::failed("stream state unreachable"))?;
        if let Some(sender) = finish {
            let _ = sender.complete();
        }
        if let Some(cancel) = kill {
            cancel.cancel();
        }
        Ok(())
    }
}

#[cfg(feature = "http2")]
fn send_h2_bytes<S: Read + Write>(
    client: &mut H2LoopbackClient<S>,
    sid: u32,
    len: usize,
    end_stream: bool,
) {
    client
        .h2
        .send_data(
            sid,
            PieceChain::single(Piece::from(vec![7u8; len])),
            end_stream,
        )
        .expect("send h2 data");
    client.flush_out();
}

#[cfg(feature = "http2")]
#[test]
fn stream_state_reaches_only_its_own_frames_and_is_dropped_after_its_last_frame_on_end_reset_cancel_and_loss()
 {
    let (report_tx, report_rx) = mpsc::channel();
    let service = StateService {
        reports: Arc::new(Mutex::new(report_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve state service");
    let addr = handle.tcp_addr().unwrap();
    let connect = || {
        let tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        H2LoopbackClient::new(tcp)
    };
    let mut reports = Vec::new();

    // End: two interleaved streams must each see only their own bytes.
    let mut c = connect();
    let a = c.send_request(Method::Post, "/end-a", false);
    let b = c.send_request(Method::Post, "/end-b", false);
    send_h2_bytes(&mut c, a, 1, false);
    send_h2_bytes(&mut c, b, 5, false);
    send_h2_bytes(&mut c, a, 2, true);
    send_h2_bytes(&mut c, b, 0, true);
    c.drive_until("both streams end", |c| {
        c.streams.get(&a).is_some_and(|s| s.ended) && c.streams.get(&b).is_some_and(|s| s.ended)
    });
    reports.push(recv_patience(&report_rx, "state of the first ended stream"));
    reports.push(recv_patience(
        &report_rx,
        "state of the second ended stream",
    ));
    reports.sort_by(|x, y| x.name.cmp(&y.name));
    assert_eq!(
        reports,
        vec![
            StateReport {
                name: "/end-a".to_owned(),
                opened_first: true,
                bytes: 3,
                aborted: false,
                ended: true,
            },
            StateReport {
                name: "/end-b".to_owned(),
                opened_first: true,
                bytes: 5,
                aborted: false,
                ended: true,
            },
        ]
    );
    reports.clear();

    // Reset: the peer's reset cancels the stream, and the state is dropped once.
    let r = c.send_request(Method::Post, "/reset", false);
    send_h2_bytes(&mut c, r, 4, false);
    c.drive_until("the app has seen the reset stream's bytes", |c| {
        c.streams.get(&r).is_some_and(|s| !s.body.is_empty())
    });
    c.h2.reset_stream(r, euhedral_net::proto::h2::frame::H2ErrorCode::Cancel)
        .expect("reset stream");
    c.flush_out();
    reports.push(recv_patience(&report_rx, "state of the reset stream"));
    assert_eq!(reports[0].name, "/reset");
    assert!(reports[0].opened_first);
    assert_eq!(reports[0].bytes, 4);
    reports.clear();

    // Kill: the application resets the stream from inside a frame.
    let k = c.send_request(Method::Post, "/kill", false);
    send_h2_bytes(&mut c, k, 2, false);
    reports.push(recv_patience(&report_rx, "state of the killed stream"));
    assert_eq!(reports[0].name, "/kill");
    assert!(reports[0].opened_first);
    assert_eq!(reports[0].bytes, 2);
    reports.clear();

    // Connection loss: the whole connection goes away with a stream open.
    let mut lost = connect();
    let l = lost.send_request(Method::Post, "/lost", false);
    send_h2_bytes(&mut lost, l, 3, false);
    lost.drive_until("the app has seen the lost stream's bytes", |c| {
        c.streams.get(&l).is_some_and(|s| !s.body.is_empty())
    });
    drop(c);
    drop(lost);
    reports.push(recv_patience(
        &report_rx,
        "state of the stream on a lost connection",
    ));
    assert_eq!(reports[0].name, "/lost");
    assert!(reports[0].opened_first);
    assert_eq!(reports[0].bytes, 3);

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "state server stop");
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
    assert!(
        report_rx.try_recv().is_err(),
        "a stream's state was reported after the server stopped"
    );
}

/// Hands each stream's connection readout to the test and keeps the stream open.
#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
#[derive(Clone)]
struct InfoService {
    handles: Arc<Mutex<mpsc::Sender<ConnInfoHandle>>>,
}

#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
impl HttpService for InfoService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::Bidi,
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
        if matches!(inbound, ServerInbound::StreamOpen { .. }) {
            let handle = responder
                .conn_info()
                .ok_or(FrameError::failed("no connection info on TCP"))?;
            let _ = self.handles.lock().unwrap().send(handle);
            let _ = responder
                .open_stream(ResponseHead::new(200))
                .map_err(|_| FrameError::failed("open_stream refused"))?;
        }
        Ok(())
    }
}

#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
#[test]
fn server_stream_reads_its_connection_info_on_request() {
    let (handle_tx, handle_rx) = mpsc::channel();
    let service = InfoService {
        handles: Arc::new(Mutex::new(handle_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve info service");
    let tcp = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);
    let sid = client.send_request(Method::Post, "/info", false);
    client.drive_until("info stream is opened by the app", |c| {
        c.streams.get(&sid).is_some_and(|s| s.status == Some(200))
    });
    let info = recv_patience(&handle_rx, "connection info handle");
    assert!(
        info.latest().is_none(),
        "nothing is sampled before a request"
    );
    info.request().expect("server streams are on a connection");
    let deadline = Instant::now() + PATIENCE;
    let sample = loop {
        if let Some(sample) = info.latest() {
            break sample;
        }
        assert!(
            Instant::now() < deadline,
            "the connection never took the requested sample"
        );
        std::thread::yield_now();
    };
    assert_eq!(sample.sequence, 1);
    assert!(sample.min_rtt_us.is_some(), "this kernel reports min_rtt");

    drop(client);
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "info server stop");
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

/// Counts a bidi stream's request bytes; at the target it acknowledges and hands its sender to
/// the test, which then streams the response.
#[cfg(feature = "http2")]
struct UploadCount {
    bytes: usize,
    sender: Option<ServerStreamSender>,
}

#[cfg(feature = "http2")]
#[derive(Clone)]
struct LongBidiService {
    target: usize,
    uploaded: Arc<AtomicUsize>,
    senders: Arc<Mutex<mpsc::Sender<ServerStreamSender>>>,
}

#[cfg(feature = "http2")]
impl HttpService for LongBidiService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::Bidi,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn open_stream_state(
        &self,
        _head: &RequestHead,
    ) -> Option<euhedral_net::stream_state::StreamState> {
        Some(euhedral_net::stream_state::StreamState::new(UploadCount {
            bytes: 0,
            sender: None,
        }))
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let opened = if matches!(inbound, ServerInbound::StreamOpen { .. }) {
            Some(
                responder
                    .open_stream(ResponseHead::new(200))
                    .map_err(|_| FrameError::failed("open_stream refused"))?,
            )
        } else {
            None
        };
        let added = match inbound {
            ServerInbound::StreamData { pieces, .. } => pieces.len_bytes(),
            _ => 0,
        };
        let target = self.target;
        let uploaded = &self.uploaded;
        let reached = responder
            .with_state::<UploadCount, _>(|count| {
                if opened.is_some() {
                    count.sender = opened;
                }
                count.bytes += added;
                if added > 0 {
                    uploaded.store(count.bytes, Ordering::Relaxed);
                }
                if count.bytes >= target {
                    count.sender.take()
                } else {
                    None
                }
            })
            .map_err(|_| FrameError::failed("stream state unreachable"))?;
        if let Some(sender) = reached {
            let _ = sender.send_pieces(PieceChain::single(Piece::from_static(b"!")));
            let _ = self.senders.lock().unwrap().send(sender);
        }
        Ok(())
    }
}

#[cfg(feature = "http2")]
#[test]
fn h2_bidi_stream_carries_more_than_the_default_body_cap_each_way_when_uncapped() {
    const TARGET: usize = 17 * 1024 * 1024;
    const PIECE: usize = 64 * 1024;
    let (sender_tx, sender_rx) = mpsc::channel();
    let uploaded = Arc::new(AtomicUsize::new(0));
    let service = LongBidiService {
        target: TARGET,
        uploaded: Arc::clone(&uploaded),
        senders: Arc::new(Mutex::new(sender_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.h2.max_body_bytes = u64::MAX;
    assert!(
        TARGET as u64 > H2Config::default().max_body_bytes,
        "the test must exceed the default cap"
    );
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve long bidi service");

    let tcp = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let h2_cfg = H2Config {
        max_body_bytes: u64::MAX,
        ..H2Config::default()
    };
    let mut client = H2LoopbackClient {
        stream: tcp,
        h2: H2Conn::new(H2Role::Client, h2_cfg).expect("h2 client"),
        events: Vec::new(),
        streams: HashMap::new(),
        goaway_seen: false,
    };
    client.flush_out();
    let sid = client.send_request(Method::Post, "/long", false);

    // Upload past the default cap; the server acknowledges once it has counted every byte.
    for _ in 0..TARGET / PIECE {
        client
            .h2
            .send_data(
                sid,
                PieceChain::single(Piece::from(vec![1u8; PIECE])),
                false,
            )
            .expect("queue upload");
    }
    client.drive_while_progressing(
        "server counted the whole upload",
        |c| c.streams.get(&sid).is_some_and(|s| !s.body.is_empty()),
        |_| uploaded.load(Ordering::Relaxed),
    );
    assert_eq!(client.streams[&sid].body, b"!");

    // Download past the default cap on the same stream.
    let sender = recv_patience(&sender_rx, "response sender");
    let mut sent = 0;
    let mut pending = PieceChain::single(Piece::from(vec![2u8; PIECE]));
    while sent < TARGET {
        match sender.send_pieces(pending) {
            Ok(()) => {
                sent += PIECE;
                pending = PieceChain::single(Piece::from(vec![2u8; PIECE]));
            }
            Err(refused) => {
                assert_eq!(refused.reason, RefuseReason::QueueFull);
                pending = refused.payload;
                client.pump_once();
            }
        }
    }
    sender.complete().expect("complete response");
    client.drive_while_progressing(
        "whole download arrives",
        |c| c.streams.get(&sid).is_some_and(|s| s.ended),
        |c| c.streams.get(&sid).map_or(0, |s| s.body.len()),
    );
    let stream = &client.streams[&sid];
    assert!(!stream.reset, "the stream must not be reset by a body cap");
    assert_eq!(stream.body.len(), 1 + TARGET);

    drop(client);
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "long bidi server stop");
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

#[derive(Clone)]
struct UnansweredSyncStreamService;

impl HttpService for UnansweredSyncStreamService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        match head_path(head) {
            "/ss-unanswered" => RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/bidi-unanswered" => RouteDecision::Handle {
                method: CommunicationMethod::Bidi,
                ordered: true,
                max_body_bytes: None,
            },
            _ => RouteDecision::EarlyResponse {
                head: ResponseHead::new(404),
                body: PieceChain::empty(),
            },
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        // Intentionally return Ok(()) without responding, opening a stream, or detaching.
        Ok(())
    }
}

struct OriginRecordingFormatter {
    origins: Arc<Mutex<Vec<ServerErrorOrigin>>>,
}

impl ErrorReplyFormatter for OriginRecordingFormatter {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        self.origins.lock().unwrap().push(ctx.origin);
        ErrorReply {
            status: ctx.status,
            headers: HeaderList::new(),
            body: piece_from_vec(format!("{:?}", ctx.origin).into_bytes()),
        }
    }
}

#[test]
fn h1_unanswered_sync_server_stream_and_ordered_bidi_emit_responder_dropped() {
    let origins = Arc::new(Mutex::new(Vec::new()));
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.error_formatter = Arc::new(OriginRecordingFormatter {
        origins: Arc::clone(&origins),
    });
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_custom(cfg, UnansweredSyncStreamService);

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();

    let (head1, body1) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /ss-unanswered HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nhi",
    );
    assert_eq!(head1.status, 500);
    assert_eq!(body1, b"ResponderDropped");

    let (head2, body2) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /bidi-unanswered HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nbidi",
    );
    assert_eq!(head2.status, 500);
    assert_eq!(body2, b"ResponderDropped");

    assert_eq!(
        *origins.lock().unwrap(),
        vec![
            ServerErrorOrigin::ResponderDropped,
            ServerErrorOrigin::ResponderDropped,
        ]
    );

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(&stopped_rx, "h1 graceful stop after unanswered streams");
    drop(tcp);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2_unanswered_sync_server_stream_and_ordered_bidi_emit_responder_dropped() {
    let origins = Arc::new(Mutex::new(Vec::new()));
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.error_formatter = Arc::new(OriginRecordingFormatter {
        origins: Arc::clone(&origins),
    });
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_custom(cfg, UnansweredSyncStreamService);

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    let s1 = client.send_request(Method::Post, "/ss-unanswered", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"hi")), true)
        .unwrap();
    let s2 = client.send_request(Method::Post, "/bidi-unanswered", false);
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"a")), false)
        .unwrap();
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"b")), true)
        .unwrap();
    client.flush_out();

    client.drive_until("h2 unanswered ServerStream and ordered Bidi 500s", |c| {
        [s1, s2]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [s1, s2] {
        assert_eq!(client.streams[&id].status, Some(500));
        assert_eq!(client.streams[&id].body, b"ResponderDropped");
    }
    assert_eq!(
        *origins.lock().unwrap(),
        vec![
            ServerErrorOrigin::ResponderDropped,
            ServerErrorOrigin::ResponderDropped,
        ]
    );

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(&stopped_rx, "h2 graceful stop after unanswered streams");
    drop(client);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_unanswered_sync_server_stream_and_ordered_bidi_emit_responder_dropped() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x97; 32], [0x98; 32], b"EuhedralTestCA-UnansweredSyncH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let origins = Arc::new(Mutex::new(Vec::new()));
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.error_formatter = Arc::new(OriginRecordingFormatter {
        origins: Arc::clone(&origins),
    });
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_custom(cfg, UnansweredSyncStreamService);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let s1 = client.send_request(Method::Post, "/ss-unanswered", false);
    client.send_data(s1, b"hi", true);
    let s2 = client.send_request(Method::Post, "/bidi-unanswered", false);
    client.send_data(s2, b"a", false);
    client.send_data(s2, b"b", true);

    client.drive_until("h3 unanswered ServerStream and ordered Bidi 500s", |c| {
        [s1, s2]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [s1, s2] {
        assert_eq!(client.streams[&id].status, Some(500));
        assert_eq!(client.streams[&id].body, b"ResponderDropped");
    }
    assert_eq!(
        *origins.lock().unwrap(),
        vec![
            ServerErrorOrigin::ResponderDropped,
            ServerErrorOrigin::ResponderDropped,
        ]
    );

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(&stopped_rx, "h3 graceful stop after unanswered streams");
    drop(client);
    rig.teardown_after_stopped();
}

#[derive(Clone)]
struct BidiEcho<T> {
    service: TestService,
    received: mpsc::Sender<(Vec<u8>, T)>,
    current_thread: fn() -> T,
}

impl<T: Clone + Send + 'static> HttpService for BidiEcho<T> {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        self.service.classify(head)
    }

    fn execute_frame(
        &self,
        header: &mut FrameHeader,
        method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::StreamData { pieces, .. } = inbound
            && !pieces.is_empty()
        {
            let _ = self
                .received
                .send((chain_to_vec(pieces), (self.current_thread)()));
        }
        self.service
            .execute_frame(header, method, inbound, responder)
    }
}

fn take_live_driver(pending: &mut HttpServerLiveDetach) -> ManualHttpServer {
    let deadline = Instant::now() + PATIENCE;
    loop {
        if let Some(server) = pending.try_take() {
            return server;
        }
        assert!(!pending.is_failed());
        assert!(
            Instant::now() < deadline,
            "the lattice did not release the live driver"
        );
        std::thread::yield_now();
    }
}

#[test]
fn live_detach_keeps_bidi_messages_in_order_across_manual_drive_and_reattachment() {
    use std::num::NonZeroU64;

    let lattice = start_lattice();
    let before = lattice.registry().upstream_handle_count();
    let (tx, rx) = mpsc::channel();
    let manual = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        BidiEcho {
            service: TestService::new(),
            received: tx,
            current_thread: || thread::current().id(),
        },
    )
    .unwrap();
    let original = manual.handle().clone();
    assert!(original.detach_live().is_err());
    let handle = manual.attach_live(&lattice).unwrap();
    let mut client = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    client.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();
    write_all_eintr(
        &mut client,
        b"POST /bidi HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n",
    )
    .unwrap();
    assert_eq!(h1_read_head(&mut client, &mut buf).status, 200);
    assert_eq!(
        h1_read_next_chunk(&mut client, &mut buf).0.unwrap(),
        b"echo:a"
    );
    let caller = thread::current().id();
    let (first, worker) = recv_patience(&rx, "first lattice echo");
    assert_eq!(first, b"a");
    assert_ne!(worker, caller);

    let mut pending = original.detach_live().unwrap();
    assert!(handle.detach_live().is_err());
    write_all_eintr(&mut client, b"1\r\nb\r\n").unwrap();
    let mut manual = take_live_driver(&mut pending);
    assert!(pending.try_take().is_none());
    assert_eq!(lattice.registry().upstream_handle_count(), before);
    assert!(Arc::ptr_eq(manual.handle().counters(), original.counters()));
    assert_eq!(original.counters().active_tcp_connections(), 1);
    assert!(!original.is_intake_closed());
    assert!(matches!(rx.try_recv(), Err(mpsc::TryRecvError::Empty)));
    let deadline = Instant::now() + PATIENCE;
    loop {
        manual.drive(NonZeroU64::MIN);
        if let Ok(event) = rx.try_recv() {
            assert_eq!(event, (b"b".to_vec(), caller));
            break;
        }
        assert!(
            Instant::now() < deadline,
            "manual drive did not deliver the held byte"
        );
    }

    // The reply is still queued when the next attachment takes over.
    let reattached = manual.attach_live(&lattice).unwrap();
    drop(pending);
    assert_eq!(
        h1_read_next_chunk(&mut client, &mut buf).0.unwrap(),
        b"echo:b"
    );
    drop(original.detach_live().unwrap());
    write_all_eintr(&mut client, b"1\r\nc\r\n0\r\n\r\n").unwrap();
    assert_eq!(
        h1_read_next_chunk(&mut client, &mut buf).0.unwrap(),
        b"echo:c"
    );
    assert!(h1_read_next_chunk(&mut client, &mut buf).0.is_none());
    let (last, worker) = recv_patience(&rx, "resumed lattice echo");
    assert_eq!(last, b"c");
    assert_ne!(worker, caller);
    assert!(matches!(rx.try_recv(), Err(mpsc::TryRecvError::Empty)));

    let interrupted = reattached.detach_live().unwrap();
    let (stopped, done) = SignalFrame::pair();
    handle.stop_now(stopped);
    recv_patience(&done, "shutdown to preempt a pending live detach");
    assert!(interrupted.is_failed());
    assert!(original.detach_live().is_err());
    lattice.close().wait();
}

#[cfg(all(feature = "http2", target_os = "linux"))]
#[test]
fn live_detach_preserves_h2_bidi_and_new_connections_after_worker_exit() {
    use super::h2_wire::H2DrainOutcome;
    use super::support::start_lattice_with_cpu_limit;
    use euhedral_graph::testing::StepClock;
    use std::fs;
    use std::num::NonZeroU64;

    // One worker owns both the outstanding accept and the stream's receive.
    let old = start_lattice_with_cpu_limit(1);
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    let service = TestService::new();
    let aborted = service.set_aborted_gate();
    let (tx, rx) = mpsc::channel();
    let server = EuhedralHttpServer::serve_manual(
        cfg,
        AsyncIoOptions::default(),
        // A canceled accept cannot recover by waiting out the listener backoff.
        Clock::stepped(StepClock::new()),
        BidiEcho {
            service,
            received: tx,
            current_thread: || fs::canonicalize("/proc/thread-self").unwrap(),
        },
    )
    .unwrap();
    let handle = server.attach_live(&old).unwrap();
    let addr = handle.tcp_addr().unwrap();
    let connect = || {
        let tcp = TcpStream::connect(addr).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        H2LoopbackClient::new(tcp)
    };
    let mut client = connect();
    let sid = client.send_request(Method::Post, "/bidi", false);
    let send = |client: &mut H2LoopbackClient<TcpStream>, bytes, end| {
        client
            .h2
            .send_data(sid, PieceChain::single(Piece::from_static(bytes)), end)
            .unwrap();
        client.flush_out();
    };
    send(&mut client, b"a", false);
    // Hold SETTINGS ACK and window updates so they cannot satisfy the next receive.
    assert_eq!(
        client.drain_read_only_until("first echo", |c| {
            c.streams.get(&sid).is_some_and(|s| s.body == b"echo:a")
        }),
        H2DrainOutcome::Matched
    );
    let (first, worker) = recv_patience(&rx, "old lattice echo");
    assert_eq!(first, b"a");
    assert!(worker.try_exists().unwrap());

    let mut manual = take_live_driver(&mut handle.detach_live().unwrap());
    old.close_gracefully(PATIENCE).wait();
    // Closing the lattice requests worker shutdown before Linux finishes task exit.
    let deadline = Instant::now() + PATIENCE;
    while worker.try_exists().unwrap() {
        assert!(Instant::now() < deadline, "old worker did not exit");
        thread::yield_now();
    }

    send(&mut client, b"b", false);
    let deadline = Instant::now() + PATIENCE;
    loop {
        manual.drive(NonZeroU64::MIN);
        if let Ok(notice) = aborted.try_recv() {
            panic!("live HTTP/2 stream aborted after worker exit: {notice:?}");
        }
        if let Ok((bytes, caller)) = rx.try_recv() {
            assert_eq!(bytes, b"b");
            assert_eq!(caller, fs::canonicalize("/proc/thread-self").unwrap());
            break;
        }
        assert!(Instant::now() < deadline, "manual drive did not deliver b");
    }

    let fresh = start_lattice();
    let reattached = manual.attach_live(&fresh).unwrap();
    send(&mut client, b"c", true);
    client.drive_until("last echo on the same HTTP/2 stream", |c| {
        c.streams[&sid].ended
    });
    let reply = &client.streams[&sid];
    assert!(!reply.reset);
    assert_eq!(reply.status, Some(200));
    assert_eq!(reply.body, b"echo:aecho:becho:c");
    assert_eq!(recv_patience(&rx, "fresh lattice echo").0, b"c");

    let mut second = connect();
    let unary = second.send_request(Method::Get, "/unary", true);
    second.drive_until("new connection after live reattachment", |c| {
        c.streams.get(&unary).is_some_and(|s| s.ended)
    });
    let reply = &second.streams[&unary];
    assert!(!reply.reset);
    assert_eq!(reply.status, Some(200));
    assert_eq!(reply.body, b"unary:");

    let (stopped, done) = SignalFrame::pair();
    reattached.stop_now(stopped);
    recv_patience(&done, "reattached server to stop");
    fresh.close().wait();
}

#[test]
fn live_detach_refusal_keeps_shared_io_serving() {
    let rig = ServerRig::start(tcp_config(loopback_ephemeral()), TestService::new());
    assert!(rig.handle.detach_live().is_err());
    let mut client = TcpStream::connect(rig.tcp_addr()).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    let (_, reply) = h1_exchange_fixed(
        &mut client,
        &mut Vec::new(),
        b"GET /unary HTTP/1.1\r\nHost: localhost\r\n\r\n",
    );
    assert_eq!(reply, b"unary:");
    rig.stop_now_and_verify();
}

#[test]
fn live_detach_refusal_preserves_an_ordinary_attachment_after_a_failed_live_attach() {
    let server = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let closed = start_lattice();
    closed.close().wait();
    let (_, server) = server.attach_live(&closed).unwrap_err();
    assert!(server.handle().detach_live().is_err());
    let lattice = start_lattice();
    let handle = server.attach(&lattice).unwrap();
    assert!(handle.detach_live().is_err());
    let mut client = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    let (_, reply) = h1_exchange_fixed(
        &mut client,
        &mut Vec::new(),
        b"GET /unary HTTP/1.1\r\nHost: localhost\r\n\r\n",
    );
    assert_eq!(reply, b"unary:");
    let (stopped, done) = SignalFrame::pair();
    handle.stop_now(stopped);
    recv_patience(
        &done,
        "ordinary attachment to stop after live detach refusal",
    );
    lattice.close().wait();
}
