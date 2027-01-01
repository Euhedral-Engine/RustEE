use super::h1_wire::{h1_exchange_fixed, h1_read_exact_body, h1_read_head, h1_read_next_chunk};
use super::rig::ServerRig;
#[cfg(feature = "tls")]
use super::service::AsyncDetachedOp;
use super::service::{TestService, piece_from_vec};
use super::support::{
    PATIENCE, SignalFrame, loopback_ephemeral, read_eintr, recv_patience, start_lattice,
    tcp_config, write_all_eintr,
};
#[cfg(feature = "tls")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "tls")]
use super::tls::{connect_tls, make_rustls_client_config, make_tcp_tls_server_config};
use euhedral_core::frames::{FrameError, FrameHeader};
use euhedral_graph::clock::Clock;
#[cfg(feature = "tls")]
use euhedral_graph::testing::StepClock;
use euhedral_io::{AsyncIo, AsyncIoOptions};
#[cfg(feature = "tls")]
use euhedral_net::error::StreamAbortReason;
use euhedral_net::error::{ErrorReply, ErrorReplyContext, ErrorReplyFormatter};
use euhedral_net::frame::{
    CommunicationMethod, DetachedResponder, HttpService, RouteDecision, ServerInbound,
    ServerResponder,
};
use euhedral_net::message::{HeaderList, HeaderName, HeaderValue, RequestHead, ResponseHead};
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::proto::h1::{H1Limits, TrailerPolicy};
use euhedral_net::server::EuhedralHttpServer;
#[cfg(feature = "tls")]
use euhedral_net::server::StopPolicy;
#[cfg(feature = "tls")]
use euhedral_net::tls::{AlpnProtocol, TlsOffloadMode};
use std::io::{Read, Write};
use std::net::{Shutdown, TcpStream};
use std::sync::{Arc, mpsc};
#[cfg(feature = "tls")]
use std::time::Duration;
use std::time::Instant;

struct CustomErrorFormatter;

impl ErrorReplyFormatter for CustomErrorFormatter {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        let mut headers = HeaderList::new();
        headers.push(
            HeaderName::from_bytes(b"x-error-origin").unwrap(),
            HeaderValue::from_bytes(format!("{:?}", ctx.origin).as_bytes()).unwrap(),
        );
        let body = format!("custom-error-{}", ctx.status);
        ErrorReply {
            status: ctx.status,
            headers,
            body: piece_from_vec(body.into_bytes()),
        }
    }
}

struct PanickingErrorFormatter;

impl ErrorReplyFormatter for PanickingErrorFormatter {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        panic!("intentional formatter panic for status {}", ctx.status);
    }
}

fn run_h1_four_shapes_suite<S: Read + Write>(
    mut stream: S,
    service: &TestService,
    expect_alt_svc: Option<&str>,
) {
    let mut buf = Vec::new();

    // 1. SingleResponse + header echo + Alt-Svc verification.
    let (head, body) = h1_exchange_fixed(
        &mut stream,
        &mut buf,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nX-Req: ping\r\nContent-Length: 5\r\n\r\nhello",
    );
    assert_eq!(head.status, 200);
    assert_eq!(head.header("x-method"), Some("unary"));
    assert_eq!(head.header("x-req"), Some("ping"));
    if let Some(expected_alt) = expect_alt_svc {
        assert_eq!(head.header("alt-svc"), Some(expected_alt));
    }
    assert_eq!(body, b"unary:hello");

    // 2. ClientStream with chunked body + trailers (on same keep-alive connection).
    let (head, body) = h1_exchange_fixed(
        &mut stream,
        &mut buf,
        b"POST /client-stream HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n\
          3\r\nfoo\r\n3\r\nbar\r\n0\r\nX-Trailer: tr-ok\r\n\r\n",
    );
    assert_eq!(head.status, 200);
    assert_eq!(body, b"cs:foobar|trailer=tr-ok");

    // 3. ServerStream with synchronization gate proving chunk 1 arrives BEFORE chunk 2 is sent.
    let sender_rx = service.set_server_stream_gate();
    write_all_eintr(
        &mut stream,
        b"GET /server-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .expect("write server-stream req");
    let sender = recv_patience(&sender_rx, "server stream chunk 1 sent + sender");
    let head = h1_read_head(&mut stream, &mut buf);
    assert_eq!(head.status, 200);
    let (chunk1, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(chunk1.as_deref(), Some(b"chunk-1:".as_slice()));

    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")))
        .expect("send chunk 2");
    let mut trailers = HeaderList::new();
    trailers.push(
        HeaderName::from_bytes(b"x-done").unwrap(),
        HeaderValue::from_bytes(b"yes").unwrap(),
    );
    sender.send_trailers(trailers).expect("send trailers");
    let (chunk2, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(chunk2.as_deref(), Some(b"chunk-2:".as_slice()));
    let (end, trailers) = h1_read_next_chunk(&mut stream, &mut buf);
    assert!(end.is_none(), "expected terminating 0-chunk");
    assert!(
        trailers.iter().any(|(k, v)| k == "x-done" && v == "yes"),
        "expected x-done: yes trailer, got {trailers:?}"
    );

    // 4. Bidi full-duplex interleaved streaming over chunked HTTP/1.1.
    write_all_eintr(
        &mut stream,
        b"POST /bidi HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n\
          5\r\nfirst\r\n",
    )
    .expect("write bidi head + chunk 1");
    let head = h1_read_head(&mut stream, &mut buf);
    assert_eq!(head.status, 200);
    let (echo1, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(echo1.as_deref(), Some(b"echo:first".as_slice()));

    write_all_eintr(&mut stream, b"6\r\nsecond\r\n0\r\n\r\n").expect("write bidi chunk 2 + end");
    let (echo2, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(echo2.as_deref(), Some(b"echo:second".as_slice()));
    let (bidi_end, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert!(bidi_end.is_none(), "expected bidi stream end");

    // 5. RouteDecision::AttachSubgraph via StreamSourceHandle.
    let before = service.subgraph_delivered();
    let (head, body) = h1_exchange_fixed(
        &mut stream,
        &mut buf,
        b"POST /subgraph HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\nsub",
    );
    assert_eq!(head.status, 200);
    assert_eq!(body, b"subgraph:sub");
    assert_eq!(service.subgraph_delivered(), before + 1);
}

// ---------------------------------------------------------------------------
// HTTP/1.1 Tests (Plain TCP, Expect: 100-continue, ErrorFormatters, Sharding)
// ---------------------------------------------------------------------------

#[test]
fn h1_plain_four_shapes_and_alt_svc() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h1.trailer_policy = TrailerPolicy::Accept {
        max_bytes: 4096,
        max_headers: 16,
    };
    cfg.alt_svc = Some(HeaderValue::from_bytes(b"h3=\":443\"; ma=86400").unwrap());
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h1 tcp");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    run_h1_four_shapes_suite(tcp, &service, Some("h3=\":443\"; ma=86400"));
    assert!(rig.handle.counters().accepted() >= 1);
    assert!(rig.handle.counters().requests() >= 5);
    rig.stop_now_and_verify();
}

#[test]
fn h1_expect_100_continue_accept_and_early_reject() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h1 = H1Limits {
        max_body_bytes: 32,
        ..H1Limits::default()
    };
    let rig = ServerRig::start(cfg, service);

    // 1. Accept: server sends 100 Continue -> client writes body -> server replies 200 OK.
    {
        let mut tcp = TcpStream::connect(rig.tcp_addr()).expect("connect");
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        write_all_eintr(
            &mut tcp,
            b"POST /expect-accept HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: 4\r\n\r\n",
        )
        .unwrap();
        let interim = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(interim.status, 100, "expected 100 Continue");
        write_all_eintr(&mut tcp, b"body").unwrap();
        let final_head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(final_head.status, 200);
        let cl: usize = final_head
            .header("content-length")
            .unwrap()
            .parse()
            .unwrap();
        let body = h1_read_exact_body(&mut tcp, &mut buf, cl);
        assert_eq!(body, b"accepted:body");
    }

    // 2. Early reject by RouteDecision::EarlyResponse (401 without 100 Continue).
    {
        let mut tcp = TcpStream::connect(rig.tcp_addr()).expect("connect");
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        write_all_eintr(
            &mut tcp,
            b"POST /expect-reject HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: 4\r\n\r\n",
        )
        .unwrap();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 401, "must skip 100 Continue and reply 401");
        let cl: usize = head.header("content-length").unwrap().parse().unwrap();
        let body = h1_read_exact_body(&mut tcp, &mut buf, cl);
        assert_eq!(body, b"denied");
    }

    // 3. Early reject by max_body_bytes limit (413 without 100 Continue).
    {
        let mut tcp = TcpStream::connect(rig.tcp_addr()).expect("connect");
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        write_all_eintr(
            &mut tcp,
            b"POST /limit-body HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: 100\r\n\r\n",
        )
        .unwrap();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 413, "must skip 100 Continue and reply 413");
    }

    rig.stop_now_and_verify();
}

#[test]
fn h1_custom_and_panicking_error_reply_formatters() {
    // 1. Custom formatter produces custom header and body on 413 Payload Too Large.
    {
        let service = TestService::new();
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.error_formatter = Arc::new(CustomErrorFormatter);
        let rig = ServerRig::start(cfg, service);

        let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        let (head, body) = h1_exchange_fixed(
            &mut tcp,
            &mut buf,
            b"POST /limit-body HTTP/1.1\r\nHost: localhost\r\nContent-Length: 64\r\n\r\n",
        );
        assert_eq!(head.status, 413);
        assert!(head.header("x-error-origin").is_some());
        assert_eq!(body, b"custom-error-413");
        assert_eq!(rig.handle.counters().error_format_fallbacks(), 0);
        rig.stop_now_and_verify();
    }

    // 2. Panicking formatter is caught via catch_unwind, emits safe fallback reply, and
    //    increments counters.error_format_fallbacks().
    {
        let service = TestService::new();
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.error_formatter = Arc::new(PanickingErrorFormatter);
        let rig = ServerRig::start(cfg, service);

        let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        let (head, _body) = h1_exchange_fixed(
            &mut tcp,
            &mut buf,
            b"POST /limit-body HTTP/1.1\r\nHost: localhost\r\nContent-Length: 64\r\n\r\n",
        );
        assert_eq!(head.status, 413);
        assert!(
            rig.handle.counters().error_format_fallbacks() >= 1,
            "panicking ErrorReplyFormatter must increment error_format_fallbacks"
        );
        rig.stop_now_and_verify();
    }
}

#[test]
fn h1_max_connections_cap_rejects_excess() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_connections = 1;
    let rig = ServerRig::start(cfg, service);

    let mut c1 = TcpStream::connect(rig.tcp_addr()).unwrap();
    c1.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf1 = Vec::new();
    let (h1, b1) = h1_exchange_fixed(
        &mut c1,
        &mut buf1,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nok",
    );
    assert_eq!(h1.status, 200);
    assert_eq!(b1, b"unary:ok");

    let mut c2 = TcpStream::connect(rig.tcp_addr()).unwrap();
    c2.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut tmp = [0u8; 16];
    let res = read_eintr(&mut c2, &mut tmp);
    assert!(
        matches!(res, Ok(0) | Err(_)),
        "excess connection must be closed/reset, got {res:?}"
    );
    assert!(
        rig.handle.counters().rejected_at_cap() >= 1,
        "rejected_at_cap counter must increment"
    );

    drop(c1);
    drop(c2);
    rig.stop_now_and_verify();
}

// ---------------------------------------------------------------------------
// HTTP/1.1 over TLS (UserspaceOnly + Auto kTLS) & Live reload_tls
// ---------------------------------------------------------------------------

#[cfg(feature = "tls")]
#[test]
fn h1_tls_userspace_and_auto_ktls_four_shapes() {
    for offload in [TlsOffloadMode::UserspaceOnly, TlsOffloadMode::Auto] {
        let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x11; 32], [0x22; 32], b"EuhedralTestCA");
        let server_tls =
            make_tcp_tls_server_config(ca.clone(), leaf, key, vec![AlpnProtocol::Http11], offload);
        let service = TestService::new();
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.h1.trailer_policy = TrailerPolicy::Accept {
            max_bytes: 4096,
            max_headers: 16,
        };
        cfg.tls = Some(server_tls);
        let rig = ServerRig::start(cfg, service.clone());

        let client_cfg = make_rustls_client_config(ca, &[b"http/1.1"]);
        let stream = connect_tls(rig.tcp_addr(), client_cfg).expect("connect h1 tls");
        assert_eq!(stream.conn.alpn_protocol(), Some(b"http/1.1".as_slice()));
        run_h1_four_shapes_suite(stream, &service, None);

        rig.stop_now_and_verify();
    }
}

#[cfg(feature = "tls")]
#[test]
fn live_reload_tls_switches_new_connections_while_keeping_existing_alive() {
    let (ca_a, leaf_a, key_a) =
        make_test_ca_and_leaf_cert([0x31; 32], [0x32; 32], b"EuhedralTestCA-A");
    let (ca_b, leaf_b, key_b) =
        make_test_ca_and_leaf_cert([0x41; 32], [0x42; 32], b"EuhedralTestCA-B");

    let tls_a = make_tcp_tls_server_config(
        ca_a.clone(),
        leaf_a,
        key_a,
        vec![AlpnProtocol::Http11],
        TlsOffloadMode::UserspaceOnly,
    );
    let tls_b = make_tcp_tls_server_config(
        ca_b.clone(),
        leaf_b,
        key_b,
        vec![AlpnProtocol::Http11],
        TlsOffloadMode::UserspaceOnly,
    );

    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.tls = Some(tls_a);
    let rig = ServerRig::start(cfg, service);

    let client_a = make_rustls_client_config(ca_a, &[b"http/1.1"]);
    let client_b = make_rustls_client_config(ca_b, &[b"http/1.1"]);

    // 1. Establish keep-alive connection A verified against CA A and complete request 1.
    let mut conn_a = connect_tls(rig.tcp_addr(), Arc::clone(&client_a)).expect("connect cert A");
    let mut buf_a = Vec::new();
    let (h1, b1) = h1_exchange_fixed(
        &mut conn_a,
        &mut buf_a,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\na1",
    );
    assert_eq!(h1.status, 200);
    assert_eq!(b1, b"unary:a1");

    // 2. Live reload to cert B via ControlInbox (zero locks, zero restart).
    rig.handle.reload_tls(tls_b);

    // 3. New connection B must present cert B (verified against CA B).
    let deadline = Instant::now() + PATIENCE;
    let mut conn_b = loop {
        match connect_tls(rig.tcp_addr(), Arc::clone(&client_b)) {
            Ok(s) => break s,
            Err(_) if Instant::now() < deadline => {
                std::thread::yield_now();
            }
            Err(err) => panic!("new connection never observed reloaded cert B: {err}"),
        }
    };
    let mut buf_b = Vec::new();
    let (hb, bb) = h1_exchange_fixed(
        &mut conn_b,
        &mut buf_b,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nb1",
    );
    assert_eq!(hb.status, 200);
    assert_eq!(bb, b"unary:b1");

    // 4. Confirm new connections trusting only CA A fail verification after reload.
    assert!(
        connect_tls(rig.tcp_addr(), client_a).is_err(),
        "new connection trusting only CA A must fail after reload_tls to CA B"
    );

    // 5. Existing keep-alive connection A MUST still serve request 2 cleanly!
    let (h2, b2) = h1_exchange_fixed(
        &mut conn_a,
        &mut buf_a,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\na2",
    );
    assert_eq!(h2.status, 200);
    assert_eq!(b2, b"unary:a2");

    drop(conn_a);
    drop(conn_b);
    rig.stop_now_and_verify();
}

#[test]
fn h1_client_half_close_after_complete_request_delivers_response_and_cleans_up() {
    let service = TestService::new();
    let cfg = tcp_config(loopback_ephemeral());
    let rig = ServerRig::start(cfg, service);

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    // Send complete HTTP/1.1 request and immediately half-close the client write half.
    write_all_eintr(
        &mut tcp,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 10\r\n\r\nhalf-close",
    )
    .unwrap();
    tcp.shutdown(Shutdown::Write).expect("client half-close");

    let mut buf = Vec::new();
    let head = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(head.status, 200);
    let cl: usize = head.header("content-length").unwrap().parse().unwrap();
    let body = h1_read_exact_body(&mut tcp, &mut buf, cl);
    assert_eq!(body, b"unary:half-close");

    // Server closes cleanly after flushing the response.
    let mut eof_buf = [0u8; 16];
    let n = read_eintr(&mut tcp, &mut eof_buf).expect("read server EOF");
    assert_eq!(n, 0, "expected clean EOF after half-closed H1 response");
    drop(tcp);

    // Wait for server active_tcp_connections to drop back to 0 without leaking.
    let deadline = Instant::now() + PATIENCE;
    while rig.handle.counters().active_tcp_connections() != 0 {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for active_tcp_connections to return to 0 after half-close"
        );
        std::thread::yield_now();
    }

    rig.stop_now_and_verify();
}

#[cfg(feature = "tls")]
#[test]
fn tls_userspace_and_ktls_post_request_disarm_and_rearm_rx_read_limit() {
    for offload in [TlsOffloadMode::UserspaceOnly, TlsOffloadMode::Auto] {
        let (ca, leaf, key) =
            make_test_ca_and_leaf_cert([0x95; 32], [0x96; 32], b"EuhedralTestCA-TlsRearm");
        let server_tls =
            make_tcp_tls_server_config(ca.clone(), leaf, key, vec![AlpnProtocol::Http11], offload);
        let clock = StepClock::new();
        let service = TestService::new();
        let detached_rx = service.set_detached_gate();
        let req2_data_rx = service.set_client_stream_data_gate();
        let aborted_rx = service.set_aborted_gate();
        let body_limit = Duration::from_secs(5);

        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.tls = Some(server_tls);
        cfg.header_read_limit = None;
        cfg.body_read_limit = Some(body_limit);
        cfg.idle_limit = None;
        cfg.stop_policy = StopPolicy {
            drain_limit: None,
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        let rig = ServerRig::start_stepped_io_deadlines(cfg, service.clone(), Arc::clone(&clock));
        let client_cfg = make_rustls_client_config(ca, &[b"http/1.1"]);
        let mut tls_stream = connect_tls(rig.tcp_addr(), client_cfg).expect("connect tls");

        // Pipeline a complete request 1 followed by an incomplete mid-body request 2 in one write:
        // request 1 parks TLS/kTLS recv with limit: None; once request 1's DetachedResponder
        // responds (with no further client write), rx_leftover activates request 2 (!request_ended),
        // canceling limit: None and re-arming body_read_limit on TLS/kTLS.
        write_all_eintr(
            &mut tls_stream,
            b"POST /gated-detached HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\ntls!\
              POST /client-stream HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhalf!\r\n",
        )
        .unwrap();
        let detached = recv_patience(&detached_rx, "tls gated DetachedResponder");
        assert!(!detached.is_canceled());
        clock.advance_by(body_limit + Duration::from_secs(1));
        assert!(
            !detached.is_canceled(),
            "complete request 1 must disarm body_read_limit"
        );
        assert!(aborted_rx.try_recv().is_err());

        service.schedule_async_detached(
            0x3543,
            detached,
            AsyncDetachedOp::Respond {
                status: 200,
                body: b"tls-delayed-ok".to_vec(),
            },
        );
        let mut buf = Vec::new();
        let head = h1_read_head(&mut tls_stream, &mut buf);
        assert_eq!(head.status, 200);
        let bd = h1_read_exact_body(&mut tls_stream, &mut buf, 14);
        assert_eq!(bd, b"tls-delayed-ok");

        // Wait deterministically for rx_leftover to activate request 2 and verify it stays open
        // until the stepped clock crosses body_read_limit.
        let req2_chunk = recv_patience(&req2_data_rx, "pipelined request 2 StreamData");
        assert_eq!(req2_chunk, b"half!");
        assert!(
            aborted_rx.try_recv().is_err(),
            "request 2 must not close before body_read_limit elapses"
        );
        assert_eq!(rig.handle.counters().active_tcp_connections(), 1);

        // Advance the stepped clock past body_read_limit; if the old limit: None recv was still
        // finishing cancellation during the first advance, re-advance until the re-armed recv
        // fires its deadline.
        let deadline = Instant::now() + PATIENCE;
        let notice = loop {
            clock.advance_by(body_limit + Duration::from_secs(1));
            match aborted_rx.recv_timeout(Duration::from_millis(20)) {
                Ok(notice) => break notice,
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    assert!(
                        Instant::now() < deadline,
                        "pipelined stalled TLS/kTLS mid-body request did not time out on re-armed body_read_limit"
                    );
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    panic!("aborted_rx disconnected before body_read_limit fired");
                }
            }
        };
        assert_eq!(notice.reason, StreamAbortReason::TimedOut);
        assert!(notice.canceled);

        let mut tmp = [0u8; 64];
        let res = read_eintr(&mut tls_stream, &mut tmp);
        assert!(
            matches!(res, Ok(0) | Err(_)),
            "pipelined stalled TLS/kTLS mid-body request must close on re-armed body_read_limit, got {res:?}"
        );
        drop(tls_stream);
        rig.stop_now_and_verify();
    }
}

#[test]
fn h1_pipelined_unary_requests_execute_out_of_order_and_reply_in_order() {
    #[derive(Clone)]
    struct PipelineGateService {
        req1_tx: mpsc::Sender<DetachedResponder>,
        req2_done_tx: mpsc::Sender<()>,
    }

    impl HttpService for PipelineGateService {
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
            inbound: &mut ServerInbound,
            responder: &mut ServerResponder,
        ) -> Result<(), FrameError> {
            let ServerInbound::Request { head, .. } = inbound else {
                return Ok(());
            };
            match head.target.as_slice() {
                b"/p1" => {
                    let detached = responder.take().expect("detach /p1");
                    let _ = self.req1_tx.send(detached);
                }
                b"/p2" => {
                    responder
                        .respond(
                            ResponseHead::new(200),
                            PieceChain::single(Piece::from_static(b"resp2")),
                        )
                        .expect("respond /p2 immediately");
                    let _ = self.req2_done_tx.send(());
                }
                _ => {
                    let _ = responder.respond(ResponseHead::new(404), PieceChain::empty());
                }
            }
            Ok(())
        }
    }

    let (req1_tx, req1_rx) = mpsc::channel();
    let (req2_done_tx, req2_done_rx) = mpsc::channel();
    let service = PipelineGateService {
        req1_tx,
        req2_done_tx,
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_h1_pipelined_requests = 4;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve pipelined server");

    let mut tcp =
        TcpStream::connect(handle.tcp_addr().expect("tcp_addr")).expect("connect pipelined tcp");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    // Send both requests back-to-back in one pipelined write.
    write_all_eintr(
        &mut tcp,
        b"GET /p1 HTTP/1.1\r\nHost: localhost\r\n\r\n\
          GET /p2 HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n",
    )
    .expect("write pipelined requests");

    // Deterministic out-of-order gate: /p2 executes and responds BEFORE /p1 replies!
    let mut req1 = recv_patience(&req1_rx, "/p1 detached responder");
    recv_patience(&req2_done_rx, "/p2 responded ahead of /p1");

    // Now release /p1: Sequencer must deliver [resp1, resp2] strictly in arrival order.
    req1.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"resp1")),
    )
    .expect("respond /p1 after /p2");

    let mut buf = Vec::new();
    let h1 = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(h1.status, 200);
    let cl1: usize = h1.header("content-length").unwrap().parse().unwrap();
    let b1 = h1_read_exact_body(&mut tcp, &mut buf, cl1);
    assert_eq!(b1, b"resp1", "first response on wire must be resp1");

    let h2 = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(h2.status, 200);
    assert_eq!(h2.header("connection"), Some("close"));
    let cl2: usize = h2.header("content-length").unwrap().parse().unwrap();
    let b2 = h1_read_exact_body(&mut tcp, &mut buf, cl2);
    assert_eq!(b2, b"resp2", "second response on wire must be resp2");

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "pipelined server stop via StopBarrier");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

#[cfg(feature = "tls")]
#[test]
fn h1_tls_early_response_closes_after_its_body() {
    for offload in [TlsOffloadMode::UserspaceOnly, TlsOffloadMode::Auto] {
        let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x11; 32], [0x22; 32], b"EuhedralTestCA");
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.tls = Some(make_tcp_tls_server_config(
            ca.clone(),
            leaf,
            key,
            vec![AlpnProtocol::Http11],
            offload,
        ));
        let rig = ServerRig::start(cfg, TestService::new());
        let mut stream = connect_tls(
            rig.tcp_addr(),
            make_rustls_client_config(ca, &[b"http/1.1"]),
        )
        .unwrap();
        let (head, body) = h1_exchange_fixed(
            &mut stream,
            &mut Vec::new(),
            b"GET /early-close HTTP/1.1\r\nHost: localhost\r\n\r\n",
        );
        assert_eq!(head.header("connection"), Some("close"));
        assert_eq!(body, b"last");
        rig.stop_now_and_verify();
    }
}
