#[cfg(feature = "http2")]
use super::h2_wire::{H2DrainOutcome, H2LoopbackClient};
#[cfg(feature = "http3")]
use super::h3_wire::H3LoopbackClient;
use super::rig::ServerRig;
#[cfg(feature = "http2")]
use super::rig::connect_h2c;
use super::service::TestService;
#[cfg(feature = "http2")]
use super::support::SignalFrame;
#[cfg(feature = "http2")]
use super::support::read_until_peer_closed;
#[cfg(feature = "http3")]
use super::support::udp_config;
use super::support::{
    PATIENCE, loopback_ephemeral, read_eintr, recv_patience, tcp_config, write_all_eintr,
};
#[cfg(feature = "http3")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "http3")]
use super::tls::make_quic_tls_server_config;
#[cfg(feature = "http2")]
use bytes::Bytes;
#[cfg(feature = "http2")]
use euhedral_net::error::RefuseReason;
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::error::{ProtocolError, StreamAbortReason};
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::frame::ServerStreamSender;
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::message::{Method, ResponseHead};
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::piece::{Piece, PieceChain};
#[cfg(feature = "http2")]
use euhedral_net::proto::h2::frame::H2ErrorCode;
#[cfg(feature = "http3")]
use euhedral_net::proto::h3::frame::H3ErrorCode;
#[cfg(feature = "http2")]
use euhedral_net::server::HttpServerConfig;
use std::net::TcpStream;
#[cfg(feature = "http2")]
use std::sync::mpsc;
use std::time::Instant;

fn wait_active_tcp(rig: &ServerRig, expected: u64, what: &str) {
    let deadline = Instant::now() + PATIENCE;
    while rig.handle.counters().active_tcp_connections() != expected {
        assert!(Instant::now() < deadline, "never happened: {what}");
        std::thread::yield_now();
    }
}

#[cfg(feature = "http2")]
fn open_parked_h2(
    client: &mut H2LoopbackClient<TcpStream>,
    service: &TestService,
) -> (u32, ServerStreamSender) {
    let parked_rx = service.set_parked_gate();
    let sid = client.send_request(Method::Get, "/parked", true);
    (sid, recv_patience(&parked_rx, "parked stream opened"))
}

#[cfg(feature = "http2")]
fn h2c_cap_two_config() -> HttpServerConfig {
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.max_connections = 2;
    cfg
}

#[cfg(feature = "http2")]
#[test]
fn h2c_closing_silent_connections_frees_their_slots_for_a_third_client() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut silent = Vec::new();
    for _ in 0..2 {
        let mut client = connect_h2c(&rig);
        let (_sid, sender) = open_parked_h2(&mut client, &service);
        silent.push((client, sender));
    }
    assert_eq!(rig.handle.counters().active_tcp_connections(), 2);

    for (client, sender) in &mut silent {
        sender.close_connection().expect("close silent connection");
        let outcome =
            client.drain_read_only_until("GOAWAY from the closed connection", |c| c.goaway_seen);
        assert_ne!(
            outcome,
            H2DrainOutcome::PeerEof,
            "closed silent connection sent EOF without GOAWAY"
        );
        if outcome == H2DrainOutcome::Matched {
            read_until_peer_closed(&mut client.stream);
        }
    }
    wait_active_tcp(&rig, 0, "both closed connections give their slots back");

    let mut third = connect_h2c(&rig);
    let sid = third.send_request(Method::Post, "/unary", false);
    third
        .h2
        .send_data(sid, PieceChain::single(Piece::from_static(b"hi")), true)
        .unwrap();
    third.drive_until("third client answered", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });
    assert_eq!(third.streams[&sid].body, b"unary:hi");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_ends_every_other_stream_on_the_connection() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (sid_a, sender_a) = open_parked_h2(&mut client, &service);
    let (sid_b, sender_b) = open_parked_h2(&mut client, &service);
    let (cancel_tx, cancel_rx) = mpsc::channel();
    sender_b
        .cancel_handle()
        .on_cancel(SignalFrame::from_tx(cancel_tx))
        .expect("register cancel callback");

    sender_a.close_connection().expect("close from stream A");

    recv_patience(&cancel_rx, "stream B cancel callback");
    let _ = sid_a;
    let outcome = client.drain_read_only_until("GOAWAY and stream B reset after the close", |c| {
        c.goaway_seen && c.streams.get(&sid_b).is_some_and(|s| s.reset)
    });
    assert_eq!(outcome, H2DrainOutcome::Matched);
    assert!(sender_b.is_canceled());
    assert_eq!(
        sender_b
            .send_pieces(PieceChain::single(Piece::from_static(b"late")))
            .unwrap_err()
            .reason,
        RefuseReason::Canceled
    );
    read_until_peer_closed(&mut client.stream);
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_twice_and_after_the_peer_left_are_harmless() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (_sid, sender) = open_parked_h2(&mut client, &service);
    sender.close_connection().expect("first close");
    sender.close_connection().expect("second close");
    let outcome = client.drain_read_only_until("GOAWAY after the close", |c| c.goaway_seen);
    assert_ne!(
        outcome,
        H2DrainOutcome::PeerEof,
        "closed connection sent EOF without GOAWAY"
    );
    if outcome == H2DrainOutcome::Matched {
        read_until_peer_closed(&mut client.stream);
    }
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");
    sender.close_connection().expect("close after the close");

    let mut leaver = connect_h2c(&rig);
    let (_sid, sender) = open_parked_h2(&mut leaver, &service);
    drop(leaver);
    wait_active_tcp(&rig, 0, "peer's own close gives the slot back");
    sender
        .close_connection()
        .expect("close after the peer left");

    let mut next = connect_h2c(&rig);
    let sid = next.send_request(Method::Post, "/unary", false);
    next.h2
        .send_data(sid, PieceChain::single(Piece::from_static(b"ok")), true)
        .unwrap();
    next.drive_until("new connection untouched by the stale closes", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });
    assert_eq!(next.streams[&sid].body, b"unary:ok");

    rig.stop_now_and_verify();
}

#[test]
fn h1_close_ends_the_connection_without_completing_the_response() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_connections = 1;
    let rig = ServerRig::start(cfg, service.clone());

    let parked_rx = service.set_parked_gate();
    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut tcp, b"GET /parked HTTP/1.1\r\nHost: localhost\r\n\r\n").unwrap();
    let sender = recv_patience(&parked_rx, "h1 parked stream opened");

    sender.close_connection().expect("close h1 connection");
    let mut seen = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        match read_eintr(&mut tcp, &mut buf) {
            Ok(0) | Err(_) => break,
            Ok(n) => seen.extend_from_slice(&buf[..n]),
        }
    }
    assert!(
        seen.starts_with(b"HTTP/1.1 200") && !seen.ends_with(b"0\r\n\r\n"),
        "the opened head arrives and the response is not completed by the close: {seen:?}"
    );
    wait_active_tcp(&rig, 0, "closed h1 connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_bytes_sent_before_a_close_reach_the_peer() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (sid, sender) = open_parked_h2(&mut client, &service);
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"last-words")))
        .expect("send before close");
    sender.close_connection().expect("close after send");

    let outcome = client.drain_read_only_until("body sent before the close and GOAWAY", |c| {
        c.streams.get(&sid).is_some_and(|s| s.body == b"last-words") && c.goaway_seen
    });
    assert_eq!(outcome, H2DrainOutcome::Matched);
    read_until_peer_closed(&mut client.stream);
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_after_the_response_still_closes_the_connection() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let detached_rx = service.set_detached_gate();
    let mut client = connect_h2c(&rig);
    let sid = client.send_request(Method::Get, "/gated-detached", true);
    let mut detached = recv_patience(&detached_rx, "detached responder");
    detached
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"done")),
        )
        .expect("respond");
    client.drive_until("response", |c| c.streams.get(&sid).is_some_and(|s| s.ended));
    assert_eq!(client.streams[&sid].body, b"done");

    detached.close_connection().expect("close after response");
    let outcome = client.drain_read_only_until("GOAWAY after the close", |c| c.goaway_seen);
    assert_eq!(outcome, H2DrainOutcome::Matched);
    read_until_peer_closed(&mut client.stream);
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_cancels_a_client_streaming_sibling_with_local_cancel() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (_sid, sender) = open_parked_h2(&mut client, &service);
    let bidi = client.send_request(Method::Post, "/bidi", false);
    client
        .h2
        .send_data(bidi, PieceChain::single(Piece::from_static(b"one")), false)
        .unwrap();
    client.drive_until("bidi sibling is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    sender.close_connection().expect("close");
    let notice = recv_patience(&aborted_rx, "StreamAborted on the bidi sibling");
    assert_eq!(notice.reason, StreamAbortReason::LocalCancel);
    assert!(notice.canceled);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_stream_reset_delivers_stream_aborted_to_service() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let bidi = client.send_request(Method::Post, "/bidi", false);
    client
        .h2
        .send_data(bidi, PieceChain::single(Piece::from_static(b"one")), false)
        .unwrap();
    client.drive_until("bidi stream is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    client
        .h2
        .reset_stream(bidi, H2ErrorCode::Cancel)
        .expect("send h2 RST_STREAM");
    client.flush_out();

    let notice = recv_patience(&aborted_rx, "StreamAborted on H2 RST_STREAM");
    assert_eq!(
        notice.reason,
        StreamAbortReason::PeerReset(ProtocolError::Canceled)
    );
    assert!(
        notice.canceled,
        "responder must observe is_canceled() == true when handling StreamAborted"
    );

    drop(client);
    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_abort_frees_the_slot_of_a_peer_that_never_reads() {
    let service = TestService::new();
    let mut cfg = h2c_cap_two_config();
    cfg.max_connections = 1;
    cfg.write_limit = None;
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h2c");
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);
    let (_sid, sender) = open_parked_h2(&mut client, &service);
    // More than the peer's initial window, and the peer reads nothing: the graceful close
    // cannot finish writing.
    sender
        .send_pieces(PieceChain::single(Piece::from_bytes(Bytes::from(vec![
            7u8;
            200_000
        ]))))
        .expect("send beyond the peer window");
    sender.close_connection().expect("graceful close");
    sender.abort_connection().expect("abort");
    wait_active_tcp(&rig, 0, "abort frees the slot of a peer that never reads");

    let mut third = connect_h2c(&rig);
    let sid = third.send_request(Method::Post, "/unary", false);
    third
        .h2
        .send_data(sid, PieceChain::single(Piece::from_static(b"hi")), true)
        .unwrap();
    third.drive_until("third client answered", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
fn h3_rig_with_parked_stream(seed: u8) -> (ServerRig, H3LoopbackClient, u64, ServerStreamSender) {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([seed; 32], [seed + 1; 32], b"EuhedralTestCA-Close");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let parked_rx = service.set_parked_gate();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);
    let sid = client.send_request(Method::Get, "/parked", true);
    let sender = recv_patience(&parked_rx, "h3 parked stream opened");
    (rig, client, sid, sender)
}

#[cfg(feature = "http3")]
#[test]
fn h3_close_ends_the_connection_and_keeps_bytes_sent_before_it() {
    let (rig, mut client, sid, sender) = h3_rig_with_parked_stream(0x81);
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"last-words")))
        .expect("send before close");
    sender.close_connection().expect("close");

    client.drive_until("bytes sent before the close", |c| {
        c.streams.get(&sid).is_some_and(|s| s.body == b"last-words")
    });
    client.drive_until("h3 connection closed", |c| c.conn_lost);
    assert!(sender.is_canceled());
    drop(client);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_abort_ends_the_connection() {
    let (rig, mut client, _sid, sender) = h3_rig_with_parked_stream(0x91);
    sender.abort_connection().expect("abort");
    client.drive_until("h3 connection closed", |c| c.conn_lost);
    drop(client);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_close_after_the_response_still_closes_the_connection() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xa1; 32], [0xa2; 32], b"EuhedralTestCA-Close");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let detached_rx = service.set_detached_gate();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);
    let sid = client.send_request(Method::Get, "/gated-detached", true);
    let mut detached = recv_patience(&detached_rx, "h3 detached responder");
    detached
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"done")),
        )
        .expect("respond");
    client.drive_until("response", |c| c.streams.get(&sid).is_some_and(|s| s.ended));
    assert_eq!(client.streams[&sid].body, b"done");

    detached.close_connection().expect("close after response");
    client.drive_until("h3 connection closed", |c| c.conn_lost);
    drop(client);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_stream_reset_delivers_stream_aborted_to_service() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xa5; 32], [0xa6; 32], b"EuhedralTestCA-H3ResetAbort");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service.clone());
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let bidi = client.send_request(Method::Post, "/bidi", false);
    client.send_data(bidi, b"one", false);
    client.drive_until("h3 bidi stream is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    client.reset_stream(bidi, H3ErrorCode::RequestCanceled);

    let notice = recv_patience(&aborted_rx, "StreamAborted on H3 StreamReset");
    assert_eq!(
        notice.reason,
        StreamAbortReason::PeerReset(ProtocolError::Canceled)
    );
    assert!(
        notice.canceled,
        "responder must observe is_canceled() == true when handling StreamAborted"
    );

    drop(client);
    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_connection_close_delivers_stream_aborted_to_service() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xa7; 32], [0xa8; 32], b"EuhedralTestCA-H3CloseAbort");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service.clone());
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let bidi = client.send_request(Method::Post, "/bidi", false);
    client.send_data(bidi, b"one", false);
    client.drive_until("h3 bidi stream is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    client.close_connection(H3ErrorCode::NoError);

    let notice = recv_patience(&aborted_rx, "StreamAborted on H3 peer connection close");
    assert_eq!(notice.reason, StreamAbortReason::PeerClosed);
    assert!(
        notice.canceled,
        "responder must observe is_canceled() == true when handling StreamAborted"
    );

    drop(client);
    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_flushes_a_completed_response_across_window_updates() {
    for explicit_command in [false, true] {
        let service = TestService::new();
        let detached_rx = service.set_detached_gate();
        let rig = ServerRig::start(h2c_cap_two_config(), service);
        let mut client = connect_h2c(&rig);
        let sid = client.send_request(Method::Get, "/gated-detached", true);
        let mut responder = recv_patience(&detached_rx, "h2 responder");
        let head = ResponseHead::new(200);
        let body = vec![7u8; 70_000];
        responder
            .respond(
                if explicit_command {
                    head
                } else {
                    head.with_connection_close()
                },
                PieceChain::single(Piece::from(body.clone())),
            )
            .unwrap();
        if explicit_command {
            responder.close_connection().unwrap();
        }
        // Consume the initial stream window without sending credit. One update releases the tail.
        assert_eq!(
            client.drain_read_only_until("initial window", |c| c
                .streams
                .get(&sid)
                .is_some_and(|s| s.body.len() == 65_535)),
            H2DrainOutcome::Matched
        );
        client.flush_out();
        assert_eq!(
            client.drain_read_only_until("end of response and GOAWAY", |c| c.goaway_seen
                && c.streams[&sid].ended),
            H2DrainOutcome::Matched
        );
        assert!(!client.streams[&sid].reset);
        assert_eq!(client.streams[&sid].body, body);
        read_until_peer_closed(&mut client.stream);
        rig.stop_now_and_verify();
    }
}

#[cfg(feature = "http3")]
#[test]
fn h3_close_delivers_complete_responses_before_quic_shutdown() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x61; 32], [0x62; 32], b"EuhedralTestCA-Close");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service.clone());
    for target in ["/early-close", "/head-close", "/command-close"] {
        let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca.clone());
        let (sid, body) = if target == "/early-close" {
            (
                client.send_request(Method::Get, target, true),
                b"last".to_vec(),
            )
        } else {
            let detached_rx = service.set_detached_gate();
            let sid = client.send_request(Method::Get, "/gated-detached", true);
            let mut responder = recv_patience(&detached_rx, "h3 responder");
            let body = vec![9u8; 256 * 1024];
            let head = ResponseHead::new(200);
            responder
                .respond(
                    if target == "/head-close" {
                        head.with_connection_close()
                    } else {
                        head
                    },
                    PieceChain::single(Piece::from(body.clone())),
                )
                .unwrap();
            if target == "/command-close" {
                responder.close_connection().unwrap();
            }
            (sid, body)
        };
        client.drive_until("QUIC close after response", |c| c.conn_lost);
        let response = &client.streams[&sid];
        assert!(response.ended && !response.reset);
        assert_eq!(response.body.len(), body.len());
        assert_eq!(response.body, body);
    }
    rig.stop_now_and_verify();
}
