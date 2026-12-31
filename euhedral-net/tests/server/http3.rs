use super::h3_wire::H3LoopbackClient;
use super::rig::ServerRig;
use super::service::TestService;
use super::support::{SignalFrame, loopback_ephemeral, recv_patience, udp_config};
use super::test_certs::make_test_ca_and_leaf_cert;
use super::tls::make_quic_tls_server_config;
use euhedral_net::message::{HeaderList, HeaderName, HeaderValue, Method};
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::server::StopPolicy;
use std::time::Duration;

#[cfg(feature = "http3")]
#[test]
fn h3_loopback_four_shapes_and_goaway_graceful_drain() {
    let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x61; 32], [0x62; 32], b"EuhedralTestCA-H3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service.clone());
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    // 1. SingleResponse.
    let s1 = client.send_request(Method::Post, "/unary", false);
    client.send_data(s1, b"h3-hello", true);
    client.drive_until("h3 unary complete", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    let st1 = client.streams.remove(&s1).unwrap();
    assert_eq!(st1.status, Some(200));
    assert_eq!(st1.body, b"unary:h3-hello");

    // 2. ClientStream + trailers.
    let s2 = client.send_request(Method::Post, "/client-stream", false);
    client.send_data(s2, b"xy", false);
    client.send_data(s2, b"zw", false);
    let mut req_tr = HeaderList::new();
    req_tr.push(
        HeaderName::from_bytes(b"x-trailer").unwrap(),
        HeaderValue::from_bytes(b"h3-tr").unwrap(),
    );
    client.send_trailers(s2, &req_tr);
    client.drive_until("h3 client-stream complete", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    let st2 = client.streams.remove(&s2).unwrap();
    assert_eq!(st2.status, Some(200));
    assert_eq!(st2.body, b"cs:xyzw|trailer=h3-tr");

    // 3. ServerStream with gate proving incremental arrival before completion.
    let sender_rx = service.set_server_stream_gate();
    let s3 = client.send_request(Method::Get, "/server-stream", true);
    let sender = recv_patience(&sender_rx, "h3 server-stream chunk 1 sent + sender");
    client.drive_until("h3 chunk 1 arrives before completion", |c| {
        c.streams
            .get(&s3)
            .is_some_and(|s| s.body == b"chunk-1:" && !s.ended)
    });
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")))
        .expect("send h3 chunk 2");
    let mut h3_trailers = HeaderList::new();
    h3_trailers.push(
        HeaderName::from_bytes(b"x-done").unwrap(),
        HeaderValue::from_bytes(b"yes").unwrap(),
    );
    sender.send_trailers(h3_trailers).expect("send h3 trailers");
    client.drive_until("h3 server-stream complete", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    let st3 = client.streams.remove(&s3).unwrap();
    assert_eq!(st3.status, Some(200));
    assert_eq!(st3.body, b"chunk-1:chunk-2:");
    assert_eq!(
        st3.trailers
            .as_ref()
            .and_then(|t| t.get_str("x-done"))
            .map(HeaderValue::as_bytes),
        Some(b"yes".as_slice())
    );

    // 4. Bidi full-duplex streaming on HTTP/3.
    let s4 = client.send_request(Method::Post, "/bidi", false);
    client.send_data(s4, b"alpha", false);
    client.drive_until("h3 bidi echo 1", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.body == b"echo:alpha" && !s.ended)
    });
    client.send_data(s4, b"beta", true);
    client.drive_until("h3 bidi complete", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    let st4 = client.streams.remove(&s4).unwrap();
    assert_eq!(st4.body, b"echo:alphaecho:beta");

    // 5. GOAWAY graceful drain: start a drain-aware ServerStream, call stop(), verify GOAWAY
    //    reaches client, active stream emits final-drain and finishes cleanly, and stopped fires
    //    with io.pending() == 0.
    let (open_rx, drain_fired_rx) = service.set_drain_aware_gates();
    let s5 = client.send_request(Method::Get, "/drain-aware", true);
    recv_patience(&open_rx, "h3 drain-aware stream open");
    client.drive_until("h3 drain-aware initial chunk", |c| {
        c.streams
            .get(&s5)
            .is_some_and(|s| s.body == b"initial:" && !s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(&drain_fired_rx, "h3 on_drain callback fired");

    client.drive_until(
        "h3 client receives GOAWAY and full final-drain stream",
        |c| c.goaway_seen && c.streams.get(&s5).is_some_and(|s| s.ended),
    );
    let st5 = client.streams.remove(&s5).unwrap();
    assert_eq!(st5.body, b"initial:final-drain");

    recv_patience(&stopped_rx, "h3 graceful stop finished");
    rig.teardown_after_stopped();
}
