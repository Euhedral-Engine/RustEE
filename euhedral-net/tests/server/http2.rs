use super::h2_wire::H2LoopbackClient;
use super::rig::ServerRig;
use super::service::TestService;
use super::support::{PATIENCE, loopback_ephemeral, recv_patience, tcp_config};
#[cfg(feature = "tls")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "tls")]
use super::tls::{connect_tls, make_rustls_client_config, make_tcp_tls_server_config};
use euhedral_net::message::{HeaderList, HeaderName, HeaderValue, Method};
use euhedral_net::piece::{Piece, PieceChain};
#[cfg(feature = "tls")]
use euhedral_net::tls::{AlpnProtocol, TlsOffloadMode};
use std::io::{Read, Write};
use std::net::TcpStream;

#[cfg(feature = "http2")]
fn run_h2_full_suite<S: Read + Write>(stream: S, service: &TestService) {
    let mut client = H2LoopbackClient::new(stream);

    // 1. SingleResponse.
    let s1 = client.send_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"h2-body")), true)
        .unwrap();
    client.drive_until("h2 unary complete", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    let st1 = client.streams.remove(&s1).unwrap();
    assert_eq!(st1.status, Some(200));
    assert_eq!(st1.body, b"unary:h2-body");

    // 2. ClientStream + trailers.
    let s2 = client.send_request(Method::Post, "/client-stream", false);
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"ab")), false)
        .unwrap();
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"cd")), false)
        .unwrap();
    let mut req_trailers = HeaderList::new();
    req_trailers.push(
        HeaderName::from_bytes(b"x-trailer").unwrap(),
        HeaderValue::from_bytes(b"h2-tr").unwrap(),
    );
    client.h2.send_trailers(s2, &req_trailers).unwrap();
    client.drive_until("h2 client-stream complete", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    let st2 = client.streams.remove(&s2).unwrap();
    assert_eq!(st2.status, Some(200));
    assert_eq!(st2.body, b"cs:abcd|trailer=h2-tr");

    // 3. ServerStream with gate proving chunk 1 arrives BEFORE chunk 2 is sent and before end.
    let sender_rx = service.set_server_stream_gate();
    let s3 = client.send_request(Method::Get, "/server-stream", true);
    let sender = recv_patience(&sender_rx, "h2 server-stream chunk 1 sent + sender");
    client.drive_until("h2 chunk 1 arrives before completion", |c| {
        c.streams
            .get(&s3)
            .is_some_and(|s| s.body == b"chunk-1:" && !s.ended)
    });
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")))
        .expect("send h2 chunk 2");
    let mut resp_trailers = HeaderList::new();
    resp_trailers.push(
        HeaderName::from_bytes(b"x-done").unwrap(),
        HeaderValue::from_bytes(b"yes").unwrap(),
    );
    sender
        .send_trailers(resp_trailers)
        .expect("send h2 trailers");
    client.drive_until("h2 server-stream complete", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    let st3 = client.streams.remove(&s3).unwrap();
    assert_eq!(st3.status, Some(200));
    assert_eq!(st3.body, b"chunk-1:chunk-2:");
    let tr3 = st3.trailers.expect("h2 response trailers");
    assert_eq!(tr3.get_str("x-done").unwrap().as_bytes(), b"yes");

    // 4. Bidi full-duplex streaming on HTTP/2.
    let s4 = client.send_request(Method::Post, "/bidi", false);
    client
        .h2
        .send_data(s4, PieceChain::single(Piece::from_static(b"one")), false)
        .unwrap();
    client.drive_until("h2 bidi first echo", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.body == b"echo:one" && !s.ended)
    });
    client
        .h2
        .send_data(s4, PieceChain::single(Piece::from_static(b"two")), true)
        .unwrap();
    client.drive_until("h2 bidi complete", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    let st4 = client.streams.remove(&s4).unwrap();
    assert_eq!(st4.body, b"echo:oneecho:two");

    // 5. Sibling-stream non-starvation: keep stream A open on a non-blocking ServerStreamSender
    //    while sibling stream B completes on the SAME HTTP/2 connection!
    let parked_rx = service.set_parked_gate();
    let s_parked = client.send_request(Method::Get, "/parked", true);
    let parked_sender = recv_patience(&parked_rx, "h2 parked stream opened");

    let s_sibling = client.send_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(
            s_sibling,
            PieceChain::single(Piece::from_static(b"fast-sibling")),
            true,
        )
        .unwrap();
    client.drive_until(
        "h2 sibling stream completes while peer stream is parked",
        |c| c.streams.get(&s_sibling).is_some_and(|s| s.ended),
    );
    let st_sib = client.streams.remove(&s_sibling).unwrap();
    assert_eq!(st_sib.status, Some(200));
    assert_eq!(st_sib.body, b"unary:fast-sibling");
    assert!(
        !client.streams.get(&s_parked).is_some_and(|s| s.ended),
        "parked stream must still be open before sender completes"
    );

    parked_sender
        .send_pieces(PieceChain::single(Piece::from_static(b"unparked")))
        .expect("send unparked body");
    parked_sender.complete().expect("complete parked stream");
    client.drive_until("h2 parked stream finishes after release", |c| {
        c.streams.get(&s_parked).is_some_and(|s| s.ended)
    });
    let st_parked = client.streams.remove(&s_parked).unwrap();
    assert_eq!(st_parked.status, Some(200));
    assert_eq!(st_parked.body, b"unparked");
}

#[cfg(feature = "http2")]
#[test]
fn h2c_prior_knowledge_four_shapes_and_sibling_non_starvation() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h2c");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    run_h2_full_suite(tcp, &service);
    rig.stop_now_and_verify();
}

#[cfg(all(feature = "http2", feature = "tls"))]
#[test]
fn h2_tls_alpn_four_shapes_and_sibling_non_starvation() {
    let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x51; 32], [0x52; 32], b"EuhedralTestCA-H2");
    let server_tls = make_tcp_tls_server_config(
        ca.clone(),
        leaf,
        key,
        vec![AlpnProtocol::Http2, AlpnProtocol::Http11],
        TlsOffloadMode::UserspaceOnly,
    );
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.tls = Some(server_tls);
    let rig = ServerRig::start(cfg, service.clone());

    let client_cfg = make_rustls_client_config(ca, &[b"h2", b"http/1.1"]);
    let stream = connect_tls(rig.tcp_addr(), client_cfg).expect("connect h2 tls");
    assert_eq!(stream.conn.alpn_protocol(), Some(b"h2".as_slice()));

    run_h2_full_suite(stream, &service);
    rig.stop_now_and_verify();
}

// ---------------------------------------------------------------------------

#[cfg(feature = "tls")]
#[test]
fn h2_tls_early_response_flushes_with_goaway() {
    for offload in [TlsOffloadMode::UserspaceOnly, TlsOffloadMode::Auto] {
        let (ca, leaf, key) =
            make_test_ca_and_leaf_cert([0x51; 32], [0x52; 32], b"EuhedralTestCA-H2");
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.tls = Some(make_tcp_tls_server_config(
            ca.clone(),
            leaf,
            key,
            vec![AlpnProtocol::Http2],
            offload,
        ));
        let rig = ServerRig::start(cfg, TestService::new());
        let stream = connect_tls(rig.tcp_addr(), make_rustls_client_config(ca, &[b"h2"])).unwrap();
        let mut client = H2LoopbackClient::new(stream);
        let sid = client.send_request(Method::Get, "/early-close", true);
        let outcome = client.drain_read_only_until("response and GOAWAY", |c| {
            c.goaway_seen && c.streams.get(&sid).is_some_and(|s| s.ended)
        });
        assert_eq!(outcome, super::h2_wire::H2DrainOutcome::Matched);
        assert_eq!(client.streams[&sid].body, b"last");
        assert!(!client.streams[&sid].reset);
        rig.stop_now_and_verify();
    }
}
