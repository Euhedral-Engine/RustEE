use std::collections::VecDeque;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::Arc;
use std::time::{Duration, Instant};

use bytes::{Bytes, BytesMut};
use quinn_proto::crypto::rustls::{QuicClientConfig, QuicServerConfig};
use quinn_proto::{
    ClientConfig as QuinnClientConfig, DatagramEvent, Dir, EndpointConfig, ReadError,
    ServerConfig as QuinnServerConfig, TransportConfig,
};
use rustls::RootCertStore;

use crate::error::ProtocolError;
use crate::message::{
    Authority, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, ResponseHead,
    Scheme, Version,
};
use crate::piece::{Piece, PieceChain};
use crate::test_certs::make_test_ca_and_leaf_cert;
use crate::tls::provider;

use super::H3SendError;
use super::frame::{H3ErrorCode, H3FrameEncoder, H3UniStreamType, encode_varint};
use super::qpack::QpackEncoder;
use super::{
    AltSvcDecision, AltSvcError, AltSvcPolicy, AltSvcRecord, H3Config, H3ConfigError,
    H3EndpointCore, H3EndpointEvent, H3Event, H3Role, H3Transmit, IgnoreAltSvcPolicy,
    parse_alt_svc,
};

pub(crate) fn make_quic_pair(
    client_h3_cfg: H3Config,
    server_h3_cfg: H3Config,
) -> (H3EndpointCore, H3EndpointCore, QuinnClientConfig) {
    let (ca_cert, leaf_cert, key) =
        make_test_ca_and_leaf_cert([0x11; 32], [0x22; 32], b"EuhedralTestCA");

    let mut server_tls = rustls::ServerConfig::builder_with_provider(provider().clone())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(vec![leaf_cert, ca_cert.clone()], key)
        .unwrap();
    server_tls.alpn_protocols = vec![b"h3".to_vec()];
    let quic_server_crypto = QuicServerConfig::try_from(server_tls).unwrap();
    let mut server_cfg = QuinnServerConfig::with_crypto(Arc::new(quic_server_crypto));
    let mut transport = TransportConfig::default();
    transport.max_idle_timeout(Some(Duration::from_secs(30).try_into().unwrap()));
    server_cfg.transport_config(Arc::new(transport));

    let mut roots = RootCertStore::empty();
    roots.add(ca_cert).unwrap();
    let mut client_tls = rustls::ClientConfig::builder_with_provider(provider().clone())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    client_tls.alpn_protocols = vec![b"h3".to_vec()];
    let quic_client_crypto = QuicClientConfig::try_from(client_tls).unwrap();
    let client_cfg = QuinnClientConfig::new(Arc::new(quic_client_crypto));

    let client_ep = H3EndpointCore::new(
        H3Role::Client,
        Arc::new(EndpointConfig::default()),
        None,
        client_h3_cfg,
        false,
        Some([1u8; 32]),
    )
    .unwrap();
    let server_ep = H3EndpointCore::new(
        H3Role::Server,
        Arc::new(EndpointConfig::default()),
        Some(Arc::new(server_cfg)),
        server_h3_cfg,
        false,
        Some([2u8; 32]),
    )
    .unwrap();

    (client_ep, server_ep, client_cfg)
}

const CLIENT_ADDR: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 40_001);
pub(crate) const SERVER_ADDR: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4433);

#[allow(clippy::too_many_arguments)]
pub(crate) fn pump_udp(
    client: &mut H3EndpointCore,
    server: &mut H3EndpointCore,
    now: &mut Instant,
    c_tx: &mut Vec<H3Transmit>,
    s_tx: &mut Vec<H3Transmit>,
    c_ev: &mut Vec<H3EndpointEvent>,
    s_ev: &mut Vec<H3EndpointEvent>,
    drop_every_n: Option<usize>,
    reorder_pairs: bool,
) {
    let mut pkt_counter = 0usize;
    for _ in 0..400 {
        let mut progressed = false;

        if !c_tx.is_empty() {
            let mut batch: VecDeque<H3Transmit> = c_tx.drain(..).collect();
            if reorder_pairs && batch.len() >= 2 {
                batch.swap(0, 1);
            }
            while let Some(t) = batch.pop_front() {
                progressed = true;
                pkt_counter += 1;
                if drop_every_n.is_some_and(|n| pkt_counter.is_multiple_of(n)) {
                    continue;
                }
                server.handle_datagram(
                    *now,
                    CLIENT_ADDR,
                    None,
                    t.ecn,
                    BytesMut::from(t.payload.as_ref()),
                    s_ev,
                    s_tx,
                );
            }
        }

        if !s_tx.is_empty() {
            let mut batch: VecDeque<H3Transmit> = s_tx.drain(..).collect();
            if reorder_pairs && batch.len() >= 2 {
                batch.swap(0, 1);
            }
            while let Some(t) = batch.pop_front() {
                progressed = true;
                pkt_counter += 1;
                if drop_every_n.is_some_and(|n| pkt_counter.is_multiple_of(n)) {
                    continue;
                }
                client.handle_datagram(
                    *now,
                    SERVER_ADDR,
                    None,
                    t.ecn,
                    BytesMut::from(t.payload.as_ref()),
                    c_ev,
                    c_tx,
                );
            }
        }

        if !progressed {
            // Step virtual clock to next timeout if packet loss occurred and retransmits are pending.
            let next_t = match (client.next_timeout(), server.next_timeout()) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
            if drop_every_n.is_some()
                && let Some(t) = next_t
                && t.saturating_duration_since(*now) <= Duration::from_secs(5)
            {
                *now = t.max(*now + Duration::from_millis(1));
                client.handle_timeouts(*now, c_ev, c_tx);
                server.handle_timeouts(*now, s_ev, s_tx);
                if !c_tx.is_empty() || !s_tx.is_empty() {
                    continue;
                }
            }
            break;
        }
    }
}

fn make_h3_request(method: Method, path: &'static str) -> RequestHead {
    RequestHead::new(method, Piece::from_static(path.as_bytes()))
        .with_version(Version::Http3)
        .with_scheme(Scheme::Https)
        .with_authority(Authority::parse_static("localhost").unwrap())
}

#[test]
fn bounded_h3_stream_admission_reuses_a_slot_without_consuming_a_stream_id() {
    let config = H3Config {
        max_tracked_streams: Some(1),
        ..H3Config::default()
    };
    let (mut client, mut server, quic_config) = make_quic_pair(config, H3Config::default());
    let mut now = Instant::now();
    let mut client_events = Vec::new();
    let mut client_transmits = Vec::new();
    let handle = client
        .connect(
            now,
            quic_config,
            SERVER_ADDR,
            "localhost",
            &mut client_events,
            &mut client_transmits,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut client_transmits,
        &mut Vec::new(),
        &mut client_events,
        &mut Vec::new(),
        None,
        false,
    );
    let request = make_h3_request(Method::Get, "/capacity");
    let first = client
        .open_request(
            handle,
            now,
            &request,
            true,
            &mut client_events,
            &mut client_transmits,
        )
        .unwrap();
    assert_eq!(
        client.open_request(
            handle,
            now,
            &request,
            true,
            &mut client_events,
            &mut client_transmits
        ),
        Err(H3SendError::LocalStreamCapacity),
    );
    client
        .reset_stream(
            handle,
            now,
            first,
            H3ErrorCode::RequestCanceled,
            &mut client_events,
            &mut client_transmits,
        )
        .unwrap();
    let second = client
        .open_request(
            handle,
            now,
            &request,
            true,
            &mut client_events,
            &mut client_transmits,
        )
        .unwrap();
    assert_eq!(second, first + 4);
}

#[test]
fn outbound_h3_capacity_refusal_starts_no_transport() {
    use super::{H3ConfigError, H3ConnectError};

    let config = H3Config {
        max_outbound_connections: Some(0),
        ..H3Config::default()
    };
    let (mut client, _, quic_config) = make_quic_pair(config, H3Config::default());
    let mut events = Vec::new();
    let mut transmits = Vec::new();
    assert!(matches!(
        client.connect(
            Instant::now(),
            quic_config,
            SERVER_ADDR,
            "localhost",
            &mut events,
            &mut transmits
        ),
        Err(H3ConnectError::Capacity(H3ConfigError::ConnectionCapacity(
            0
        )))
    ));
    assert_eq!(client.active_connections(), 0);
    assert!(events.is_empty());
    assert!(transmits.is_empty());
}

#[test]
fn h3_inbound_and_outbound_limits_admit_the_other_direction_independently() {
    use super::H3ConnectError;

    for outbound_first in [false, true] {
        let config = H3Config {
            max_connections: 1,
            max_outbound_connections: Some(1),
            ..H3Config::default()
        };
        let (mut client, mut endpoint, quic_config) = make_quic_pair(H3Config::default(), config);
        let mut now = Instant::now();
        let mut client_events = Vec::new();
        let mut client_transmits = Vec::new();
        let mut endpoint_events = Vec::new();
        let mut endpoint_transmits = Vec::new();
        let other = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4434);
        let open_outbound = |endpoint: &mut H3EndpointCore, now| {
            endpoint.connect(
                now,
                quic_config.clone(),
                other,
                "localhost",
                &mut Vec::new(),
                &mut Vec::new(),
            )
        };
        if outbound_first {
            open_outbound(&mut endpoint, now).unwrap();
        }
        client
            .connect(
                now,
                quic_config.clone(),
                SERVER_ADDR,
                "localhost",
                &mut client_events,
                &mut client_transmits,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut endpoint,
            &mut now,
            &mut client_transmits,
            &mut endpoint_transmits,
            &mut client_events,
            &mut endpoint_events,
            None,
            false,
        );
        assert!(
            endpoint_events
                .iter()
                .any(|event| matches!(event, H3EndpointEvent::Connected { .. }))
        );
        if !outbound_first {
            open_outbound(&mut endpoint, now).unwrap();
        }
        assert_eq!(endpoint.active_connections(), 2);
        assert!(matches!(
            open_outbound(&mut endpoint, now),
            Err(H3ConnectError::Capacity(H3ConfigError::ConnectionCapacity(
                1
            )))
        ));

        let refused = client
            .connect(
                now,
                quic_config.clone(),
                SERVER_ADDR,
                "localhost",
                &mut client_events,
                &mut client_transmits,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut endpoint,
            &mut now,
            &mut client_transmits,
            &mut endpoint_transmits,
            &mut client_events,
            &mut endpoint_events,
            None,
            false,
        );
        assert!(client_events.iter().any(|event| matches!(
            event, H3EndpointEvent::ConnectionLost { handle, .. } if *handle == refused
        )));
        assert_eq!(endpoint.active_connections(), 2);
    }
}

#[test]
fn h3_rejects_unrepresentable_combined_connection_capacity() {
    let config = H3Config {
        max_connections: usize::MAX,
        max_outbound_connections: Some(1),
        ..H3Config::default()
    };
    assert!(matches!(
        H3EndpointCore::new(
            H3Role::Server,
            Arc::new(EndpointConfig::default()),
            None,
            config,
            false,
            Some([1; 32]),
        ),
        Err(H3ConfigError::ConnectionCapacity(usize::MAX))
    ));
}

#[test]
fn role_discriminants_config_validation_and_alt_svc_parser() {
    for r in [H3Role::Client, H3Role::Server] {
        assert_eq!(H3Role::from_u8(r as u8), Some(r));
    }
    assert_eq!(H3Role::from_u8(2), None);

    assert_eq!(
        H3Config {
            max_connections: 0,
            ..H3Config::default()
        }
        .validate(),
        Err(H3ConfigError::ZeroMaxConnections)
    );
    assert_eq!(
        H3Config {
            max_field_section_size: 0,
            ..H3Config::default()
        }
        .validate(),
        Err(H3ConfigError::ZeroMaxFieldSectionSize)
    );

    assert_eq!(parse_alt_svc(b"clear"), Ok(Vec::new()));
    let parsed =
        parse_alt_svc(br#"h3=":443"; ma=86400; persist=1, h3-29="[::1]:8443"; ma=3600"#).unwrap();
    assert_eq!(
        parsed,
        vec![
            AltSvcRecord {
                alpn: Piece::from_static(b"h3"),
                host: None,
                port: 443,
                max_age: Some(86_400),
                persist: true,
            },
            AltSvcRecord {
                alpn: Piece::from_static(b"h3-29"),
                host: Some(Piece::from_static(b"[::1]")),
                port: 8443,
                max_age: Some(3600),
                persist: false,
            },
        ]
    );
    assert_eq!(
        IgnoreAltSvcPolicy.on_alt_svc(&parsed),
        AltSvcDecision::Ignore
    );
    assert_eq!(parse_alt_svc(b""), Err(AltSvcError::Empty));
    assert_eq!(parse_alt_svc(b"h3=\":0\""), Err(AltSvcError::InvalidPort));
    assert_eq!(
        parse_alt_svc(b"h3=\"unclosed"),
        Err(AltSvcError::MalformedAuthority)
    );
}

#[test]
fn h3_endpoint_loopback_multiplexed_four_shapes_and_trailers() {
    let (mut client, mut server, client_cfg) =
        make_quic_pair(H3Config::default(), H3Config::default());
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .expect("server connected");
    assert!(client.h3_conn(ch).unwrap().peer_settings_received());
    assert!(server.h3_conn(sh).unwrap().peer_settings_received());
    c_ev.clear();
    s_ev.clear();

    // 1. Unary GET.
    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Get, "/unary"),
            true,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    // 2. Bidi POST with streaming body + trailers.
    let s4 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/bidi"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    client
        .send_data(
            ch,
            now,
            s4,
            PieceChain::single(Piece::from_static(b"client-chunk-1")),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    let mut req_tr = HeaderList::new();
    req_tr.push(
        HeaderName::from_static("x-req-tr").unwrap(),
        HeaderValue::from_static("done").unwrap(),
    );
    client
        .send_trailers(ch, now, s4, &req_tr, &mut c_ev, &mut c_tx)
        .unwrap();

    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::RequestHeaders { stream_id: 0, .. },
            ..
        }
    )));
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::Trailers { stream_id: 4, trailers },
            ..
        } if trailers.get_str("x-req-tr").map(HeaderValue::as_str) == Some("done")
    )));

    // Server sends 100 interim + 200 final + body + trailers on s0, and 201 + body on s4.
    server
        .send_interim_response(
            sh,
            now,
            s0,
            &ResponseHead::new(100).with_version(Version::Http3),
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    server
        .send_response(
            sh,
            now,
            s0,
            &ResponseHead::new(200).with_version(Version::Http3),
            false,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    server
        .send_data(
            sh,
            now,
            s0,
            PieceChain::single(Piece::from_static(b"server-stream-payload")),
            false,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    let mut resp_tr = HeaderList::new();
    resp_tr.push(
        HeaderName::from_static("grpc-status").unwrap(),
        HeaderValue::from_static("0").unwrap(),
    );
    server
        .send_trailers(sh, now, s0, &resp_tr, &mut s_ev, &mut s_tx)
        .unwrap();

    server
        .send_response(
            sh,
            now,
            s4,
            &ResponseHead::new(201).with_version(Version::Http3),
            false,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    server
        .send_data(
            sh,
            now,
            s4,
            PieceChain::single(Piece::from_static(b"bidi-reply")),
            true,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();

    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::InterimResponse { stream_id: 0, head },
            ..
        } if head.status == 100
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::Trailers { stream_id: 0, trailers },
            ..
        } if trailers.get_str("grpc-status").map(HeaderValue::as_str) == Some("0")
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id: 4 },
            ..
        }
    )));
}

#[test]
fn simulated_packet_loss_and_reorder_complete_via_indexed_heap_virtual_timers() {
    let (mut client, mut server, client_cfg) =
        make_quic_pair(H3Config::default(), H3Config::default());
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    assert!(client.next_timeout().is_some());

    // Drop every 5th UDP packet and swap packet pairs while stepping virtual `Instant` via
    // `IndexedHeap<Instant>` PTO timers.
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        Some(5),
        true,
    );

    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .expect("handshake must survive packet loss + reorder");

    let sid = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/lossy"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    let big_body = vec![0x55u8; 8192];
    client
        .send_data(
            ch,
            now,
            sid,
            PieceChain::single(Piece::from(big_body.clone())),
            true,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();

    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        Some(5),
        true,
    );

    let mut received = Vec::new();
    for ev in &s_ev {
        if let H3EndpointEvent::H3 {
            event: H3Event::Data { stream_id, data },
            ..
        } = ev
            && *stream_id == sid
        {
            received.extend_from_slice(data.as_slice());
        }
    }
    assert_eq!(received, big_body);
    server
        .send_response(
            sh,
            now,
            sid,
            &ResponseHead::new(200).with_version(Version::Http3),
            true,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        Some(5),
        true,
    );
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id },
            ..
        } if *stream_id == sid
    )));
}

#[test]
fn out_of_order_connection_close_reclaims_handles_in_lockstep_with_endpoint() {
    use super::H3ConnectError;

    let config = H3Config {
        max_outbound_connections: Some(3),
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(config, H3Config::default());
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    // Open 3 connections concurrently.
    let mut handles = Vec::new();
    for i in 0..3 {
        let h = client
            .connect(
                now,
                client_cfg.clone(),
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        assert_eq!(h.0, i);
        handles.push(h);
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
    }
    assert_eq!(client.active_connections(), 3);
    assert_eq!(server.active_connections(), 3);
    assert!(matches!(
        client.connect(
            now,
            client_cfg.clone(),
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx
        ),
        Err(H3ConnectError::Capacity(H3ConfigError::ConnectionCapacity(
            3
        )))
    ));

    // Close out-of-order: #1 first, then #0, then #2, advancing virtual time through drain!
    for &h in &[handles[1], handles[0], handles[2]] {
        client.close_connection(
            h,
            now,
            H3ErrorCode::NoError,
            Bytes::from_static(b"bye"),
            &mut c_ev,
            &mut c_tx,
        );
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        // Step virtual clock until `h` drains cleanly via `poll_endpoint_events()`.
        for _ in 0..10 {
            if !client.contains_handle(h) {
                break;
            }
            if let Some(t) = client.next_timeout() {
                now = t.max(now + Duration::from_millis(1));
                client.handle_timeouts(now, &mut c_ev, &mut c_tx);
                server.handle_timeouts(now, &mut s_ev, &mut s_tx);
            }
        }
        assert!(!client.contains_handle(h), "handle {} must drain", h.0);
    }
    assert_eq!(client.active_connections(), 0);

    // Open a 4th connection: must reuse reclaimed slot without colliding or panicking!
    let h4 = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    assert!(h4.0 < 3, "Endpoint reused reclaimed slot: got {}", h4.0);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(client.contains_handle(h4));
    assert_eq!(client.active_connections(), 1);
}

#[test]
fn inclusive_goaway_critical_stream_close_and_content_length_mismatch() {
    let (mut client, mut server, client_cfg) =
        make_quic_pair(H3Config::default(), H3Config::default());
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg.clone(),
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();

    // 1. Content-length mismatch on stream 0 -> H3_MESSAGE_ERROR reset without StreamFinished.
    let mut bad_cl_req = make_h3_request(Method::Post, "/bad-cl");
    bad_cl_req.headers.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("10").unwrap(),
    );
    let s0 = client
        .open_request(ch, now, &bad_cl_req, false, &mut c_ev, &mut c_tx)
        .unwrap();
    client
        .send_data(
            ch,
            now,
            s0,
            PieceChain::single(Piece::from_static(b"short")),
            true,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    s_ev.clear();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamReset {
                stream_id: 0,
                error: ProtocolError::MessageError,
                ..
            },
            ..
        }
    )));
    assert!(!s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id: 0 },
            ..
        }
    )));

    // 2. Two-phase GOAWAY (>=): server freezes GOAWAY(4) after stream 0.
    server.start_graceful_shutdown(now, &mut s_ev, &mut s_tx);
    let reject_ge = server
        .finalize_graceful_shutdown(sh, now, &mut s_ev, &mut s_tx)
        .unwrap();
    assert_eq!(reject_ge, 4);

    // Client opens stream 4 BEFORE seeing GOAWAY(4) -> server rejects stream 4 (>= 4) with
    // H3_REQUEST_REJECTED and client sees guaranteed_unprocessed == true!
    let s4 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Get, "/rejected"),
            true,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    assert_eq!(s4, 4);
    c_ev.clear();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::GoAway { id: 4 },
            ..
        }
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamReset {
                stream_id: 4,
                error: ProtocolError::RefusedStream,
                guaranteed_unprocessed: true,
                ..
            },
            ..
        }
    )));

    // 3. Peer closing critical control stream -> H3_CLOSED_CRITICAL_STREAM (0x0104).
    let (mut c2, mut s2, cfg2) = make_quic_pair(H3Config::default(), H3Config::default());
    let mut c2_tx = Vec::new();
    let mut s2_tx = Vec::new();
    let mut c2_ev = Vec::new();
    let mut s2_ev = Vec::new();
    let ch2 = c2
        .connect(now, cfg2, SERVER_ADDR, "localhost", &mut c2_ev, &mut c2_tx)
        .unwrap();
    pump_udp(
        &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
    );
    // Client closes its own control uni stream (StreamId(2) on client) -> server MUST close
    // with H3_CLOSED_CRITICAL_STREAM!
    let ctrl_id = c2.h3_conn(ch2).unwrap().local_control.unwrap();
    c2.quic_conn_mut(ch2)
        .unwrap()
        .send_stream(ctrl_id)
        .finish()
        .unwrap();
    c2.drive_connection(ch2, now, 1, &mut c2_ev, &mut c2_tx);
    s2_ev.clear();
    pump_udp(
        &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
    );
    assert!(s2_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ConnectionClosed {
                error: ProtocolError::ClosedCriticalStream,
                raw_code: 0x0104,
            },
            ..
        }
    )));
}

#[test]
fn duplicate_critical_stream_grease_uni_stream_and_missing_settings_enforced() {
    let (mut client, mut server, client_cfg) =
        make_quic_pair(H3Config::default(), H3Config::default());
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();

    // 1. Unknown/GREASE uni stream (0x21) from client is stopped cleanly WITHOUT closing conn.
    let grease_id = client
        .quic_conn_mut(ch)
        .unwrap()
        .streams()
        .open(Dir::Uni)
        .unwrap();
    let mut grease_bytes = Vec::new();
    encode_varint(0x21, &mut grease_bytes).unwrap();
    grease_bytes.extend_from_slice(b"grease-stream-data");
    client
        .quic_conn_mut(ch)
        .unwrap()
        .send_stream(grease_id)
        .write(&grease_bytes)
        .unwrap();
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(!server.h3_conn(sh).unwrap().is_closed());

    // 2. Duplicate Control uni stream (0x00) -> H3_STREAM_CREATION_ERROR (0x0103).
    let dup_ctrl = client
        .quic_conn_mut(ch)
        .unwrap()
        .streams()
        .open(Dir::Uni)
        .unwrap();
    let mut enc = H3FrameEncoder::new();
    let mut chain = PieceChain::empty();
    enc.encode_uni_stream_type(H3UniStreamType::Control as u64, &mut chain)
        .unwrap();
    let bytes: Vec<u8> = chain
        .iter()
        .flat_map(|p| p.as_slice().iter().copied())
        .collect();
    client
        .quic_conn_mut(ch)
        .unwrap()
        .send_stream(dup_ctrl)
        .write(&bytes)
        .unwrap();
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    s_ev.clear();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ConnectionClosed {
                error: ProtocolError::StreamCreationError,
                raw_code: 0x0103,
            },
            ..
        }
    )));
}

#[test]
fn missing_initial_settings_and_data_before_headers_close_with_exact_h3_errors() {
    let mut now = Instant::now();

    // 1. Missing initial SETTINGS on control stream -> H3_MISSING_SETTINGS (0x010a).
    // Use a raw quinn_proto client endpoint so we can open Control(0x00) and send GOAWAY first.
    let (ca_cert, _, _) = make_test_ca_and_leaf_cert([0x11; 32], [0x22; 32], b"EuhedralTestCA");
    let (_, mut server, client_cfg) = make_quic_pair(H3Config::default(), H3Config::default());
    let _ = ca_cert;
    let mut raw_client = quinn_proto::Endpoint::new(
        Arc::new(EndpointConfig::default()),
        None,
        false,
        Some([9u8; 32]),
    );
    let (ch, mut c_conn) = raw_client
        .connect(now, client_cfg, SERVER_ADDR, "localhost")
        .unwrap();
    let mut s_ev = Vec::new();
    let mut s_tx = Vec::new();
    let mut buf = Vec::new();
    let mut sent_bad_ctrl = false;

    for _ in 0..40 {
        while let Some(ep_ev) = c_conn.poll_endpoint_events() {
            if let Some(cev) = raw_client.handle_event(ch, ep_ev) {
                c_conn.handle_event(cev);
            }
        }
        while let Some(ev) = c_conn.poll() {
            if matches!(ev, quinn_proto::Event::Connected) && !sent_bad_ctrl {
                sent_bad_ctrl = true;
                let ctrl = c_conn.streams().open(Dir::Uni).unwrap();
                let mut enc = H3FrameEncoder::new();
                let mut chain = PieceChain::empty();
                enc.encode_uni_stream_type(H3UniStreamType::Control as u64, &mut chain)
                    .unwrap();
                // Send GOAWAY before SETTINGS!
                enc.encode_goaway(0, &mut chain).unwrap();
                let raw: Vec<u8> = chain
                    .iter()
                    .flat_map(|p| p.as_slice().iter().copied())
                    .collect();
                c_conn.send_stream(ctrl).write(&raw).unwrap();
            }
        }
        let mut progressed = false;
        while let Some(t) = {
            buf.clear();
            c_conn.poll_transmit(now, 1, &mut buf)
        } {
            progressed = true;
            server.handle_datagram(
                now,
                CLIENT_ADDR,
                None,
                t.ecn,
                BytesMut::from(&buf[..t.size]),
                &mut s_ev,
                &mut s_tx,
            );
        }
        for t in s_tx.drain(..) {
            progressed = true;
            let mut resp = Vec::new();
            if let Some(quinn_proto::DatagramEvent::ConnectionEvent(_, cev)) = raw_client.handle(
                now,
                SERVER_ADDR,
                None,
                t.ecn,
                BytesMut::from(t.payload.as_ref()),
                &mut resp,
            ) {
                c_conn.handle_event(cev);
            }
        }
        if !progressed {
            break;
        }
    }
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ConnectionClosed {
                error: ProtocolError::MissingSettings,
                raw_code: 0x010a,
            },
            ..
        }
    )));

    // 2. DATA before HEADERS on a request stream -> H3_FRAME_UNEXPECTED (0x0105).
    let (mut c2, mut s2, cfg2) = make_quic_pair(H3Config::default(), H3Config::default());
    let mut c2_tx = Vec::new();
    let mut s2_tx = Vec::new();
    let mut c2_ev = Vec::new();
    let mut s2_ev = Vec::new();
    let ch2 = c2
        .connect(now, cfg2, SERVER_ADDR, "localhost", &mut c2_ev, &mut c2_tx)
        .unwrap();
    pump_udp(
        &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
    );
    let raw_bi = c2
        .quic_conn_mut(ch2)
        .unwrap()
        .streams()
        .open(Dir::Bi)
        .unwrap();
    let mut enc = H3FrameEncoder::new();
    let mut chain = PieceChain::empty();
    enc.encode_data(PieceChain::single(Piece::from_static(b"early")), &mut chain)
        .unwrap();
    let data_wire: Vec<u8> = chain
        .iter()
        .flat_map(|p| p.as_slice().iter().copied())
        .collect();
    c2.quic_conn_mut(ch2)
        .unwrap()
        .send_stream(raw_bi)
        .write(&data_wire)
        .unwrap();
    c2.drive_connection(ch2, now, 1, &mut c2_ev, &mut c2_tx);
    s2_ev.clear();
    pump_udp(
        &mut c2, &mut s2, &mut now, &mut c2_tx, &mut s2_tx, &mut c2_ev, &mut s2_ev, None, false,
    );
    assert!(s2_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ConnectionClosed {
                error: ProtocolError::FrameUnexpected,
                raw_code: 0x0105,
            },
            ..
        }
    )));
}

#[test]
fn demand_driven_recv_credit_and_dynamic_qpack_work_end_to_end_over_quic() {
    let cfg = H3Config {
        qpack_max_table_capacity: 4096,
        qpack_blocked_streams: 4,
        initial_stream_recv_credit_bytes: 64,
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();
    s_ev.clear();

    // Client sends a 512-byte body with custom header (inserted into dynamic QPACK table).
    let mut req = make_h3_request(Method::Post, "/credit-test");
    req.headers.push(
        HeaderName::from_static("x-dyn-quic").unwrap(),
        HeaderValue::from_static("hello-dynamic-qpack").unwrap(),
    );
    let s0 = client
        .open_request(ch, now, &req, false, &mut c_ev, &mut c_tx)
        .unwrap();
    let payload = vec![b'q'; 512];
    client
        .send_data(
            ch,
            now,
            s0,
            PieceChain::single(Piece::from(payload.clone())),
            true,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();

    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Because initial_stream_recv_credit_bytes == 64, server MUST NOT have finished reading
    // the 512-byte body yet!
    assert!(!s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id: 0 },
            ..
        }
    )));

    // Replenish receive credit -> server resumes reading from quinn_proto::RecvStream and finishes!
    server.credit_stream_recv(sh, now, s0, 2048, &mut s_ev, &mut s_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::RequestHeaders { stream_id: 0, head },
            ..
        } if head.headers.get_str("x-dyn-quic").map(HeaderValue::as_str) == Some("hello-dynamic-qpack")
    )));
    let mut got_body = Vec::new();
    for ev in &s_ev {
        if let H3EndpointEvent::H3 {
            event: H3Event::Data { stream_id: 0, data },
            ..
        } = ev
        {
            got_body.extend_from_slice(data.as_slice());
        }
    }
    assert_eq!(got_body, payload);
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id: 0 },
            ..
        }
    )));
}

#[test]
fn qpack_unblock_drains_buffered_data_and_trailers_before_reading_fin() {
    let cfg = H3Config {
        qpack_max_table_capacity: 4096,
        qpack_blocked_streams: 4,
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    s_ev.clear();

    // Build a QPACK-blocked request header block (RIC=1) + DATA + trailers using a standalone
    // encoder, and transmit the entire bidi stream BEFORE sending the QPACK encoder stream
    // bytes so `DATA` and `trailers` sit buffered in `recv_parser` behind the blocked HEADERS.
    let mut qenc = QpackEncoder::new(4096);
    let mut qenc_stream_bytes = Vec::new();
    qenc.set_peer_settings(4096, 4, &mut qenc_stream_bytes);
    let mut req = make_h3_request(Method::Post, "/unblock-buffered");
    req.headers.push(
        HeaderName::from_static("x-unblock-hdr").unwrap(),
        HeaderValue::from_static("arrived-late").unwrap(),
    );
    let raw_bi = client
        .quic_conn_mut(ch)
        .unwrap()
        .streams()
        .open(Dir::Bi)
        .unwrap();
    let hblock = qenc.encode_request(raw_bi.into(), &req, &mut qenc_stream_bytes);
    let mut tr = HeaderList::new();
    tr.push(
        HeaderName::from_static("x-tail").unwrap(),
        HeaderValue::from_static("ok").unwrap(),
    );
    let tblock = qenc.encode_trailers(raw_bi.into(), &tr, &mut qenc_stream_bytes);

    let mut fenc = H3FrameEncoder::new();
    let mut chain = PieceChain::empty();
    fenc.encode_headers(hblock, &mut chain).unwrap();
    fenc.encode_data(
        PieceChain::single(Piece::from_static(b"buffered-behind-blocked")),
        &mut chain,
    )
    .unwrap();
    fenc.encode_headers(tblock, &mut chain).unwrap();
    let wire: Vec<u8> = chain
        .iter()
        .flat_map(|p| p.as_slice().iter().copied())
        .collect();

    {
        let q = client.quic_conn_mut(ch).unwrap();
        q.send_stream(raw_bi).write(&wire).unwrap();
        q.send_stream(raw_bi).finish().unwrap();
    }
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Server must be blocked on QPACK and have NOT delivered RequestHeaders or Data yet.
    assert!(!s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::RequestHeaders { .. }
                | H3Event::Data { .. }
                | H3Event::ConnectionClosed { .. },
            ..
        }
    )));

    // Now deliver the QPACK encoder stream bytes on the client's QPACK encoder uni stream.
    let qenc_id = client.h3_conn(ch).unwrap().local_qpack_enc.unwrap();
    client
        .quic_conn_mut(ch)
        .unwrap()
        .send_stream(qenc_id)
        .write(&qenc_stream_bytes)
        .unwrap();
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    let sid: u64 = raw_bi.into();
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::RequestHeaders { stream_id, head },
            ..
        } if *stream_id == sid
            && head.headers.get_str("x-unblock-hdr").map(HeaderValue::as_str) == Some("arrived-late")
    )));
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::Data { stream_id, data },
            ..
        } if *stream_id == sid && data.as_slice() == b"buffered-behind-blocked"
    )));
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::Trailers { stream_id, trailers },
            ..
        } if *stream_id == sid && trailers.get_str("x-tail").map(HeaderValue::as_str) == Some("ok")
    )));
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id },
            ..
        } if *stream_id == sid
    )));
    assert!(!s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ConnectionClosed { .. },
            ..
        }
    )));
}

#[test]
fn stop_sending_stops_only_send_half_and_preserves_early_413_response() {
    let (mut client, mut server, client_cfg) =
        make_quic_pair(H3Config::default(), H3Config::default());
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();
    c_ev.clear();
    s_ev.clear();

    // Client starts streaming upload (end_stream = false).
    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/upload"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    client
        .send_data(
            ch,
            now,
            s0,
            PieceChain::single(Piece::from_static(b"partial-upload")),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Server rejects upload early: sends STOP_SENDING(H3_NO_ERROR) on recv half PLUS a 413
    // response + body on send half!
    let srv_stream_id = {
        let h3 = server.h3_conn(sh).unwrap();
        let slot = *h3.stream_map.get(&s0).unwrap();
        h3.streams.get(slot).unwrap().stream_id
    };
    server
        .quic_conn_mut(sh)
        .unwrap()
        .recv_stream(srv_stream_id)
        .stop(H3ErrorCode::NoError.to_varint())
        .unwrap();
    server
        .send_response(
            sh,
            now,
            s0,
            &ResponseHead::new(413).with_version(Version::Http3),
            false,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    server
        .send_data(
            sh,
            now,
            s0,
            PieceChain::single(Piece::from_static(b"payload too large")),
            true,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();

    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Client MUST report SendStopped AND still receive the complete 413 response + body + FIN!
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::SendStopped {
                stream_id,
                raw_code: 0x0100,
                ..
            },
            ..
        } if *stream_id == s0
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ResponseHeaders { stream_id, head },
            ..
        } if *stream_id == s0 && head.status == 413
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::Data { stream_id, data },
            ..
        } if *stream_id == s0 && data.as_slice() == b"payload too large"
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id },
            ..
        } if *stream_id == s0
    )));
}

#[test]
fn client_rejects_non_empty_data_on_204_and_304_responses() {
    for status in [204u16, 304u16] {
        let (mut client, mut server, client_cfg) =
            make_quic_pair(H3Config::default(), H3Config::default());
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .unwrap();
        c_ev.clear();

        let s0 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Get, "/no-body"),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        // Server writes raw 204/304 HEADERS + illegal non-empty DATA directly onto the stream.
        let srv_stream_id = {
            let h3 = server.h3_conn(sh).unwrap();
            let slot = *h3.stream_map.get(&s0).unwrap();
            h3.streams.get(slot).unwrap().stream_id
        };
        let mut qenc = QpackEncoder::new(0);
        let mut enc_out = Vec::new();
        let rblock = qenc.encode_response(
            s0,
            &ResponseHead::new(status).with_version(Version::Http3),
            &mut enc_out,
        );
        let mut fenc = H3FrameEncoder::new();
        let mut chain = PieceChain::empty();
        fenc.encode_headers(rblock, &mut chain).unwrap();
        fenc.encode_data(
            PieceChain::single(Piece::from_static(b"forbidden-body")),
            &mut chain,
        )
        .unwrap();
        let wire: Vec<u8> = chain
            .iter()
            .flat_map(|p| p.as_slice().iter().copied())
            .collect();
        {
            let q = server.quic_conn_mut(sh).unwrap();
            q.send_stream(srv_stream_id).write(&wire).unwrap();
            q.send_stream(srv_stream_id).finish().unwrap();
        }
        server.drive_connection(sh, now, 1, &mut s_ev, &mut s_tx);
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );

        assert!(
            c_ev.iter().any(|e| matches!(
                e,
                H3EndpointEvent::H3 {
                    event: H3Event::StreamReset {
                        stream_id,
                        raw_code,
                        ..
                    },
                    ..
                } if *stream_id == s0 && *raw_code == H3ErrorCode::MessageError as u64
            )),
            "status {status} with non-empty DATA must reset stream with H3_MESSAGE_ERROR"
        );
        assert!(
            !c_ev.iter().any(|e| matches!(
                e,
                H3EndpointEvent::H3 {
                    event: H3Event::Data { stream_id, .. },
                    ..
                } if *stream_id == s0
            )),
            "forbidden DATA for status {status} must not be delivered"
        );
    }
}

#[test]
fn open_request_rejected_while_handshaking_when_0rtt_disabled() {
    let (mut client, _server, client_cfg) =
        make_quic_pair(H3Config::default(), H3Config::default());
    let now = Instant::now();
    let mut c_tx = Vec::new();
    let mut c_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    assert!(client.quic_conn_mut(ch).unwrap().is_handshaking());
    assert_eq!(
        client.open_request(
            ch,
            now,
            &make_h3_request(Method::Get, "/before-handshake"),
            true,
            &mut c_ev,
            &mut c_tx,
        ),
        Err(H3SendError::InvalidStreamState(0))
    );
}

#[test]
fn stop_recv_clears_blocked_trailers_unlinks_blocked_list_and_emits_qpack_stream_cancellation() {
    // 256-byte dynamic table (MaxEntries = 8) holds at most one 245-byte entry (32 + 13 + 200) at
    // a time and allows at most 1 blocked stream.
    let cfg = H3Config {
        qpack_max_table_capacity: 256,
        qpack_blocked_streams: 1,
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();
    c_ev.clear();
    s_ev.clear();

    // 1. Open stream s0 (end_stream = false) and complete its initial request headers.
    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::RequestHeaders { stream_id, .. },
            ..
        } if *stream_id == s0
    )));
    s_ev.clear();

    // 2. Encode a 245-byte trailer on s0 through client's QpackEncoder, holding back the QPACK
    //    encoder stream bytes so s0's trailer HEADERS frame parks s0 in server.blocked_streams.
    let val_a = "a".repeat(200);
    let mut held_qenc_bytes = Vec::new();
    let tblock = {
        let mut tr = HeaderList::new();
        tr.push(
            HeaderName::from_static("x-dyn-trailer").unwrap(),
            HeaderValue::from_bytes(val_a.as_bytes()).unwrap(),
        );
        let cslot = client.conns[ch.0].as_mut().unwrap();
        cslot
            .h3
            .qpack_enc
            .encode_trailers(s0, &tr, &mut held_qenc_bytes)
    };
    assert!(!held_qenc_bytes.is_empty());

    let mut fenc = H3FrameEncoder::new();
    let mut chain = PieceChain::empty();
    fenc.encode_headers(tblock, &mut chain).unwrap();
    let trailer_wire: Vec<u8> = chain
        .iter()
        .flat_map(|p| p.as_slice().iter().copied())
        .collect();
    let raw_s0 = {
        let cslot = client.conns[ch.0].as_ref().unwrap();
        let slot = *cslot.h3.stream_map.get(&s0).unwrap();
        cslot.h3.streams.get(slot).unwrap().stream_id
    };
    client
        .quic_conn_mut(ch)
        .unwrap()
        .send_stream(raw_s0)
        .write(&trailer_wire)
        .unwrap();
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Server has s0 parked in blocked_streams with blocked_header_block = Some(..).
    {
        let sh3 = server.h3_conn(sh).unwrap();
        assert_eq!(sh3.blocked_streams.len(), 1);
        let slot = *sh3.stream_map.get(&s0).unwrap();
        assert!(
            sh3.streams
                .get(slot)
                .unwrap()
                .blocked_header_block
                .is_some()
        );
    }

    // 3. Server starts a streaming response (end_stream = false -> !fully_closed) and calls
    //    stop_recv(H3ErrorCode::NoError).
    server
        .send_response(
            sh,
            now,
            s0,
            &ResponseHead::new(200).with_version(Version::Http3),
            false,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    server
        .stop_recv(sh, now, s0, H3ErrorCode::NoError, &mut s_ev, &mut s_tx)
        .unwrap();

    // Even with local_finished == false (!fully_closed), blocked_header_block is cleared and s0
    // is unlinked from blocked_streams immediately.
    {
        let sh3 = server.h3_conn(sh).unwrap();
        assert!(sh3.blocked_streams.is_empty());
        let slot = *sh3.stream_map.get(&s0).unwrap();
        let st = sh3.streams.get(slot).unwrap();
        assert!(!st.local_finished);
        assert!(st.blocked_header_block.is_none());
    }

    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Client received STOP_SENDING(H3_NO_ERROR) AND QPACK StreamCancellation(s0) on the decoder
    // stream, releasing s0's dynamic table reference on client.qpack_enc!
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::SendStopped {
                stream_id,
                raw_code: 0x0100,
                ..
            },
            ..
        } if *stream_id == s0
    )));

    // 4. Flush the delayed QPACK encoder bytes for s0 AND open a new blocked stream s4 with a
    //    second 245-byte dynamic header (evicting s0's 245-byte entry out of the 256-byte table).
    let qenc_uni = client.h3_conn(ch).unwrap().local_qpack_enc.unwrap();
    client
        .quic_conn_mut(ch)
        .unwrap()
        .send_stream(qenc_uni)
        .write(&held_qenc_bytes)
        .unwrap();
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(
        !s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::Trailers { stream_id, .. },
                ..
            } if *stream_id == s0
        )),
        "cancelled blocked trailers on s0 must never fire after stop_recv"
    );

    let val_b = "b".repeat(200);
    let mut s4_qenc_bytes = Vec::new();
    let raw_s4 = client
        .quic_conn_mut(ch)
        .unwrap()
        .streams()
        .open(Dir::Bi)
        .unwrap();
    let s4: u64 = raw_s4.into();
    let mut req4 = make_h3_request(Method::Get, "/");
    req4.headers.push(
        HeaderName::from_static("x-evicted-ok!").unwrap(),
        HeaderValue::from_bytes(val_b.as_bytes()).unwrap(),
    );
    let hblock4 = {
        let cslot = client.conns[ch.0].as_mut().unwrap();
        cslot
            .h3
            .qpack_enc
            .encode_request(s4, &req4, &mut s4_qenc_bytes)
    };
    assert!(
        !s4_qenc_bytes.is_empty(),
        "StreamCancellation on s0 must free 245-byte entry ref so s4 evicts it and inserts dynamically"
    );
    let mut chain4 = PieceChain::empty();
    fenc.encode_headers(hblock4, &mut chain4).unwrap();
    let wire4: Vec<u8> = chain4
        .iter()
        .flat_map(|p| p.as_slice().iter().copied())
        .collect();
    {
        let q = client.quic_conn_mut(ch).unwrap();
        q.send_stream(raw_s4).write(&wire4).unwrap();
        q.send_stream(raw_s4).finish().unwrap();
    }
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert_eq!(server.h3_conn(sh).unwrap().blocked_streams.len(), 1);
    assert!(!s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ConnectionClosed { .. },
            ..
        }
    )));

    // Deliver s4's QPACK encoder bytes -> s4 unblocks cleanly!
    client
        .quic_conn_mut(ch)
        .unwrap()
        .send_stream(qenc_uni)
        .write(&s4_qenc_bytes)
        .unwrap();
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::RequestHeaders { stream_id, head },
            ..
        } if *stream_id == s4
            && head.headers.get_str("x-evicted-ok!").map(HeaderValue::as_str) == Some(val_b.as_str())
    )));
}

#[test]
fn stop_recv_after_finished_response_sends_stop_sending_and_removes_stream() {
    let (mut client, mut server, client_cfg) =
        make_quic_pair(H3Config::default(), H3Config::default());
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();
    c_ev.clear();
    s_ev.clear();

    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/reject"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert_eq!(server.h3_conn(sh).unwrap().active_stream_count(), 1);

    // Server sends complete early 413 response (local_finished = true, recv_finished = false).
    server
        .send_response(
            sh,
            now,
            s0,
            &ResponseHead::new(413).with_version(Version::Http3),
            false,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    server
        .send_data(
            sh,
            now,
            s0,
            PieceChain::single(Piece::from_static(b"too-large")),
            true,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    assert_eq!(server.h3_conn(sh).unwrap().active_stream_count(), 1);

    // Calling stop_recv(H3_NO_ERROR) marks recv_finished, sends STOP_SENDING, and removes stream.
    server
        .stop_recv(sh, now, s0, H3ErrorCode::NoError, &mut s_ev, &mut s_tx)
        .unwrap();
    assert_eq!(server.h3_conn(sh).unwrap().active_stream_count(), 0);

    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::ResponseHeaders { stream_id, head },
            ..
        } if *stream_id == s0 && head.status == 413
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamFinished { stream_id },
            ..
        } if *stream_id == s0
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::SendStopped {
                stream_id,
                raw_code,
                ..
            },
            ..
        } if *stream_id == s0 && *raw_code == H3ErrorCode::NoError as u64
    )));
    assert_eq!(client.h3_conn(ch).unwrap().active_stream_count(), 0);
}

#[test]
fn reset_stream_emits_qpack_stream_cancellation_and_unpins_dynamic_table() {
    let cfg = H3Config {
        qpack_max_table_capacity: 256,
        qpack_blocked_streams: 1,
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();
    c_ev.clear();
    s_ev.clear();

    // Open s0 (end_stream = false) so server accepts it.
    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/reset-me"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert_eq!(server.h3_conn(sh).unwrap().active_stream_count(), 1);

    // Pin a 245-byte dynamic entry on s0 in client.qpack_enc (holding back encoder bytes so
    // server never decodes or acknowledges the trailer section).
    let val_a = "a".repeat(200);
    let mut held_qenc_bytes = Vec::new();
    let mut tr = HeaderList::new();
    tr.push(
        HeaderName::from_static("x-dyn-pinned!").unwrap(),
        HeaderValue::from_bytes(val_a.as_bytes()).unwrap(),
    );
    let _tblock = {
        let cslot = client.conns[ch.0].as_mut().unwrap();
        cslot
            .h3
            .qpack_enc
            .encode_trailers(s0, &tr, &mut held_qenc_bytes)
    };
    assert!(!held_qenc_bytes.is_empty());

    // Server calls reset_stream on s0 while !recv_finished -> must emit QPACK StreamCancellation.
    server
        .reset_stream(
            sh,
            now,
            s0,
            H3ErrorCode::RequestCanceled,
            &mut s_ev,
            &mut s_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Flush the held encoder bytes so decoder insert count advances, then verify client.qpack_enc
    // unpinned s0's 245-byte entry and can evict it to insert a second 245-byte entry on s4.
    let qenc_uni = client.h3_conn(ch).unwrap().local_qpack_enc.unwrap();
    client
        .quic_conn_mut(ch)
        .unwrap()
        .send_stream(qenc_uni)
        .write(&held_qenc_bytes)
        .unwrap();
    client.drive_connection(ch, now, 1, &mut c_ev, &mut c_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    let val_b = "b".repeat(200);
    let mut req4 = make_h3_request(Method::Get, "/after-reset");
    req4.headers.push(
        HeaderName::from_static("x-evicted-ok!").unwrap(),
        HeaderValue::from_bytes(val_b.as_bytes()).unwrap(),
    );
    let mut s4_qenc_bytes = Vec::new();
    {
        let cslot = client.conns[ch.0].as_mut().unwrap();
        let _ = cslot
            .h3
            .qpack_enc
            .encode_request(4, &req4, &mut s4_qenc_bytes);
    }
    assert!(
        !s4_qenc_bytes.is_empty(),
        "reset_stream must emit QPACK StreamCancellation to unpin s0's 245-byte entry"
    );
}

#[test]
fn reset_bidi_stream_emits_qpack_stream_cancellation_and_unpins_dynamic_table() {
    let client_cfg_h3 = H3Config {
        qpack_max_table_capacity: 256,
        qpack_blocked_streams: 1,
        ..H3Config::default()
    };
    let server_cfg_h3 = H3Config {
        qpack_max_table_capacity: 256,
        qpack_blocked_streams: 1,
        max_body_bytes: 4,
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(client_cfg_h3, server_cfg_h3);
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    c_ev.clear();
    s_ev.clear();

    // Open s0 (end_stream = false).
    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/over-limit"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Queue DATA (8 bytes > max_body_bytes = 4) followed by trailers referencing a 245-byte
    // dynamic entry on s0. Server's drain_bidi_parser calls reset_bidi_stream(ExcessiveLoad) on
    // DATA before ever decoding the trailers, so only StreamCancellation can unpin the entry.
    client
        .send_data(
            ch,
            now,
            s0,
            PieceChain::single(Piece::from_static(b"12345678")),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    let val_a = "a".repeat(200);
    let mut tr = HeaderList::new();
    tr.push(
        HeaderName::from_static("x-dyn-trailer").unwrap(),
        HeaderValue::from_bytes(val_a.as_bytes()).unwrap(),
    );
    client
        .send_trailers(ch, now, s0, &tr, &mut c_ev, &mut c_tx)
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamReset {
                stream_id,
                raw_code,
                ..
            },
            ..
        } if *stream_id == s0 && *raw_code == H3ErrorCode::ExcessiveLoad as u64
    )));

    // Client's QpackEncoder must have received StreamCancellation(s0) and unpinned the 245-byte
    // dynamic entry so stream 4 can evict it and insert a new dynamic entry.
    let val_b = "b".repeat(200);
    let mut req4 = make_h3_request(Method::Get, "/after-bidi-reset");
    req4.headers.push(
        HeaderName::from_static("x-evicted-ok!").unwrap(),
        HeaderValue::from_bytes(val_b.as_bytes()).unwrap(),
    );
    let mut s4_qenc_bytes = Vec::new();
    {
        let cslot = client.conns[ch.0].as_mut().unwrap();
        let _ = cslot
            .h3
            .qpack_enc
            .encode_request(4, &req4, &mut s4_qenc_bytes);
    }
    assert!(
        !s4_qenc_bytes.is_empty(),
        "reset_bidi_stream must emit QPACK StreamCancellation to unpin s0's 245-byte entry"
    );
}

#[test]
fn client_goaway_abort_resets_quic_stream_and_emits_qpack_stream_cancellation() {
    let cfg = H3Config {
        qpack_max_table_capacity: 256,
        qpack_blocked_streams: 1,
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();
    c_ev.clear();
    s_ev.clear();

    // Open s0 (complete request) and s4 (unfinished upload: end_stream = false).
    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Get, "/keep"),
            true,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    let s4 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Post, "/abort-on-goaway"),
            false,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert_eq!(s0, 0);
    assert_eq!(s4, 4);
    c_ev.clear();
    s_ev.clear();

    // Pin a 245-byte dynamic entry on s4 inside server.qpack_enc (simulating an unacknowledged
    // response field section on s4) and send GOAWAY(4) on the server control stream.
    let val_a = "a".repeat(200);
    let mut resp4 = ResponseHead::new(200).with_version(Version::Http3);
    resp4.headers.push(
        HeaderName::from_static("x-srv-pinned!").unwrap(),
        HeaderValue::from_bytes(val_a.as_bytes()).unwrap(),
    );
    let mut srv_qenc_bytes = Vec::new();
    {
        let sslot = server.conns[sh.0].as_mut().unwrap();
        let _ = sslot
            .h3
            .qpack_enc
            .encode_response(s4, &resp4, &mut srv_qenc_bytes);
        let _ = sslot
            .h3
            .frame_enc
            .encode_goaway(4, &mut sslot.h3.local_control_out);
        sslot.h3.flush_critical_streams(&mut sslot.quic);
    }
    assert!(!srv_qenc_bytes.is_empty());
    server.drive_connection(sh, now, 1, &mut s_ev, &mut s_tx);
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );

    // Client aborted s4 as guaranteed_unprocessed and kept s0 active.
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H3EndpointEvent::H3 {
            event: H3Event::StreamReset {
                stream_id,
                error: ProtocolError::RefusedStream,
                guaranteed_unprocessed: true,
                ..
            },
            ..
        } if *stream_id == s4
    )));
    assert_eq!(client.h3_conn(ch).unwrap().active_stream_count(), 1);

    // Server observed QUIC RESET_STREAM / STOP_SENDING(H3_REQUEST_CANCELED) on s4 from client's
    // GOAWAY abort.
    assert!(
        s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::StreamReset {
                    stream_id,
                    raw_code,
                    ..
                } | H3Event::SendStopped {
                    stream_id,
                    raw_code,
                    ..
                },
                ..
            } if *stream_id == s4 && *raw_code == H3ErrorCode::RequestCanceled as u64
        )),
        "client GOAWAY abort must reset/stop underlying QUIC stream s4 with RequestCanceled: {s_ev:?}"
    );
    assert_eq!(server.h3_conn(sh).unwrap().active_stream_count(), 1);

    // Server's QpackEncoder received StreamCancellation(s4) on client's QPACK decoder stream,
    // unpinning s4's 245-byte entry so a subsequent 245-byte dynamic response on s0 can evict it.
    let val_b = "b".repeat(200);
    let mut resp0 = ResponseHead::new(200).with_version(Version::Http3);
    resp0.headers.push(
        HeaderName::from_static("x-evicted-ok!").unwrap(),
        HeaderValue::from_bytes(val_b.as_bytes()).unwrap(),
    );
    let mut s0_qenc_bytes = Vec::new();
    {
        let sslot = server.conns[sh.0].as_mut().unwrap();
        let _ = sslot
            .h3
            .qpack_enc
            .encode_response(s0, &resp0, &mut s0_qenc_bytes);
    }
    assert!(
        !s0_qenc_bytes.is_empty(),
        "client GOAWAY abort must emit QPACK StreamCancellation to unpin s4's 245-byte entry"
    );
}

#[test]
fn server_phase2_goaway_rejection_emits_qpack_stream_cancellation_and_unpins_dynamic_table() {
    let cfg = H3Config {
        qpack_max_table_capacity: 256,
        qpack_blocked_streams: 1,
        ..H3Config::default()
    };
    let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
    let mut now = Instant::now();
    let mut c_tx = Vec::new();
    let mut s_tx = Vec::new();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    let ch = client
        .connect(
            now,
            client_cfg,
            SERVER_ADDR,
            "localhost",
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    let sh = s_ev
        .iter()
        .find_map(|e| match e {
            H3EndpointEvent::Connected { handle } => Some(*handle),
            _ => None,
        })
        .unwrap();
    c_ev.clear();
    s_ev.clear();

    // Accept s0 on server so Phase 2 GOAWAY freezes reject_ge_id = 4.
    let s0 = client
        .open_request(
            ch,
            now,
            &make_h3_request(Method::Get, "/before-goaway"),
            true,
            &mut c_ev,
            &mut c_tx,
        )
        .unwrap();
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert_eq!(s0, 0);
    c_ev.clear();
    s_ev.clear();

    // Server enters Phase 2 GOAWAY (reject_ge_id = 4) before client receives the GOAWAY packet.
    server.start_graceful_shutdown(now, &mut s_ev, &mut s_tx);
    let reject_ge = server.finalize_graceful_shutdown(sh, now, &mut s_ev, &mut s_tx);
    assert_eq!(reject_ge, Some(4));

    // Client races a new stream s4 carrying a 245-byte dynamic table entry (pinning the 256-byte
    // dynamic table on client.qpack_enc).
    let val_a = "a".repeat(200);
    let mut req4 = make_h3_request(Method::Get, "/raced-after-goaway");
    req4.headers.push(
        HeaderName::from_static("x-dyn-raced!!").unwrap(),
        HeaderValue::from_bytes(val_a.as_bytes()).unwrap(),
    );
    let s4 = client
        .open_request(ch, now, &req4, true, &mut c_ev, &mut c_tx)
        .unwrap();
    assert_eq!(s4, 4);

    // Pump UDP: server rejects s4 in Phase 2 GOAWAY and sends QPACK StreamCancellation(4) on
    // server.local_qpack_dec -> client.peer_qpack_dec.
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut c_tx,
        &mut s_tx,
        &mut c_ev,
        &mut s_ev,
        None,
        false,
    );
    assert!(
        !s_ev.iter().any(|e| matches!(
            e,
            H3EndpointEvent::H3 {
                event: H3Event::RequestHeaders { stream_id, .. },
                ..
            } if *stream_id == s4
        )),
        "server Phase 2 GOAWAY must reject s4 without emitting RequestHeaders"
    );

    // Client's QpackEncoder received StreamCancellation(4) from server and unpinned s4's
    // 245-byte entry so a second 245-byte dynamic header can evict it.
    let val_b = "b".repeat(200);
    let mut req8 = make_h3_request(Method::Get, "/after-phase2-reject");
    req8.headers.push(
        HeaderName::from_static("x-evicted-ok!").unwrap(),
        HeaderValue::from_bytes(val_b.as_bytes()).unwrap(),
    );
    let mut s8_qenc_bytes = Vec::new();
    {
        let cslot = client.conns[ch.0].as_mut().unwrap();
        let _ = cslot
            .h3
            .qpack_enc
            .encode_request(8, &req8, &mut s8_qenc_bytes);
    }
    assert!(
        !s8_qenc_bytes.is_empty(),
        "server Phase 2 GOAWAY rejection must emit QPACK StreamCancellation to unpin s4's entry"
    );
}

#[test]
fn stream_cancellation_suppressed_when_recv_finished_or_dynamic_table_disabled() {
    // Helper that feeds raw server transmits into client's QUIC connection without running
    // client.h3.handle_stream_event, then asserts zero bytes arrived on client's peer_qpack_dec.
    fn deliver_raw_to_client_quic(
        client: &mut H3EndpointCore,
        ch: quinn_proto::ConnectionHandle,
        now: Instant,
        s_tx: &mut Vec<H3Transmit>,
    ) {
        let mut resp = Vec::new();
        for tx in s_tx.drain(..) {
            let mut offset = 0usize;
            let stride = tx.segment_size.unwrap_or(tx.payload.len()).max(1);
            while offset < tx.payload.len() {
                let end = (offset + stride).min(tx.payload.len());
                let mut dg = BytesMut::with_capacity(end - offset);
                dg.extend_from_slice(&tx.payload[offset..end]);
                resp.clear();
                if let Some(DatagramEvent::ConnectionEvent(h, cev)) =
                    client
                        .endpoint
                        .handle(now, SERVER_ADDR, None, None, dg, &mut resp)
                    && h == ch
                    && let Some(slot) = client.conns.get_mut(ch.0).and_then(Option::as_mut)
                {
                    slot.quic.handle_event(cev);
                }
                offset = end;
            }
        }
    }

    // 1. Dynamic table enabled (256 B), but peer already sent FIN (recv_finished == true):
    //    reset_stream and stop_recv must NOT emit QPACK StreamCancellation.
    {
        let cfg = H3Config {
            qpack_max_table_capacity: 256,
            qpack_blocked_streams: 1,
            ..H3Config::default()
        };
        let (mut client, mut server, client_cfg) = make_quic_pair(cfg.clone(), cfg);
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .unwrap();

        // Send s0 and s4 with end_stream = true so server marks recv_finished = true on both.
        let s0 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Get, "/done-0"),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        let s4 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Get, "/done-4"),
                true,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let peer_qpack_dec = client.h3_conn(ch).unwrap().peer_qpack_dec.unwrap();

        // Pin a 245-byte entry on s0 in client.qpack_enc; if StreamCancellation(s0) were wrongly
        // emitted, this entry would be unpinned.
        let val_a = "a".repeat(200);
        let mut tr = HeaderList::new();
        tr.push(
            HeaderName::from_static("x-stay-pinned").unwrap(),
            HeaderValue::from_bytes(val_a.as_bytes()).unwrap(),
        );
        let mut pin_bytes = Vec::new();
        {
            let cslot = client.conns[ch.0].as_mut().unwrap();
            let _ = cslot.h3.qpack_enc.encode_trailers(s0, &tr, &mut pin_bytes);
        }
        assert!(!pin_bytes.is_empty());

        // Server calls reset_stream on s0 and stop_recv on s4 while recv_finished == true.
        server
            .reset_stream(
                sh,
                now,
                s0,
                H3ErrorCode::RequestCanceled,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        server
            .stop_recv(sh, now, s4, H3ErrorCode::NoError, &mut s_ev, &mut s_tx)
            .unwrap();
        deliver_raw_to_client_quic(&mut client, ch, now, &mut s_tx);

        // Zero bytes may arrive on client's peer QPACK decoder stream.
        let read_res = {
            let q = client.quic_conn_mut(ch).unwrap();
            let mut rs = q.recv_stream(peer_qpack_dec);
            rs.read(true).unwrap().next(64)
        };
        assert!(
            matches!(read_res, Err(ReadError::Blocked)),
            "expected zero QPACK decoder bytes when recv_finished == true, got {read_res:?}"
        );

        // Verify client.qpack_enc still has s0's 245-byte entry pinned.
        let val_b = "b".repeat(200);
        let mut req8 = make_h3_request(Method::Get, "/still-pinned");
        req8.headers.push(
            HeaderName::from_static("x-cannot-evict").unwrap(),
            HeaderValue::from_bytes(val_b.as_bytes()).unwrap(),
        );
        let mut s8_qenc_bytes = Vec::new();
        {
            let cslot = client.conns[ch.0].as_mut().unwrap();
            let _ = cslot
                .h3
                .qpack_enc
                .encode_request(8, &req8, &mut s8_qenc_bytes);
        }
        assert!(
            s8_qenc_bytes.is_empty(),
            "s0 entry must remain pinned because no StreamCancellation was emitted"
        );
    }

    // 2. Dynamic table disabled (qpack_max_table_capacity == 0) with recv_finished == false:
    //    reset_stream, stop_recv, and reset_bidi_stream must NOT write to the QPACK decoder stream.
    {
        let client_h3_cfg = H3Config::default();
        let server_h3_cfg = H3Config {
            max_body_bytes: 4,
            ..H3Config::default()
        };
        assert_eq!(server_h3_cfg.qpack_max_table_capacity, 0);
        let (mut client, mut server, client_cfg) = make_quic_pair(client_h3_cfg, server_h3_cfg);
        let mut now = Instant::now();
        let mut c_tx = Vec::new();
        let mut s_tx = Vec::new();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();

        let ch = client
            .connect(
                now,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let sh = s_ev
            .iter()
            .find_map(|e| match e {
                H3EndpointEvent::Connected { handle } => Some(*handle),
                _ => None,
            })
            .unwrap();

        // Open s0, s4, s8 with end_stream = false (recv_finished == false).
        let s0 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Post, "/no-dyn-0"),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        let s4 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Post, "/no-dyn-4"),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        let s8 = client
            .open_request(
                ch,
                now,
                &make_h3_request(Method::Post, "/no-dyn-8"),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        pump_udp(
            &mut client,
            &mut server,
            &mut now,
            &mut c_tx,
            &mut s_tx,
            &mut c_ev,
            &mut s_ev,
            None,
            false,
        );
        let peer_qpack_dec = client.h3_conn(ch).unwrap().peer_qpack_dec.unwrap();

        // Trigger reset_stream (s0), stop_recv (s4), and reset_bidi_stream via max_body_bytes (s8).
        server
            .reset_stream(
                sh,
                now,
                s0,
                H3ErrorCode::RequestCanceled,
                &mut s_ev,
                &mut s_tx,
            )
            .unwrap();
        server
            .stop_recv(sh, now, s4, H3ErrorCode::NoError, &mut s_ev, &mut s_tx)
            .unwrap();
        client
            .send_data(
                ch,
                now,
                s8,
                PieceChain::single(Piece::from_static(b"12345678")),
                false,
                &mut c_ev,
                &mut c_tx,
            )
            .unwrap();
        // Deliver client's oversized DATA on s8 to server so server triggers reset_bidi_stream.
        for tx in c_tx.drain(..) {
            let mut dg = BytesMut::from(tx.payload.as_ref());
            let _ = &mut dg;
            server.handle_datagram(now, CLIENT_ADDR, None, None, dg, &mut s_ev, &mut s_tx);
        }
        deliver_raw_to_client_quic(&mut client, ch, now, &mut s_tx);

        // Zero bytes may arrive on client's peer QPACK decoder stream.
        let read_res = {
            let q = client.quic_conn_mut(ch).unwrap();
            let mut rs = q.recv_stream(peer_qpack_dec);
            rs.read(true).unwrap().next(64)
        };
        assert!(
            matches!(read_res, Err(ReadError::Blocked)),
            "expected zero QPACK decoder bytes when qpack_max_table_capacity == 0, got {read_res:?}"
        );
    }
}

#[test]
fn bounded_h3_stream_index_reuses_capacity_during_stream_churn() {
    use super::{H3Conn, H3Stream};
    use quinn_proto::{Side, StreamId};

    const LIMIT: u64 = 64;
    let config = H3Config {
        max_tracked_streams: Some(LIMIT as usize),
        ..H3Config::default()
    };
    let mut conn = H3Conn::new(H3Role::Client, config.clone()).unwrap();
    let capacity = conn.stream_map.capacity();
    let stream_id = |idx| StreamId::new(Side::Client, Dir::Bi, idx);
    for index in 0..2048 {
        if index >= LIMIT {
            conn.remove_stream(stream_id(index - LIMIT));
        }
        assert!(conn.reserve_stream_slot());
        let id = stream_id(index);
        let stream = H3Stream::new(
            id,
            config.frame_parser_config(),
            config.initial_stream_recv_credit_bytes,
            false,
            false,
        );
        let slot = conn.streams.insert(stream).ok().unwrap();
        conn.stream_map.insert(u64::from(id), slot);
        assert!(conn.stream_map.capacity() <= capacity);
        assert_eq!(conn.stream_map.get(&u64::from(id)), Some(&slot));
    }
    assert_eq!(conn.stream_map.len(), LIMIT as usize);
    assert!(!conn.reserve_stream_slot());
}
