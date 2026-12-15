use std::num::NonZeroU32;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_data_structures::queues::MpscQueue;

use crate::error::ProtocolError;
use crate::frame::{ControlEvent, ShardWake, StreamCredit, StreamToken};
use crate::message::{
    Authority, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, ResponseHead,
    Scheme, Version,
};
use crate::piece::{Piece, PieceChain};

use super::frame::{
    CLIENT_PREFACE, Frame, FrameEncoder, FrameFlags, FrameHeader, FrameParser, FrameParserConfig,
    FrameType, H2ErrorCode, MAX_STREAM_ID, Setting, SettingId,
};
use super::{
    DEFAULT_INITIAL_WINDOW_SIZE, H2Config, H2ConfigError, H2Conn, H2Event, H2FloodConfig, H2Role,
    H2StreamState, MAX_WINDOW_SIZE,
};

fn drain_wire(conn: &mut H2Conn, max_bytes: usize) -> Vec<u8> {
    let mut out = PieceChain::empty();
    while conn.has_pending_write() {
        let n = conn.poll_write(&mut out, max_bytes);
        if n == 0 {
            break;
        }
    }
    let mut bytes = Vec::with_capacity(out.len_bytes());
    for seg in out.iter() {
        bytes.extend_from_slice(seg.as_slice());
    }
    bytes
}

fn pump_pair(
    client: &mut H2Conn,
    server: &mut H2Conn,
    client_events: &mut Vec<H2Event>,
    server_events: &mut Vec<H2Event>,
    chunk_size: usize,
) {
    for _ in 0..512 {
        let mut progressed = false;
        if client.has_pending_write() {
            let bytes = drain_wire(client, 65_536);
            if !bytes.is_empty() {
                progressed = true;
                let step = if chunk_size == 0 {
                    bytes.len()
                } else {
                    chunk_size
                };
                for chunk in bytes.chunks(step) {
                    server
                        .feed(Piece::from(chunk.to_vec()), server_events)
                        .expect("server feed ok");
                }
            }
        }
        if server.has_pending_write() {
            let bytes = drain_wire(server, 65_536);
            if !bytes.is_empty() {
                progressed = true;
                let step = if chunk_size == 0 {
                    bytes.len()
                } else {
                    chunk_size
                };
                for chunk in bytes.chunks(step) {
                    client
                        .feed(Piece::from(chunk.to_vec()), client_events)
                        .expect("client feed ok");
                }
            }
        }
        if !progressed {
            break;
        }
    }
}

fn make_request(method: Method, path: &'static str) -> RequestHead {
    RequestHead::new(method, Piece::from_static(path.as_bytes()))
        .with_version(Version::Http2)
        .with_scheme(Scheme::Https)
        .with_authority(Authority::parse_static("example.com").unwrap())
}

fn parse_all_frames(wire: &[u8]) -> Vec<Frame> {
    let slice = if wire.starts_with(CLIENT_PREFACE) {
        &wire[CLIENT_PREFACE.len()..]
    } else {
        wire
    };
    let mut parser = FrameParser::new(FrameParserConfig::default()).unwrap();
    parser.push(Piece::from(slice.to_vec()));
    let mut out = Vec::new();
    while let Some(f) = parser.next_frame().unwrap() {
        out.push(f);
    }
    out
}

#[derive(Debug, Default)]
struct CountingWake(AtomicUsize);
impl ShardWake for CountingWake {
    fn wake(&self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn role_and_stream_state_discriminants_and_config_validation() {
    for r in [H2Role::Client, H2Role::Server] {
        assert_eq!(H2Role::from_u8(r as u8), Some(r));
    }
    assert_eq!(H2Role::from_u8(2), None);

    for s in [
        H2StreamState::Idle,
        H2StreamState::Open,
        H2StreamState::HalfClosedLocal,
        H2StreamState::HalfClosedRemote,
        H2StreamState::Closed,
    ] {
        assert_eq!(H2StreamState::from_u8(s as u8), Some(s));
    }
    assert_eq!(H2StreamState::from_u8(5), None);

    assert_eq!(
        H2Conn::new(
            H2Role::Server,
            H2Config {
                max_concurrent_streams: 0,
                ..H2Config::default()
            }
        )
        .unwrap_err(),
        H2ConfigError::InvalidMaxConcurrentStreams(0)
    );
    assert_eq!(
        H2Conn::new(
            H2Role::Server,
            H2Config {
                initial_stream_window_bytes: MAX_WINDOW_SIZE + 1,
                ..H2Config::default()
            }
        )
        .unwrap_err(),
        H2ConfigError::InvalidInitialStreamWindow(MAX_WINDOW_SIZE + 1)
    );
    assert_eq!(
        H2Conn::new(
            H2Role::Server,
            H2Config {
                fair_quantum_bytes: 0,
                ..H2Config::default()
            }
        )
        .unwrap_err(),
        H2ConfigError::ZeroFairQuantumBytes
    );
}

#[test]
fn client_server_loopback_unary_bidi_trailers_interim_and_head() {
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();

    // Handshake.
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
    assert!(c_ev.contains(&H2Event::SettingsAcknowledged));
    assert!(s_ev.contains(&H2Event::SettingsAcknowledged));
    c_ev.clear();
    s_ev.clear();

    // 1. Unary GET + 100 Continue interim + 200 response with body + trailers.
    let s1 = client
        .open_request(&make_request(Method::Get, "/unary"), true)
        .unwrap();
    assert_eq!(s1, 1);

    // 2. Bidi POST with streaming request body + request trailers.
    let s3 = client
        .open_request(&make_request(Method::Post, "/bidi"), false)
        .unwrap();
    assert_eq!(s3, 3);
    client
        .send_data(
            s3,
            PieceChain::single(Piece::from_static(b"req-chunk")),
            false,
        )
        .unwrap();
    let mut req_trailers = HeaderList::new();
    req_trailers.push(
        HeaderName::from_static("x-req-checksum").unwrap(),
        HeaderValue::from_static("ok").unwrap(),
    );
    client.send_trailers(s3, &req_trailers).unwrap();

    // 3. HEAD request (response has Content-Length: 9999 but 0 body bytes).
    let s5 = client
        .open_request(&make_request(Method::Head, "/meta"), true)
        .unwrap();
    assert_eq!(s5, 5);

    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // Server answers s1 with 100 interim, 200 final, body, and trailers.
    server
        .send_interim_response(s1, &ResponseHead::new(100).with_version(Version::Http2))
        .unwrap();
    server
        .send_response(
            s1,
            &ResponseHead::new(200).with_version(Version::Http2),
            false,
        )
        .unwrap();
    server
        .send_data(
            s1,
            PieceChain::single(Piece::from_static(b"resp-body")),
            false,
        )
        .unwrap();
    let mut resp_trailers = HeaderList::new();
    resp_trailers.push(
        HeaderName::from_static("grpc-status").unwrap(),
        HeaderValue::from_static("0").unwrap(),
    );
    server.send_trailers(s1, &resp_trailers).unwrap();

    // Server answers s3 (bidi) with 200 + echoed body.
    server
        .send_response(
            s3,
            &ResponseHead::new(200).with_version(Version::Http2),
            false,
        )
        .unwrap();
    server
        .send_data(
            s3,
            PieceChain::single(Piece::from_static(b"bidi-done")),
            true,
        )
        .unwrap();

    // Server answers s5 (HEAD) with Content-Length: 9999 and no body.
    let mut head_resp = ResponseHead::new(200).with_version(Version::Http2);
    head_resp.headers.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("9999").unwrap(),
    );
    server.send_response(s5, &head_resp, true).unwrap();

    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // Verify client received 100 interim, 200 response, body, trailers, bidi, and HEAD cleanly.
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H2Event::InterimResponse { stream_id: 1, head } if head.status == 100
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H2Event::Trailers { stream_id: 1, trailers }
        if trailers.get_str("grpc-status").map(HeaderValue::as_str) == Some("0")
    )));
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H2Event::ResponseHeaders { stream_id: 5, head, end_stream: true }
        if head.status == 200
    )));
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H2Event::Trailers { stream_id: 3, trailers }
        if trailers.get_str("x-req-checksum").map(HeaderValue::as_str) == Some("ok")
    )));
    assert_eq!(client.active_stream_count(), 0);
    assert_eq!(server.active_stream_count(), 0);
}

#[test]
fn signed_negative_send_window_pauses_and_resumes_on_window_update() {
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // Client opens stream 1 and sends 40,000 bytes (stream send_window becomes 65_535 - 40_000 = 25_535).
    let sid = client
        .open_request(&make_request(Method::Post, "/stream"), false)
        .unwrap();
    client
        .send_data(
            sid,
            PieceChain::single(Piece::from(vec![b'x'; 40_000])),
            false,
        )
        .unwrap();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
    assert_eq!(client.stream_send_window(sid), Some(25_535));

    // Peer reduces SETTINGS_INITIAL_WINDOW_SIZE from 65_535 to 10_000 (delta = -55_535).
    // Stream 1's send_window MUST become negative: 25_535 - 55_535 = -30_000!
    let mut enc = FrameEncoder::new();
    let mut settings_wire = PieceChain::empty();
    enc.encode_settings(
        &[Setting::known(SettingId::InitialWindowSize, 10_000)],
        &mut settings_wire,
    )
    .unwrap();
    for seg in settings_wire.iter() {
        client.feed(seg.clone(), &mut c_ev).unwrap();
    }
    assert_eq!(client.stream_send_window(sid), Some(-30_000));

    // Queue more DATA on stream 1: must NOT be emitted while send_window <= 0 (only SETTINGS ACK goes out).
    client
        .send_data(
            sid,
            PieceChain::single(Piece::from_static(b"blocked")),
            true,
        )
        .unwrap();
    let wire_while_neg = drain_wire(&mut client, 65_536);
    let frames_while_neg = parse_all_frames(&wire_while_neg);
    assert!(
        frames_while_neg
            .iter()
            .all(|f| !matches!(f, Frame::Data { .. })),
        "DATA must stay paused while send_window is negative"
    );

    // Peer sends WINDOW_UPDATE(sid, 30_000) -> send_window reaches 0 (still paused!).
    let mut wu = PieceChain::empty();
    enc.encode_window_update(sid, 30_000, &mut wu).unwrap();
    for seg in wu.iter() {
        client.feed(seg.clone(), &mut c_ev).unwrap();
    }
    assert_eq!(client.stream_send_window(sid), Some(0));
    assert!(!client.has_pending_write());

    // Peer sends WINDOW_UPDATE(sid, 100) -> send_window becomes +100 -> stream re-links and sends!
    wu.clear();
    enc.encode_window_update(sid, 100, &mut wu).unwrap();
    for seg in wu.iter() {
        client.feed(seg.clone(), &mut c_ev).unwrap();
    }
    assert_eq!(client.stream_send_window(sid), Some(100));
    let resumed = drain_wire(&mut client, 65_536);
    let resumed_frames = parse_all_frames(&resumed);
    assert!(resumed_frames.iter().any(|f| matches!(
        f,
        Frame::Data { stream_id: 1, end_stream: true, payload, .. } if payload.as_slice() == b"blocked"
    )));
}

#[test]
fn window_update_zero_and_overflow_raise_protocol_and_flow_control_errors() {
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    // Raw WINDOW_UPDATE(0, 0) -> connection PROTOCOL_ERROR.
    let mut raw_wu0 = FrameHeader {
        length: 4,
        frame_type: FrameType::WindowUpdate as u8,
        flags: FrameFlags::EMPTY,
        stream_id: 0,
    }
    .encode()
    .to_vec();
    raw_wu0.extend_from_slice(&0u32.to_be_bytes());
    wire.push(Piece::from(raw_wu0));
    let mut err = None;
    for seg in wire.iter() {
        if let Err(e) = server.feed(seg.clone(), &mut s_ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::ProtocolError);

    // Connection WINDOW_UPDATE overflow > i32::MAX -> FLOW_CONTROL_ERROR.
    let mut server2 = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut s2_ev = Vec::new();
    let mut wire2 = PieceChain::empty();
    enc.encode_preface(&mut wire2);
    enc.encode_settings(&[], &mut wire2).unwrap();
    enc.encode_window_update(0, MAX_WINDOW_SIZE, &mut wire2)
        .unwrap();
    let mut err2 = None;
    for seg in wire2.iter() {
        if let Err(e) = server2.feed(seg.clone(), &mut s2_ev) {
            err2 = Some(e);
            break;
        }
    }
    assert_eq!(err2.unwrap().code, H2ErrorCode::FlowControlError);
}

#[test]
fn paused_sibling_stream_never_starves_healthy_stream_and_recycle_wakes_it() {
    let cfg = H2Config {
        initial_stream_window_bytes: 32_768,
        stream_window_update_threshold: 16_384,
        conn_recv_window_bytes: 65_535,
        conn_window_update_threshold: 16_384,
        ..H2Config::default()
    };
    let mut client = H2Conn::new(H2Role::Client, cfg).unwrap();
    let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // Open stream 1 (paused consumer: never calls credit_stream_recv yet) and stream 3 (active).
    let s1 = client
        .open_request(&make_request(Method::Post, "/paused"), false)
        .unwrap();
    let s3 = client
        .open_request(&make_request(Method::Post, "/fast"), false)
        .unwrap();

    // Attach a StreamCredit to stream 1 to exercise cross-worker recycle wakeup too.
    let control = MpscQueue::<ControlEvent>::with_pool(16, 4);
    let ctrl_tx = control.producer();
    let mut ctrl_rx = control.consumer();
    let wake = Arc::new(CountingWake::default());
    let credit = Arc::new(StreamCredit::new(
        StreamToken::new(0, s1),
        NonZeroU32::new(16_384).unwrap(),
        ctrl_tx,
        Some(wake.clone()),
    ));

    // Exhaust stream 1's entire 32 KiB stream window and leave 4 KiB queued behind it.
    client
        .send_data(
            s1,
            PieceChain::single(Piece::from(vec![b'p'; 36_864])),
            false,
        )
        .unwrap();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
    assert!(server.attach_stream_credit(s1, credit.clone()));
    assert_eq!(client.stream_send_window(s1), Some(0));

    // While stream 1 stays paused at window 0, send 256 KiB on stream 3 (4x the 64 KiB conn window!).
    let mut s3_received = 0usize;
    for _ in 0..16 {
        client
            .send_data(
                s3,
                PieceChain::single(Piece::from(vec![b'f'; 16_384])),
                false,
            )
            .unwrap();
        s_ev.clear();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        for ev in &s_ev {
            if let H2Event::Data {
                stream_id: 3, data, ..
            } = ev
            {
                s3_received += data.len();
                server.credit_stream_recv(s3, data.len() as u32);
            }
        }
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
    }
    assert_eq!(s3_received, 256 * 1024);
    assert_eq!(client.stream_send_window(s1), Some(0));

    // Now worker recycles stream 1's 32 KiB -> triggers ControlEvent + ShardWake -> drain_stream_credit resumes s1!
    credit.credit(32_768);
    assert_eq!(wake.0.load(Ordering::Relaxed), 1);
    assert_eq!(
        ctrl_rx.poll(),
        Some(ControlEvent::StreamCreditReplenished {
            token: StreamToken::new(0, s1),
        })
    );
    assert_eq!(server.drain_stream_credit(s1), 32_768);
    s_ev.clear();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H2Event::Data { stream_id: 1, data, .. } if data.len() == 4096
    )));
}

#[test]
fn padded_data_immediately_credits_padding_without_leaking_window() {
    let cfg = H2Config {
        initial_stream_window_bytes: 1000,
        stream_window_update_threshold: 100,
        conn_recv_window_bytes: DEFAULT_INITIAL_WINDOW_SIZE,
        conn_window_update_threshold: 100,
        ..H2Config::default()
    };
    let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    // Acknowledge server opening SETTINGS so the custom 1000-byte stream window is active.
    enc.encode_settings_ack(&mut wire);
    let hblock = hpack.encode_request(&make_request(Method::Post, "/pad"));
    enc.encode_headers(1, hblock, false, 16_384, &mut wire)
        .unwrap();

    // Send a PADDED DATA frame with 10 bytes payload + 150 bytes padding (1 + 150 = 151 pad bytes >= 100 threshold).
    let mut padded_frame = FrameHeader {
        length: 1 + 10 + 150,
        frame_type: FrameType::Data as u8,
        flags: FrameFlags::PADDED,
        stream_id: 1,
    }
    .encode()
    .to_vec();
    padded_frame.push(150);
    padded_frame.extend_from_slice(b"0123456789");
    padded_frame.extend_from_slice(&[0u8; 150]);
    wire.push(Piece::from(padded_frame));

    for seg in wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let out = drain_wire(&mut server, 65_536);
    let frames = parse_all_frames(&out);

    // Stream window update MUST immediately credit the 151 padding bytes (not the 10 unconsumed payload bytes).
    assert!(frames.iter().any(|f| matches!(
        f,
        Frame::WindowUpdate {
            stream_id: 1,
            increment: 151
        }
    )));
    // Stream recv window is now 1000 - 161 + 151 = 990 (only the 10 unconsumed payload bytes outstanding).
    assert_eq!(server.stream_recv_window(1), Some(990));
}

#[test]
fn content_length_mismatch_resets_stream_without_delivering_completion() {
    for (declared_cl, actual_body) in [("10", b"short".as_slice()), ("3", b"too-long".as_slice())] {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
        s_ev.clear();

        let mut req = make_request(Method::Post, "/cl");
        req.headers.push(
            KnownHeader::ContentLength,
            HeaderValue::from_static(declared_cl).unwrap(),
        );
        let sid = client.open_request(&req, false).unwrap();
        client
            .send_data(
                sid,
                PieceChain::single(Piece::from(actual_body.to_vec())),
                true,
            )
            .unwrap();

        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

        assert!(
            s_ev.iter().any(|e| matches!(
                e,
                H2Event::StreamReset {
                    stream_id: 1,
                    error: ProtocolError::ProtocolViolation,
                    ..
                }
            )),
            "cl={declared_cl} body_len={} must reset stream",
            actual_body.len()
        );
        assert!(
            !s_ev.iter().any(|e| matches!(
                e,
                H2Event::Data {
                    stream_id: 1,
                    end_stream: true,
                    ..
                }
            )),
            "mismatched content-length must never deliver completion"
        );
    }
}

#[test]
fn client_refuses_push_promise_with_goaway_protocol_error() {
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    // Verify client opening SETTINGS explicitly sets SETTINGS_ENABLE_PUSH = 0.
    let open_wire = drain_wire(&mut client, 65_536);
    let open_frames = parse_all_frames(&open_wire);
    assert!(open_frames.iter().any(|f| matches!(
        f,
        Frame::Settings { ack: false, entries }
        if entries.contains(&Setting::known(SettingId::EnablePush, 0))
    )));

    let mut enc = FrameEncoder::new();
    let mut server_wire = PieceChain::empty();
    enc.encode_settings(&[], &mut server_wire).unwrap();
    enc.encode_push_promise(1, 2, Piece::from_static(b"\x82"), true, &mut server_wire)
        .unwrap();

    let mut err = None;
    for seg in server_wire.iter() {
        if let Err(e) = client.feed(seg.clone(), &mut c_ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::ProtocolError);
    let goaway_frames = parse_all_frames(&drain_wire(&mut client, 65_536));
    assert!(goaway_frames.iter().any(|f| matches!(
        f,
        Frame::GoAway { error_code, .. } if *error_code == H2ErrorCode::ProtocolError as u32
    )));
}

#[test]
fn flood_budgets_trigger_goaway_enhance_your_calm() {
    let cfg = H2Config {
        flood: H2FloodConfig {
            max_rapid_resets: 2,
            max_ping_frames: 2,
            max_settings_frames: 2,
            max_empty_data_frames: 2,
            max_priority_frames: 2,
        },
        ..H2Config::default()
    };
    let mut enc = FrameEncoder::new();

    // 1. PING flood.
    let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut ev = Vec::new();
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    for i in 0..3u8 {
        enc.encode_ping(false, [i; 8], &mut wire);
    }
    let mut err = None;
    for seg in wire.iter() {
        if let Err(e) = srv.feed(seg.clone(), &mut ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

    // 2. SETTINGS flood (initial + 2 = 3 > 2).
    let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    for _ in 0..3 {
        enc.encode_settings(&[], &mut wire).unwrap();
    }
    let mut err = None;
    for seg in wire.iter() {
        if let Err(e) = srv.feed(seg.clone(), &mut ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

    // 3. PRIORITY flood.
    let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    for _ in 0..3 {
        enc.encode_priority(
            1,
            super::frame::PrioritySpec {
                exclusive: false,
                stream_dependency: 0,
                weight: 16,
            },
            &mut wire,
        )
        .unwrap();
    }
    let mut err = None;
    for seg in wire.iter() {
        if let Err(e) = srv.feed(seg.clone(), &mut ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

    // 4. Empty DATA flood.
    let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    let hb = hpack.encode_request(&make_request(Method::Post, "/empty"));
    enc.encode_headers(1, hb, false, 16_384, &mut wire).unwrap();
    for _ in 0..3 {
        enc.encode_data(1, PieceChain::empty(), false, &mut wire)
            .unwrap();
    }
    let mut err = None;
    for seg in wire.iter() {
        if let Err(e) = srv.feed(seg.clone(), &mut ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);

    // 5. Rapid-reset flood.
    let mut srv = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    for idx in 0..3u32 {
        let sid = 1 + idx * 2;
        let hb = hpack.encode_request(&make_request(Method::Get, "/reset"));
        enc.encode_headers(sid, hb, true, 16_384, &mut wire)
            .unwrap();
        enc.encode_rst_stream(sid, H2ErrorCode::Cancel as u32, &mut wire)
            .unwrap();
    }
    let mut err = None;
    for seg in wire.iter() {
        if let Err(e) = srv.feed(seg.clone(), &mut ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::EnhanceYourCalm);
    let goaway = parse_all_frames(&drain_wire(&mut srv, 65_536));
    assert!(goaway.iter().any(|f| matches!(
        f,
        Frame::GoAway { error_code, .. } if *error_code == H2ErrorCode::EnhanceYourCalm as u32
    )));
}

#[test]
fn two_phase_graceful_goaway_drains_and_refuses_higher_streams() {
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // Client opens stream 1 before shutdown.
    let s1 = client
        .open_request(&make_request(Method::Get, "/before"), true)
        .unwrap();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // Server initiates two-phase graceful GOAWAY -> Phase 1 sends GOAWAY(MAX_STREAM_ID) + PING.
    server.start_graceful_shutdown();
    let phase1_wire = drain_wire(&mut server, 65_536);
    let phase1_frames = parse_all_frames(&phase1_wire);
    assert!(phase1_frames.iter().any(|f| matches!(
        f,
        Frame::GoAway {
            last_stream_id,
            error_code: 0,
            ..
        } if *last_stream_id == MAX_STREAM_ID
    )));
    let ping_opaque = phase1_frames
        .iter()
        .find_map(|f| match f {
            Frame::Ping { ack: false, opaque } => Some(*opaque),
            _ => None,
        })
        .expect("phase 1 must emit PING");

    // Feed phase 1 to client -> client replies with PING ACK.
    client.feed(Piece::from(phase1_wire), &mut c_ev).unwrap();
    let ack_wire = drain_wire(&mut client, 65_536);
    let ack_frames = parse_all_frames(&ack_wire);
    assert!(ack_frames.iter().any(|f| matches!(
        f,
        Frame::Ping { ack: true, opaque } if *opaque == ping_opaque
    )));

    // Feed PING ACK to server -> Phase 2 sends final GOAWAY(last_stream_id = 1).
    server.feed(Piece::from(ack_wire), &mut s_ev).unwrap();
    let phase2_wire = drain_wire(&mut server, 65_536);
    let phase2_frames = parse_all_frames(&phase2_wire);
    assert!(phase2_frames.iter().any(|f| matches!(
        f,
        Frame::GoAway {
            last_stream_id: 1,
            error_code: 0,
            ..
        }
    )));

    // A late client request on stream 3 (> 1) MUST be refused with RST_STREAM(REFUSED_STREAM).
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
    let mut late = PieceChain::empty();
    let hb = hpack.encode_request(&make_request(Method::Get, "/late"));
    enc.encode_headers(3, hb, true, 16_384, &mut late).unwrap();
    for seg in late.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let rst_frames = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(rst_frames.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 3, error_code }
        if *error_code == H2ErrorCode::RefusedStream as u32
    )));

    // Stream 1 still finishes cleanly and server reports drained.
    server
        .send_response(
            s1,
            &ResponseHead::new(200).with_version(Version::Http2),
            true,
        )
        .unwrap();
    let _ = drain_wire(&mut server, 65_536);
    assert!(server.is_drained());
}

#[test]
fn full_multiplexed_h2_transcript_is_1_byte_split_invariant() {
    let run_transcript = |chunk_size: usize| -> (Vec<H2Event>, Vec<H2Event>) {
        let cfg = H2Config {
            fair_quantum_bytes: 5,
            ..H2Config::default()
        };
        let mut client = H2Conn::new(H2Role::Client, cfg).unwrap();
        let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
        let mut c_ev = Vec::new();
        let mut s_ev = Vec::new();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, chunk_size);

        let s1 = client
            .open_request(&make_request(Method::Post, "/a"), false)
            .unwrap();
        let s3 = client
            .open_request(&make_request(Method::Post, "/b"), false)
            .unwrap();
        client
            .send_data(
                s1,
                PieceChain::single(Piece::from_static(b"aaaaaaaaaaaa")),
                true,
            )
            .unwrap();
        client
            .send_data(
                s3,
                PieceChain::single(Piece::from_static(b"bbbbbbbbbbbb")),
                true,
            )
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, chunk_size);

        server
            .send_response(
                s1,
                &ResponseHead::new(200).with_version(Version::Http2),
                false,
            )
            .unwrap();
        server
            .send_response(
                s3,
                &ResponseHead::new(201).with_version(Version::Http2),
                false,
            )
            .unwrap();
        server
            .send_data(
                s1,
                PieceChain::single(Piece::from_static(b"reply-one-payload")),
                true,
            )
            .unwrap();
        server
            .send_data(
                s3,
                PieceChain::single(Piece::from_static(b"reply-two-payload")),
                true,
            )
            .unwrap();
        pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, chunk_size);
        assert_eq!(client.active_stream_count(), 0);
        assert_eq!(server.active_stream_count(), 0);
        (c_ev, s_ev)
    };

    let (base_c, base_s) = run_transcript(0);
    for chunk_size in [1, 7, 31] {
        let (c, s) = run_transcript(chunk_size);
        assert_eq!(
            c, base_c,
            "client events differed at chunk_size={chunk_size}"
        );
        assert_eq!(
            s, base_s,
            "server events differed at chunk_size={chunk_size}"
        );
    }
}

#[test]
fn fair_quantum_round_robin_interleaves_concurrent_streams_and_handles_1_byte_poll_write() {
    let cfg = H2Config {
        fair_quantum_bytes: 4,
        ..H2Config::default()
    };
    let mut client = H2Conn::new(H2Role::Client, cfg).unwrap();
    let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    let s1 = client
        .open_request(&make_request(Method::Post, "/s1"), false)
        .unwrap();
    let s3 = client
        .open_request(&make_request(Method::Post, "/s3"), false)
        .unwrap();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    client
        .send_data(
            s1,
            PieceChain::single(Piece::from_static(b"AAAABBBBCCCC")),
            true,
        )
        .unwrap();
    client
        .send_data(
            s3,
            PieceChain::single(Piece::from_static(b"111122223333")),
            true,
        )
        .unwrap();

    let wire = drain_wire(&mut client, 65_536);
    let frames = parse_all_frames(&wire);
    let data_order: Vec<(u32, Vec<u8>)> = frames
        .into_iter()
        .filter_map(|f| match f {
            Frame::Data {
                stream_id, payload, ..
            } => Some((stream_id, payload.as_slice().to_vec())),
            _ => None,
        })
        .collect();
    assert_eq!(
        data_order,
        vec![
            (1, b"AAAA".to_vec()),
            (3, b"1111".to_vec()),
            (1, b"BBBB".to_vec()),
            (3, b"2222".to_vec()),
            (1, b"CCCC".to_vec()),
            (3, b"3333".to_vec()),
        ]
    );

    // Also verify 1-byte poll_write staging never corrupts framing across a full request.
    let s5 = client
        .open_request(&make_request(Method::Post, "/tiny-budget"), false)
        .unwrap();
    client
        .send_data(
            s5,
            PieceChain::single(Piece::from_static(b"staged-1b-ok")),
            true,
        )
        .unwrap();
    let tiny_wire = drain_wire(&mut client, 1);
    s_ev.clear();
    server.feed(Piece::from(tiny_wire), &mut s_ev).unwrap();
    let mut s5_body = Vec::new();
    for ev in &s_ev {
        if let H2Event::Data {
            stream_id: 5, data, ..
        } = ev
        {
            s5_body.extend_from_slice(data.as_slice());
        }
    }
    assert_eq!(s5_body, b"staged-1b-ok");
}

#[test]
fn stream_window_update_zero_and_overflow_reset_only_target_stream() {
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    let s1 = client
        .open_request(&make_request(Method::Post, "/wu0"), false)
        .unwrap();
    let s3 = client
        .open_request(&make_request(Method::Post, "/overflow"), false)
        .unwrap();
    let s5 = client
        .open_request(&make_request(Method::Get, "/healthy"), true)
        .unwrap();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // Stream WINDOW_UPDATE(s1, 0) -> resets s1 with PROTOCOL_ERROR.
    let mut bad_wu0 = FrameHeader {
        length: 4,
        frame_type: FrameType::WindowUpdate as u8,
        flags: FrameFlags::EMPTY,
        stream_id: s1,
    }
    .encode()
    .to_vec();
    bad_wu0.extend_from_slice(&0u32.to_be_bytes());
    c_ev.clear();
    client.feed(Piece::from(bad_wu0), &mut c_ev).unwrap();
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H2Event::StreamReset {
            stream_id: 1,
            error: ProtocolError::ProtocolViolation,
            ..
        }
    )));

    // Stream WINDOW_UPDATE(s3, MAX_WINDOW_SIZE) -> overflows -> FLOW_CONTROL_ERROR.
    let mut enc = FrameEncoder::new();
    let mut over = PieceChain::empty();
    enc.encode_window_update(s3, MAX_WINDOW_SIZE, &mut over)
        .unwrap();
    c_ev.clear();
    for seg in over.iter() {
        client.feed(seg.clone(), &mut c_ev).unwrap();
    }
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H2Event::StreamReset {
            stream_id: 3,
            error: ProtocolError::FlowControlError,
            ..
        }
    )));

    // Sibling stream 5 stays healthy and completes cleanly.
    assert_eq!(
        client.stream_state(s5),
        Some(H2StreamState::HalfClosedLocal)
    );
    server
        .send_response(
            s5,
            &ResponseHead::new(200).with_version(Version::Http2),
            true,
        )
        .unwrap();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
    assert!(c_ev.iter().any(|e| matches!(
        e,
        H2Event::ResponseHeaders {
            stream_id: 5,
            end_stream: true,
            ..
        }
    )));
}

#[test]
fn settings_initial_window_size_overflow_fails_connection_with_flow_control_error() {
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    let s1 = client
        .open_request(&make_request(Method::Post, "/overflow-settings"), false)
        .unwrap();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    // First increase s1's window via WINDOW_UPDATE so its send_window is near i32::MAX.
    let mut enc = FrameEncoder::new();
    let mut wire = PieceChain::empty();
    enc.encode_window_update(s1, MAX_WINDOW_SIZE - 65_535, &mut wire)
        .unwrap();
    // Now increase peer SETTINGS_INITIAL_WINDOW_SIZE by +1 -> delta +1 overflows i32::MAX!
    enc.encode_settings(
        &[Setting::known(SettingId::InitialWindowSize, 65_536)],
        &mut wire,
    )
    .unwrap();

    let mut err = None;
    for seg in wire.iter() {
        if let Err(e) = client.feed(seg.clone(), &mut c_ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::FlowControlError);
}

#[test]
fn preface_mismatch_non_settings_first_frame_and_server_push_promise_fail_connection() {
    let mut srv = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut ev = Vec::new();
    let mut bad_preface = *CLIENT_PREFACE;
    bad_preface[10] = b'X';
    let err = srv
        .feed(Piece::from(bad_preface.to_vec()), &mut ev)
        .unwrap_err();
    assert_eq!(err.code, H2ErrorCode::ProtocolError);

    let mut srv2 = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut enc = FrameEncoder::new();
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_ping(false, [0; 8], &mut wire);
    let mut err2 = None;
    for seg in wire.iter() {
        if let Err(e) = srv2.feed(seg.clone(), &mut ev) {
            err2 = Some(e);
            break;
        }
    }
    assert_eq!(err2.unwrap().code, H2ErrorCode::ProtocolError);

    let mut srv3 = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut wire3 = PieceChain::empty();
    enc.encode_preface(&mut wire3);
    enc.encode_settings(&[], &mut wire3).unwrap();
    enc.encode_push_promise(1, 2, Piece::from_static(b"\x82"), true, &mut wire3)
        .unwrap();
    let mut err3 = None;
    for seg in wire3.iter() {
        if let Err(e) = srv3.feed(seg.clone(), &mut ev) {
            err3 = Some(e);
            break;
        }
    }
    assert_eq!(err3.unwrap().code, H2ErrorCode::ProtocolError);
}

#[test]
fn pre_flush_stream_reset_avoids_idle_rst_and_preserves_hpack_sync() {
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    let mut s_ev = Vec::new();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);

    let mut req1 = make_request(Method::Get, "/cancelled-before-wire");
    req1.headers.push(
        HeaderName::from_static("x-unique-cancelled").unwrap(),
        HeaderValue::from_static("never-sent").unwrap(),
    );
    let s1 = client.open_request(&req1, true).unwrap();
    // Cancel s1 BEFORE poll_write transmits its HEADERS: must NOT emit RST_STREAM on idle stream
    // and must NOT mutate HPACK dynamic table.
    client.reset_stream(s1, H2ErrorCode::Cancel).unwrap();

    let mut req3 = make_request(Method::Get, "/kept");
    req3.headers.push(
        HeaderName::from_static("x-kept").unwrap(),
        HeaderValue::from_static("still-valid").unwrap(),
    );
    let s3 = client.open_request(&req3, true).unwrap();
    assert_eq!(s3, 3);

    s_ev.clear();
    pump_pair(&mut client, &mut server, &mut c_ev, &mut s_ev, 0);
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H2Event::RequestHeaders { stream_id: 3, head, end_stream: true }
        if head.target.as_slice() == b"/kept"
            && head.headers.get_str("x-kept").map(HeaderValue::as_str) == Some("still-valid")
    )));
}

#[test]
fn post_goaway_phase2_in_flight_frames_for_refused_streams_are_ignored_cleanly() {
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    // Handshake + stream 1 open.
    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    enc.encode_settings_ack(&mut wire);
    let h1 = hpack.encode_request(&make_request(Method::Post, "/active"));
    enc.encode_headers(1, h1, false, 16_384, &mut wire).unwrap();
    for seg in wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);

    // Complete two-phase GOAWAY (final last_stream_id = 1).
    server.start_graceful_shutdown();
    let out1 = drain_wire(&mut server, 65_536);
    let ping_opaque = parse_all_frames(&out1)
        .into_iter()
        .find_map(|f| match f {
            Frame::Ping { ack: false, opaque } => Some(opaque),
            _ => None,
        })
        .expect("graceful shutdown PING");
    let mut ack_wire = PieceChain::empty();
    enc.encode_ping(true, ping_opaque, &mut ack_wire);
    for seg in ack_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);

    let conn_win_before = server.conn_recv_window();

    // Client had stream 3 in flight (HEADERS + DATA + WINDOW_UPDATE + trailers + RST_STREAM).
    let mut inflight = PieceChain::empty();
    let h3 = hpack.encode_request(&make_request(Method::Post, "/refused"));
    enc.encode_headers(3, h3, false, 16_384, &mut inflight)
        .unwrap();
    enc.encode_data(
        3,
        PieceChain::single(Piece::from_static(b"in-flight-body")),
        false,
        &mut inflight,
    )
    .unwrap();
    enc.encode_window_update(3, 1024, &mut inflight).unwrap();
    let trailers = HeaderList::new();
    let t3 = hpack.encode_trailers(&trailers);
    enc.encode_headers(3, t3, true, 16_384, &mut inflight)
        .unwrap();
    enc.encode_rst_stream(3, H2ErrorCode::Cancel as u32, &mut inflight)
        .unwrap();

    for seg in inflight.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    assert!(
        !server.is_closed(),
        "post-GOAWAY in-flight frames must not abort connection"
    );
    // Connection receive window MUST still account for the 14-byte DATA frame.
    assert_eq!(server.conn_recv_window(), conn_win_before - 14);

    // Stream 1 must remain healthy and able to finish.
    server
        .send_response(
            1,
            &ResponseHead::new(200).with_version(Version::Http2),
            true,
        )
        .unwrap();
    let mut finish1 = PieceChain::empty();
    enc.encode_data(1, PieceChain::empty(), true, &mut finish1)
        .unwrap();
    for seg in finish1.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);
    assert!(server.is_drained());
}

#[test]
fn rfc_default_hpack_and_stream_window_apply_until_opening_settings_acked() {
    let cfg = H2Config {
        max_hpack_table_bytes: 128,
        initial_stream_window_bytes: 1024,
        stream_window_update_threshold: 512,
        ..H2Config::default()
    };
    let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    // Client sends first-flight request using RFC default 4096-byte HPACK table and 4096-byte
    // DATA payload BEFORE acknowledging server's smaller opening SETTINGS.
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    let mut req = make_request(Method::Post, "/first-flight");
    req.headers.push(
        HeaderName::from_static("x-big-first-flight").unwrap(),
        HeaderValue::from_bytes(&vec![b'a'; 256]).unwrap(),
    );
    let h1 = hpack.encode_request(&req);
    let mut req2 = make_request(Method::Post, "/first-flight-2");
    req2.headers.push(
        HeaderName::from_static("x-big-first-flight").unwrap(),
        HeaderValue::from_bytes(&vec![b'a'; 256]).unwrap(),
    );
    let h3 = hpack.encode_request(&req2);

    let mut flight1 = PieceChain::empty();
    enc.encode_preface(&mut flight1);
    enc.encode_settings(&[], &mut flight1).unwrap();
    enc.encode_headers(1, h1, false, 16_384, &mut flight1)
        .unwrap();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from(vec![b'x'; 4096])),
        false,
        &mut flight1,
    )
    .unwrap();
    enc.encode_headers(3, h3, true, 16_384, &mut flight1)
        .unwrap();

    for seg in flight1.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    assert!(
        !server.is_closed(),
        "first-flight RFC-default HPACK and stream DATA must succeed before SETTINGS ACK"
    );
    assert_eq!(server.stream_recv_window(1), Some(65_535 - 4096));
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H2Event::RequestHeaders { stream_id: 3, head, .. }
        if head.headers.get_str("x-big-first-flight").map(|v| v.as_str().len()) == Some(256)
    )));

    // Now client acknowledges server's SETTINGS -> 1024-byte initial window delta applies to
    // existing stream 1 (making recv_window negative), and new stream 5 starts at 1024.
    let mut ack_and_s5 = PieceChain::empty();
    enc.encode_settings_ack(&mut ack_and_s5);
    hpack.update_max_table_size(128);
    let h5 = hpack.encode_request(&make_request(Method::Post, "/post-ack"));
    enc.encode_headers(5, h5, false, 16_384, &mut ack_and_s5)
        .unwrap();
    for seg in ack_and_s5.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    assert_eq!(server.stream_recv_window(1), Some(1024 - 4096));
    assert_eq!(server.stream_recv_window(5), Some(1024));

    // A legal 0-byte DATA(END_STREAM) on stream 1 with negative recv_window must succeed.
    let mut eos1 = PieceChain::empty();
    enc.encode_data(1, PieceChain::empty(), true, &mut eos1)
        .unwrap();
    for seg in eos1.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H2Event::Data {
            stream_id: 1,
            data,
            end_stream: true
        } if data.is_empty()
    )));

    // After SETTINGS ACK, a Dynamic Table Size Update > 128 MUST fail with COMPRESSION_ERROR.
    let mut bad_hpack = PieceChain::empty();
    // Raw HPACK Dynamic Table Size Update to 256 (exceeds acked 128).
    let mut bad_block = Vec::new();
    super::super::huffman::encode_prefix_int(0x20, 5, 256, &mut bad_block);
    enc.encode_headers(7, Piece::from(bad_block), true, 16_384, &mut bad_hpack)
        .unwrap();
    let mut err = None;
    for seg in bad_hpack.iter() {
        if let Err(e) = server.feed(seg.clone(), &mut s_ev) {
            err = Some(e);
            break;
        }
    }
    assert_eq!(err.unwrap().code, H2ErrorCode::CompressionError);
}

#[test]
fn client_rejects_non_empty_data_on_204_and_304_responses() {
    for status in [204u16, 304u16] {
        let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
        let mut c_ev = Vec::new();
        let _ = drain_wire(&mut client, 65_536);

        let sid = client
            .open_request(&make_request(Method::Get, "/no-body"), true)
            .unwrap();
        let _ = drain_wire(&mut client, 65_536);

        let mut enc = FrameEncoder::new();
        let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
        let mut wire = PieceChain::empty();
        enc.encode_settings(&[], &mut wire).unwrap();
        enc.encode_settings_ack(&mut wire);
        let rblock = hpack.encode_response(&ResponseHead::new(status).with_version(Version::Http2));
        enc.encode_headers(sid, rblock, false, 16_384, &mut wire)
            .unwrap();
        enc.encode_data(
            sid,
            PieceChain::single(Piece::from_static(b"forbidden-body")),
            true,
            &mut wire,
        )
        .unwrap();

        for seg in wire.iter() {
            client.feed(seg.clone(), &mut c_ev).unwrap();
        }
        assert!(
            c_ev.iter().any(|e| matches!(
                e,
                H2Event::StreamReset { stream_id, raw_code, .. }
                if *stream_id == sid && *raw_code == H2ErrorCode::ProtocolError as u32
            )),
            "status {status} with non-empty DATA must reset stream with PROTOCOL_ERROR"
        );
        assert!(
            !c_ev
                .iter()
                .any(|e| matches!(e, H2Event::Data { stream_id, .. } if *stream_id == sid)),
            "forbidden DATA for status {status} must not be delivered"
        );
    }
}

#[test]
fn client_rejects_enable_push_1_malformed_initial_priority_and_caps_window_update() {
    // 1. Server SETTINGS_ENABLE_PUSH = 1 rejected by client with PROTOCOL_ERROR.
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut wire = PieceChain::empty();
    enc.encode_settings(&[Setting::known(SettingId::EnablePush, 1)], &mut wire)
        .unwrap();
    let err = client
        .feed(wire.iter().next().unwrap().clone(), &mut ev)
        .unwrap_err();
    assert_eq!(err.code, H2ErrorCode::ProtocolError);

    // 2. Malformed PRIORITY (len != 5) during AwaitingPeerSettings fails with PROTOCOL_ERROR.
    let mut client2 = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut bad_prio = FrameHeader {
        length: 4,
        frame_type: FrameType::Priority as u8,
        flags: 0,
        stream_id: 1,
    }
    .encode()
    .to_vec();
    bad_prio.extend_from_slice(&[0u8; 4]);
    let err2 = client2.feed(Piece::from(bad_prio), &mut ev).unwrap_err();
    assert_eq!(err2.code, H2ErrorCode::ProtocolError);

    // 3. Duplicate/excess credit_stream_recv caps WINDOW_UPDATE at MAX_WINDOW_SIZE - recv_window.
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut s_ev = Vec::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);
    let mut w3 = PieceChain::empty();
    enc.encode_preface(&mut w3);
    enc.encode_settings(&[], &mut w3).unwrap();
    enc.encode_settings_ack(&mut w3);
    let h1 = hpack.encode_request(&make_request(Method::Post, "/cap"));
    enc.encode_headers(1, h1, false, 16_384, &mut w3).unwrap();
    for seg in w3.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);

    server.credit_stream_recv(1, u32::MAX);
    assert_eq!(server.stream_recv_window(1), Some(MAX_WINDOW_SIZE as i32));
    let out1 = drain_wire(&mut server, 65_536);
    let frames1 = parse_all_frames(&out1);
    assert!(frames1.iter().any(|f| matches!(
        f,
        Frame::WindowUpdate { stream_id: 1, increment }
        if *increment == MAX_WINDOW_SIZE - DEFAULT_INITIAL_WINDOW_SIZE
    )));

    // Calling credit_stream_recv again at MAX_WINDOW_SIZE must emit NO WINDOW_UPDATE.
    server.credit_stream_recv(1, u32::MAX);
    assert_eq!(server.stream_recv_window(1), Some(MAX_WINDOW_SIZE as i32));
    let out2 = drain_wire(&mut server, 65_536);
    assert!(out2.is_empty());
}

#[test]
fn stop_recv_after_response_ignores_raced_data_and_trailers_preserving_hpack_and_siblings() {
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    // Handshake + open stream 1 (end_stream = false) and sibling stream 3 (end_stream = false).
    let mut open_wire = PieceChain::empty();
    enc.encode_preface(&mut open_wire);
    enc.encode_settings(&[], &mut open_wire).unwrap();
    enc.encode_settings_ack(&mut open_wire);
    let h1 = hpack.encode_request(&make_request(Method::Post, "/stream-1"));
    enc.encode_headers(1, h1, false, 16_384, &mut open_wire)
        .unwrap();
    let h3 = hpack.encode_request(&make_request(Method::Post, "/stream-3"));
    enc.encode_headers(3, h3, false, 16_384, &mut open_wire)
        .unwrap();
    for seg in open_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);
    s_ev.clear();

    // Server answers stream 1 early (500 + body + END_STREAM) and calls stop_recv_after_response.
    server
        .send_response(
            1,
            &ResponseHead::new(500).with_version(Version::Http2),
            false,
        )
        .unwrap();
    server
        .send_data(
            1,
            PieceChain::single(Piece::from_static(b"early-err")),
            true,
        )
        .unwrap();
    server.stop_recv_after_response(1, H2ErrorCode::NoError);
    let early_out = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(early_out.iter().any(|f| matches!(
        f,
        Frame::Data {
            stream_id: 1,
            end_stream: true,
            ..
        }
    )));
    assert!(early_out.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 1, error_code }
        if *error_code == H2ErrorCode::NoError as u32
    )));
    assert_eq!(server.active_stream_ids(), vec![3]);

    // Raced client DATA(end_stream = false) + trailing HEADERS(end_stream = true) on stream 1
    // (inserting a dynamic HPACK entry) arrive before client sees RST_STREAM(NO_ERROR).
    let mut trailers = HeaderList::new();
    trailers.push(
        HeaderName::from_static("x-raced-dyn").unwrap(),
        HeaderValue::from_static("synced-across-reset").unwrap(),
    );
    let tblock = hpack.encode_trailers(&trailers);
    let mut raced_wire = PieceChain::empty();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"in-flight-body")),
        false,
        &mut raced_wire,
    )
    .unwrap();
    enc.encode_headers(1, tblock, true, 16_384, &mut raced_wire)
        .unwrap();
    for seg in raced_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    assert!(
        s_ev.is_empty(),
        "raced frames on locally reset stream must emit no events"
    );
    let reaction = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(
        !reaction
            .iter()
            .any(|f| matches!(f, Frame::RstStream { .. } | Frame::GoAway { .. })),
        "raced DATA and trailing HEADERS(END_STREAM) must emit neither RST_STREAM(STREAM_CLOSED) nor GOAWAY, got {reaction:?}"
    );

    // Subsequent stream 5 reuses the HPACK dynamic table entry from stream 1's raced trailers,
    // and sibling stream 3 finishes normally.
    let mut req5 = make_request(Method::Get, "/after-raced-trailers");
    req5.headers.push(
        HeaderName::from_static("x-raced-dyn").unwrap(),
        HeaderValue::from_static("synced-across-reset").unwrap(),
    );
    let h5 = hpack.encode_request(&req5);
    let mut next_wire = PieceChain::empty();
    enc.encode_headers(5, h5, true, 16_384, &mut next_wire)
        .unwrap();
    enc.encode_data(
        3,
        PieceChain::single(Piece::from_static(b"sibling-ok")),
        true,
        &mut next_wire,
    )
    .unwrap();
    for seg in next_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H2Event::RequestHeaders { stream_id: 5, head, end_stream: true }
        if head.headers.get_str("x-raced-dyn").map(HeaderValue::as_str) == Some("synced-across-reset")
    )));
    assert!(s_ev.iter().any(|e| matches!(
        e,
        H2Event::Data { stream_id: 3, data, end_stream: true }
        if data.as_slice() == b"sibling-ok"
    )));
    server
        .send_response(
            3,
            &ResponseHead::new(200).with_version(Version::Http2),
            true,
        )
        .unwrap();
    server
        .send_response(
            5,
            &ResponseHead::new(200).with_version(Version::Http2),
            true,
        )
        .unwrap();
    let _ = drain_wire(&mut server, 65_536);
    assert!(server.active_stream_ids().is_empty());

    // Once stream 1's END_STREAM retired it from locally_reset_peer_open, any further DATA on
    // stream 1 is rejected with RST_STREAM(STREAM_CLOSED).
    let mut post_eos = PieceChain::empty();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"illegal")),
        false,
        &mut post_eos,
    )
    .unwrap();
    for seg in post_eos.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let post_eos_frames = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(post_eos_frames.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 1, error_code }
        if *error_code == H2ErrorCode::StreamClosed as u32
    )));
}

#[test]
fn stop_recv_after_response_emits_rst_after_immediate_headers_and_flow_control_queued_data() {
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    // Handshake with client InitialWindowSize = 0 so DATA frames queue behind flow control.
    let mut init_wire = PieceChain::empty();
    enc.encode_preface(&mut init_wire);
    enc.encode_settings(
        &[Setting::known(SettingId::InitialWindowSize, 0)],
        &mut init_wire,
    )
    .unwrap();
    enc.encode_settings_ack(&mut init_wire);
    for sid in [1u32, 3, 5] {
        let h = hpack.encode_request(&make_request(Method::Post, "/upload"));
        enc.encode_headers(sid, h, false, 16_384, &mut init_wire)
            .unwrap();
    }
    for seg in init_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);
    s_ev.clear();

    // Stream 1: immediate HEADERS(END_STREAM) with stop_recv_after_response called before flush.
    server
        .send_response(
            1,
            &ResponseHead::new(401).with_version(Version::Http2),
            true,
        )
        .unwrap();
    server.stop_recv_after_response(1, H2ErrorCode::NoError);
    let out1 = parse_all_frames(&drain_wire(&mut server, 65_536));
    let hdr_pos = out1
        .iter()
        .position(|f| {
            matches!(
                f,
                Frame::Headers {
                    stream_id: 1,
                    end_stream: true,
                    ..
                }
            )
        })
        .expect("stream 1 HEADERS(END_STREAM)");
    let rst_pos = out1
        .iter()
        .position(|f| {
            matches!(
                f,
                Frame::RstStream { stream_id: 1, error_code }
                if *error_code == H2ErrorCode::NoError as u32
            )
        })
        .expect("stream 1 RST_STREAM(NO_ERROR)");
    assert!(
        hdr_pos < rst_pos,
        "RST_STREAM(NO_ERROR) must follow HEADERS(END_STREAM): {out1:?}"
    );
    assert!(server.stream_state(1).is_none());

    // Stream 3: HEADERS(END_STREAM) already flushed via poll_write BEFORE stop_recv_after_response.
    server
        .send_response(
            3,
            &ResponseHead::new(401).with_version(Version::Http2),
            true,
        )
        .unwrap();
    let out3_hdr = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(out3_hdr.iter().any(|f| matches!(
        f,
        Frame::Headers {
            stream_id: 3,
            end_stream: true,
            ..
        }
    )));
    assert_eq!(server.stream_state(3), Some(H2StreamState::HalfClosedLocal));
    server.stop_recv_after_response(3, H2ErrorCode::NoError);
    let out3_rst = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(out3_rst.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 3, error_code }
        if *error_code == H2ErrorCode::NoError as u32
    )));
    assert!(server.stream_state(3).is_none());

    // Stream 5: DATA(END_STREAM) queued behind peer InitialWindowSize = 0.
    server
        .send_response(
            5,
            &ResponseHead::new(413).with_version(Version::Http2),
            false,
        )
        .unwrap();
    server
        .send_data(
            5,
            PieceChain::single(Piece::from_static(b"too-large")),
            true,
        )
        .unwrap();
    server.stop_recv_after_response(5, H2ErrorCode::NoError);
    let out5_hdr = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(out5_hdr.iter().any(|f| matches!(
        f,
        Frame::Headers {
            stream_id: 5,
            end_stream: false,
            ..
        }
    )));
    assert!(
        !out5_hdr
            .iter()
            .any(|f| matches!(f, Frame::RstStream { stream_id: 5, .. })),
        "RST_STREAM must not be emitted while DATA(END_STREAM) is still blocked by flow control"
    );
    assert_eq!(server.active_stream_ids(), vec![5]);

    // Peer opens stream 5 send window -> DATA(END_STREAM) emits strictly before RST_STREAM(NO_ERROR).
    let mut wu_wire = PieceChain::empty();
    enc.encode_window_update(5, 64, &mut wu_wire).unwrap();
    for seg in wu_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let out5_data = parse_all_frames(&drain_wire(&mut server, 65_536));
    let data_pos = out5_data
        .iter()
        .position(|f| {
            matches!(
                f,
                Frame::Data {
                    stream_id: 5,
                    end_stream: true,
                    ..
                }
            )
        })
        .expect("stream 5 DATA(END_STREAM)");
    let rst5_pos = out5_data
        .iter()
        .position(|f| {
            matches!(
                f,
                Frame::RstStream { stream_id: 5, error_code }
                if *error_code == H2ErrorCode::NoError as u32
            )
        })
        .expect("stream 5 RST_STREAM(NO_ERROR)");
    assert!(
        data_pos < rst5_pos,
        "RST_STREAM(NO_ERROR) must follow DATA(END_STREAM): {out5_data:?}"
    );
    assert!(server.active_stream_ids().is_empty());

    // Finalizing graceful shutdown drains immediately because no HalfClosedLocal streams remain.
    server.finalize_graceful_shutdown();
    let _ = drain_wire(&mut server, 65_536);
    assert!(server.is_drained());

    // In-flight peer DATA on stream 5 is ignored cleanly until peer END_STREAM.
    let mut raced = PieceChain::empty();
    enc.encode_data(
        5,
        PieceChain::single(Piece::from_static(b"in-flight")),
        false,
        &mut raced,
    )
    .unwrap();
    enc.encode_data(5, PieceChain::empty(), true, &mut raced)
        .unwrap();
    for seg in raced.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let raced_out = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(
        !raced_out
            .iter()
            .any(|f| matches!(f, Frame::RstStream { .. } | Frame::GoAway { .. })),
        "in-flight DATA until END_STREAM must be ignored cleanly: {raced_out:?}"
    );
    assert!(!server.is_locally_reset_peer_open(5));
}

#[test]
fn reset_active_stream_on_data_end_stream_does_not_record_locally_reset_peer_open() {
    let cfg = H2Config {
        max_body_bytes: 4,
        ..H2Config::default()
    };
    let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    let mut open_wire = PieceChain::empty();
    enc.encode_preface(&mut open_wire);
    enc.encode_settings(&[], &mut open_wire).unwrap();
    enc.encode_settings_ack(&mut open_wire);
    // Stream 1: Content-Length: 10, will send 2 bytes with END_STREAM (content-length mismatch).
    let mut req1 = make_request(Method::Post, "/cl-mismatch");
    req1.headers.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("10").unwrap(),
    );
    let h1 = hpack.encode_request(&req1);
    enc.encode_headers(1, h1, false, 16_384, &mut open_wire)
        .unwrap();
    // Stream 3: no Content-Length, will send 8 bytes with END_STREAM (exceeds max_body_bytes = 4).
    let h3 = hpack.encode_request(&make_request(Method::Post, "/over-max"));
    enc.encode_headers(3, h3, false, 16_384, &mut open_wire)
        .unwrap();
    for seg in open_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);
    s_ev.clear();

    // Trigger both stream-level resets with DATA(end_stream = true).
    let mut bad_wire = PieceChain::empty();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"hi")),
        true,
        &mut bad_wire,
    )
    .unwrap();
    enc.encode_data(
        3,
        PieceChain::single(Piece::from_static(b"12345678")),
        true,
        &mut bad_wire,
    )
    .unwrap();
    for seg in bad_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let rst_frames = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(rst_frames.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 1, error_code }
        if *error_code == H2ErrorCode::ProtocolError as u32
    )));
    assert!(rst_frames.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 3, error_code }
        if *error_code == H2ErrorCode::EnhanceYourCalm as u32
    )));
    assert!(
        !server.is_locally_reset_peer_open(1),
        "DATA(END_STREAM) reset must not record stream 1 in locally_reset_peer_open"
    );
    assert!(
        !server.is_locally_reset_peer_open(3),
        "DATA(END_STREAM) reset must not record stream 3 in locally_reset_peer_open"
    );

    // Subsequent DATA frames on streams 1 and 3 must be rejected with STREAM_CLOSED.
    let mut post_wire = PieceChain::empty();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"late")),
        false,
        &mut post_wire,
    )
    .unwrap();
    enc.encode_data(
        3,
        PieceChain::single(Piece::from_static(b"late")),
        false,
        &mut post_wire,
    )
    .unwrap();
    for seg in post_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let closed_frames = parse_all_frames(&drain_wire(&mut server, 65_536));
    for sid in [1u32, 3] {
        assert!(
            closed_frames.iter().any(|f| matches!(
                f,
                Frame::RstStream { stream_id, error_code }
                if *stream_id == sid && *error_code == H2ErrorCode::StreamClosed as u32
            )),
            "post-END_STREAM DATA on stream {sid} must emit RST_STREAM(STREAM_CLOSED): {closed_frames:?}"
        );
    }
}

#[test]
fn reset_active_stream_on_headers_end_stream_does_not_record_locally_reset_peer_open() {
    // 1. Server side: invalid trailers and trailer Content-Length mismatch with END_STREAM.
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    let mut open_wire = PieceChain::empty();
    enc.encode_preface(&mut open_wire);
    enc.encode_settings(&[], &mut open_wire).unwrap();
    enc.encode_settings_ack(&mut open_wire);
    let h1 = hpack.encode_request(&make_request(Method::Post, "/bad-trailers"));
    enc.encode_headers(1, h1, false, 16_384, &mut open_wire)
        .unwrap();
    let mut req3 = make_request(Method::Post, "/trailer-cl-mismatch");
    req3.headers.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("10").unwrap(),
    );
    let h3 = hpack.encode_request(&req3);
    enc.encode_headers(3, h3, false, 16_384, &mut open_wire)
        .unwrap();
    for seg in open_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);
    s_ev.clear();

    // Stream 1: invalid trailers (pseudo-header `:status` is forbidden in trailers) with END_STREAM.
    let bad_trailer_block = hpack.encode_response(&ResponseHead::new(200));
    // Stream 3: valid trailers with END_STREAM, but 0 body bytes received vs Content-Length: 10.
    let mut ok_trailers = HeaderList::new();
    ok_trailers.push(
        HeaderName::from_static("x-tail").unwrap(),
        HeaderValue::from_static("1").unwrap(),
    );
    let cl_trailer_block = hpack.encode_trailers(&ok_trailers);

    let mut tr_wire = PieceChain::empty();
    enc.encode_headers(1, bad_trailer_block, true, 16_384, &mut tr_wire)
        .unwrap();
    enc.encode_headers(3, cl_trailer_block, true, 16_384, &mut tr_wire)
        .unwrap();
    for seg in tr_wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);
    assert!(!server.is_locally_reset_peer_open(1));
    assert!(!server.is_locally_reset_peer_open(3));

    // Subsequent DATA on stream 1 -> RST_STREAM(STREAM_CLOSED).
    let mut late_data = PieceChain::empty();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"after-eos")),
        false,
        &mut late_data,
    )
    .unwrap();
    for seg in late_data.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let data_reply = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(data_reply.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 1, error_code }
        if *error_code == H2ErrorCode::StreamClosed as u32
    )));

    // Subsequent HEADERS(END_STREAM) on stream 3 -> connection error STREAM_CLOSED.
    let extra_trailer = hpack.encode_trailers(&ok_trailers);
    let mut late_hdr = PieceChain::empty();
    enc.encode_headers(3, extra_trailer, true, 16_384, &mut late_hdr)
        .unwrap();
    let mut conn_err = None;
    for seg in late_hdr.iter() {
        if let Err(err) = server.feed(seg.clone(), &mut s_ev) {
            conn_err = Some(err);
            break;
        }
    }
    assert_eq!(
        conn_err.map(|e| e.code),
        Some(H2ErrorCode::StreamClosed),
        "post-END_STREAM HEADERS on stream 3 must fail connection with STREAM_CLOSED"
    );

    // 2. Client side: 1xx response with END_STREAM and final response END_STREAM with Content-Length != 0.
    let mut client = H2Conn::new(H2Role::Client, H2Config::default()).unwrap();
    let mut c_ev = Vec::new();
    let s1 = client
        .open_request(&make_request(Method::Get, "/interim-eos"), true)
        .unwrap();
    let s3 = client
        .open_request(&make_request(Method::Get, "/cl-eos"), true)
        .unwrap();
    let _ = drain_wire(&mut client, 65_536);

    let mut srv_hpack = super::hpack::HpackEncoder::new(4096, 4096);
    let mut srv_wire = PieceChain::empty();
    enc.encode_settings(&[], &mut srv_wire).unwrap();
    enc.encode_settings_ack(&mut srv_wire);
    let h_103 = srv_hpack.encode_response(&ResponseHead::new(103));
    enc.encode_headers(s1, h_103, true, 16_384, &mut srv_wire)
        .unwrap();
    let mut r_200 = ResponseHead::new(200);
    r_200.headers.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("5").unwrap(),
    );
    let h_200 = srv_hpack.encode_response(&r_200);
    enc.encode_headers(s3, h_200, true, 16_384, &mut srv_wire)
        .unwrap();
    for seg in srv_wire.iter() {
        client.feed(seg.clone(), &mut c_ev).unwrap();
    }
    let _ = drain_wire(&mut client, 65_536);
    assert!(!client.is_locally_reset_peer_open(s1));
    assert!(!client.is_locally_reset_peer_open(s3));

    // Subsequent DATA on s1 -> RST_STREAM(STREAM_CLOSED).
    let mut late_c_data = PieceChain::empty();
    enc.encode_data(
        s1,
        PieceChain::single(Piece::from_static(b"x")),
        false,
        &mut late_c_data,
    )
    .unwrap();
    for seg in late_c_data.iter() {
        client.feed(seg.clone(), &mut c_ev).unwrap();
    }
    let c_data_reply = parse_all_frames(&drain_wire(&mut client, 65_536));
    assert!(c_data_reply.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id, error_code }
        if *stream_id == s1 && *error_code == H2ErrorCode::StreamClosed as u32
    )));

    // Subsequent HEADERS on s3 -> connection error STREAM_CLOSED.
    let h_late = srv_hpack.encode_response(&ResponseHead::new(200));
    let mut late_c_hdr = PieceChain::empty();
    enc.encode_headers(s3, h_late, true, 16_384, &mut late_c_hdr)
        .unwrap();
    let mut c_err = None;
    for seg in late_c_hdr.iter() {
        if let Err(err) = client.feed(seg.clone(), &mut c_ev) {
            c_err = Some(err);
            break;
        }
    }
    assert_eq!(c_err.map(|e| e.code), Some(H2ErrorCode::StreamClosed));
}

#[test]
fn reset_active_stream_on_non_end_stream_still_records_locally_reset_peer_open() {
    let cfg = H2Config {
        max_body_bytes: 4,
        ..H2Config::default()
    };
    let mut server = H2Conn::new(H2Role::Server, cfg).unwrap();
    let mut s_ev = Vec::new();
    let mut enc = FrameEncoder::new();
    let mut hpack = super::hpack::HpackEncoder::new(4096, 4096);

    let mut wire = PieceChain::empty();
    enc.encode_preface(&mut wire);
    enc.encode_settings(&[], &mut wire).unwrap();
    enc.encode_settings_ack(&mut wire);
    let h1 = hpack.encode_request(&make_request(Method::Post, "/upload"));
    enc.encode_headers(1, h1, false, 16_384, &mut wire).unwrap();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"123456")),
        false,
        &mut wire,
    )
    .unwrap();
    for seg in wire.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let _ = drain_wire(&mut server, 65_536);
    assert!(
        server.is_locally_reset_peer_open(1),
        "non-END_STREAM reset must keep stream 1 in locally_reset_peer_open"
    );

    // In-flight DATA(end_stream = false) and DATA(end_stream = true) are ignored cleanly.
    let mut inflight = PieceChain::empty();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"more")),
        false,
        &mut inflight,
    )
    .unwrap();
    enc.encode_data(1, PieceChain::empty(), true, &mut inflight)
        .unwrap();
    for seg in inflight.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let inflight_reply = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(
        !inflight_reply
            .iter()
            .any(|f| matches!(f, Frame::RstStream { .. } | Frame::GoAway { .. })),
        "in-flight DATA until peer END_STREAM must be ignored: {inflight_reply:?}"
    );
    assert!(!server.is_locally_reset_peer_open(1));

    // Any DATA after peer END_STREAM retired the entry is rejected with STREAM_CLOSED.
    let mut after_eos = PieceChain::empty();
    enc.encode_data(
        1,
        PieceChain::single(Piece::from_static(b"illegal")),
        false,
        &mut after_eos,
    )
    .unwrap();
    for seg in after_eos.iter() {
        server.feed(seg.clone(), &mut s_ev).unwrap();
    }
    let after_reply = parse_all_frames(&drain_wire(&mut server, 65_536));
    assert!(after_reply.iter().any(|f| matches!(
        f,
        Frame::RstStream { stream_id: 1, error_code }
        if *error_code == H2ErrorCode::StreamClosed as u32
    )));
}

#[test]
fn is_goaway_finalized_tracks_goaway_phases_and_fatal_error() {
    let mut server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    assert!(!server.is_goaway_finalized());

    server.start_graceful_shutdown();
    assert!(
        !server.is_goaway_finalized(),
        "Phase 1 GOAWAY + PING must not report finalized"
    );

    let _ = server.finalize_graceful_shutdown();
    assert!(
        server.is_goaway_finalized(),
        "Phase 2 final GOAWAY must report finalized"
    );

    // A connection that hits a fatal protocol error also reports finalized.
    let mut fatal_server = H2Conn::new(H2Role::Server, H2Config::default()).unwrap();
    assert!(!fatal_server.is_goaway_finalized());
    let mut ev = Vec::new();
    let res = fatal_server.feed(Piece::from_static(b"NOT_A_VALID_HTTP2_PREFACE!"), &mut ev);
    assert!(res.is_err());
    assert!(
        fatal_server.is_goaway_finalized(),
        "fatal error must report is_goaway_finalized() == true"
    );
}
