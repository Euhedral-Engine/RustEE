//! Steady-state zero-allocation proof for `euhedral-net` HTTP/1.1, HTTP/2, and HTTP/3 sans-IO
//! wire engines and timers.
//!
//! This integration binary installs a counting `#[global_allocator]` that counts per thread, so
//! only the allocations the measuring thread makes are counted, not those of other test threads.
#![allow(
    unsafe_code,
    reason = "GlobalAlloc counting allocator in steady-state zero-allocation integration test"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
#[cfg(feature = "http3")]
use std::time::{Duration, Instant};

#[cfg(feature = "http3")]
use euhedral_data_structures::collections::IndexedHeap;
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::message::Scheme;
use euhedral_net::message::{
    Authority, ConnectionMode, HeaderValue, KnownHeader, Method, RequestHead, ResponseHead,
};
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::proto::h1::{
    H1ClientConn, H1Limits, H1RequestEvent, H1ResponseEvent, H1ServerConn,
};

#[cfg(feature = "http2")]
use euhedral_net::proto::h2::{H2Config, H2Conn, H2Event, H2Role};

#[cfg(feature = "http3")]
use euhedral_net::proto::h3::frame::{H3Frame, H3FrameEncoder, H3FrameParser, H3FrameParserConfig};
#[cfg(feature = "http3")]
use euhedral_net::proto::h3::qpack::{
    QpackConfig, QpackDecodeStatus, QpackDecoder, QpackEncoder, QpackRawHeader,
};

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

/// Allocations the calling thread has made so far.
fn allocations() -> usize {
    ALLOCATIONS.with(Cell::get)
}

fn count_allocation() {
    // Absent while the thread is being torn down; nothing is measured then.
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
}

struct Counting;

// SAFETY: every call forwards unchanged to the system allocator; the counter is thread-local and const-initialised, so counting does not allocate.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count_allocation();
        // SAFETY: forwarded caller contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: forwarded caller contract.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count_allocation();
        // SAFETY: forwarded caller contract.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const WARMUP_ITERS: usize = 100;
const MEASURED_ITERS: usize = 1_000;

#[allow(clippy::too_many_arguments)]
fn run_h1_exchange(
    client: &mut H1ClientConn,
    server: &mut H1ServerConn,
    req_head: &RequestHead,
    resp_head: &ResponseHead,
    req_body_piece: &Piece,
    resp_body_piece: &Piece,
    wire_c2s: &mut PieceChain,
    wire_s2c: &mut PieceChain,
) {
    wire_c2s.clear();
    wire_s2c.clear();

    let mut req_body = PieceChain::empty();
    req_body.push(req_body_piece.clone());
    client
        .start_request_fixed(req_head, req_body, ConnectionMode::KeepAlive, wire_c2s)
        .expect("start H1 request");

    let mut req_done = false;
    let mut req_bytes = 0usize;
    for seg in wire_c2s.iter() {
        let mut piece = seg.clone();
        while !piece.is_empty() {
            let (used, ev) = server.feed(&piece).expect("server feed");
            let _ = piece.split_to(used);
            match ev {
                H1RequestEvent::Head {
                    head, end_stream, ..
                } => {
                    assert!(head.headers.contains_known(KnownHeader::ContentType));
                    server.recycle_headers(head.headers);
                    if end_stream {
                        req_done = true;
                    }
                }
                H1RequestEvent::BodyPiece { piece, end_stream } => {
                    req_bytes += piece.len();
                    if end_stream {
                        req_done = true;
                    }
                }
                H1RequestEvent::Complete { .. } => {
                    req_done = true;
                }
                H1RequestEvent::NeedMore => {}
            }
        }
    }
    wire_c2s.clear();
    assert!(req_done);
    assert_eq!(req_bytes, req_body_piece.len());

    let mut resp_body = PieceChain::empty();
    resp_body.push(resp_body_piece.clone());
    server
        .encode_response(resp_head, resp_body, wire_s2c)
        .expect("encode H1 response");

    let mut resp_done = false;
    let mut resp_bytes = 0usize;
    for seg in wire_s2c.iter() {
        let mut piece = seg.clone();
        while !piece.is_empty() {
            let (used, ev) = client.feed_response(&piece).expect("client feed");
            let _ = piece.split_to(used);
            match ev {
                H1ResponseEvent::Head {
                    head, end_stream, ..
                } => {
                    assert_eq!(head.status, 200);
                    assert!(head.headers.contains_known(KnownHeader::ContentType));
                    client.recycle_headers(head.headers);
                    if end_stream {
                        resp_done = true;
                    }
                }
                H1ResponseEvent::BodyPiece { piece, end_stream } => {
                    resp_bytes += piece.len();
                    if end_stream {
                        resp_done = true;
                    }
                }
                H1ResponseEvent::Complete { .. } => {
                    resp_done = true;
                }
                H1ResponseEvent::InterimHead(_) | H1ResponseEvent::NeedMore => {}
            }
        }
    }
    wire_s2c.clear();
    assert!(resp_done);
    assert_eq!(resp_bytes, resp_body_piece.len());
    assert!(client.is_clean_idle(true));
    assert!(server.is_idle());
}

fn measure_h1_steady_state() -> usize {
    let mut client = H1ClientConn::new(H1Limits::default()).expect("H1ClientConn");
    let mut server = H1ServerConn::new(H1Limits::default()).expect("H1ServerConn");

    let mut req_head = RequestHead::new(Method::Post, Piece::from_static(b"/echo"));
    req_head.authority =
        Some(Authority::parse(Piece::from_static(b"localhost:8080")).expect("authority"));
    req_head.headers.push(
        KnownHeader::ContentType,
        HeaderValue::from_static("application/octet-stream").expect("header value"),
    );
    req_head.headers.push(
        KnownHeader::Accept,
        HeaderValue::from_static("*/*").expect("header value"),
    );

    let mut resp_head = ResponseHead::new(200);
    resp_head.headers.push(
        KnownHeader::ContentType,
        HeaderValue::from_static("application/octet-stream").expect("header value"),
    );

    let req_body = Piece::from_static(b"hello-http1-steady-state");
    let resp_body = Piece::from_static(b"world-http1-steady-state");
    let mut wire_c2s = PieceChain::empty();
    let mut wire_s2c = PieceChain::empty();

    for _ in 0..WARMUP_ITERS {
        run_h1_exchange(
            &mut client,
            &mut server,
            &req_head,
            &resp_head,
            &req_body,
            &resp_body,
            &mut wire_c2s,
            &mut wire_s2c,
        );
    }

    let before = allocations();
    for _ in 0..MEASURED_ITERS {
        run_h1_exchange(
            &mut client,
            &mut server,
            &req_head,
            &resp_head,
            &req_body,
            &resp_body,
            &mut wire_c2s,
            &mut wire_s2c,
        );
    }
    allocations() - before
}

#[cfg(feature = "http2")]
fn pump_h2_wire(
    src: &mut H2Conn,
    dst: &mut H2Conn,
    wire: &mut PieceChain,
    events: &mut Vec<H2Event>,
) {
    wire.clear();
    let _ = src.poll_write(wire, 64 * 1024);
    for seg in wire.iter() {
        dst.feed(seg.clone(), events).expect("H2 feed");
    }
    wire.clear();
}

#[cfg(feature = "http2")]
#[allow(clippy::too_many_arguments)]
fn run_h2_exchange(
    client: &mut H2Conn,
    server: &mut H2Conn,
    req_head: &RequestHead,
    resp_head: &ResponseHead,
    req_body_piece: &Piece,
    resp_body_piece: &Piece,
    wire: &mut PieceChain,
    server_events: &mut Vec<H2Event>,
    client_events: &mut Vec<H2Event>,
) {
    let stream_id = client
        .open_request(req_head, false)
        .expect("open H2 stream");
    let mut req_body = PieceChain::empty();
    req_body.push(req_body_piece.clone());
    client
        .send_data(stream_id, req_body, true)
        .expect("send H2 req data");

    server_events.clear();
    pump_h2_wire(client, server, wire, server_events);

    let mut req_seen = false;
    let mut req_bytes = 0usize;
    for ev in server_events.drain(..) {
        match ev {
            H2Event::RequestHeaders {
                stream_id: sid,
                head,
                ..
            } => {
                assert_eq!(sid, stream_id);
                server.recycle_headers(head.headers);
                req_seen = true;
            }
            H2Event::Data {
                stream_id: sid,
                data,
                ..
            } => {
                assert_eq!(sid, stream_id);
                req_bytes += data.len();
            }
            _ => {}
        }
    }
    assert!(req_seen);
    assert_eq!(req_bytes, req_body_piece.len());
    server.credit_stream_recv(stream_id, req_bytes as u32);

    server
        .send_response(stream_id, resp_head, false)
        .expect("send H2 resp head");
    let mut resp_body = PieceChain::empty();
    resp_body.push(resp_body_piece.clone());
    server
        .send_data(stream_id, resp_body, true)
        .expect("send H2 resp data");

    client_events.clear();
    pump_h2_wire(server, client, wire, client_events);

    let mut resp_seen = false;
    let mut resp_bytes = 0usize;
    for ev in client_events.drain(..) {
        match ev {
            H2Event::ResponseHeaders {
                stream_id: sid,
                head,
                ..
            } => {
                assert_eq!(sid, stream_id);
                assert_eq!(head.status, 200);
                client.recycle_headers(head.headers);
                resp_seen = true;
            }
            H2Event::Data {
                stream_id: sid,
                data,
                ..
            } => {
                assert_eq!(sid, stream_id);
                resp_bytes += data.len();
            }
            _ => {}
        }
    }
    assert!(resp_seen);
    assert_eq!(resp_bytes, resp_body_piece.len());
    client.credit_stream_recv(stream_id, resp_bytes as u32);

    // Flush any pending WINDOW_UPDATE control frames so windows never exhaust across 1,000 calls.
    if client.has_pending_write() {
        server_events.clear();
        pump_h2_wire(client, server, wire, server_events);
    }
    if server.has_pending_write() {
        client_events.clear();
        pump_h2_wire(server, client, wire, client_events);
    }
}

#[cfg(feature = "http2")]
fn measure_h2_steady_state() -> usize {
    let cfg = H2Config::default();
    let mut client = H2Conn::new(H2Role::Client, cfg).expect("H2 client");
    let mut server = H2Conn::new(H2Role::Server, cfg).expect("H2 server");
    let mut wire = PieceChain::empty();
    let mut server_events = Vec::with_capacity(16);
    let mut client_events = Vec::with_capacity(16);

    // Complete HTTP/2 preface + SETTINGS/ACK handshake.
    pump_h2_wire(&mut client, &mut server, &mut wire, &mut server_events);
    pump_h2_wire(&mut server, &mut client, &mut wire, &mut client_events);
    pump_h2_wire(&mut client, &mut server, &mut wire, &mut server_events);
    pump_h2_wire(&mut server, &mut client, &mut wire, &mut client_events);
    server_events.clear();
    client_events.clear();

    let mut req_head = RequestHead::new(Method::Post, Piece::from_static(b"/echo"));
    req_head.scheme = Some(Scheme::Https);
    req_head.authority =
        Some(Authority::parse(Piece::from_static(b"localhost:8443")).expect("authority"));
    let resp_head = ResponseHead::new(200);
    let req_body = Piece::from_static(b"hello-http2-steady-state");
    let resp_body = Piece::from_static(b"world-http2-steady-state");

    for _ in 0..WARMUP_ITERS {
        run_h2_exchange(
            &mut client,
            &mut server,
            &req_head,
            &resp_head,
            &req_body,
            &resp_body,
            &mut wire,
            &mut server_events,
            &mut client_events,
        );
    }

    let before = allocations();
    for _ in 0..MEASURED_ITERS {
        run_h2_exchange(
            &mut client,
            &mut server,
            &req_head,
            &resp_head,
            &req_body,
            &resp_body,
            &mut wire,
            &mut server_events,
            &mut client_events,
        );
    }
    allocations() - before
}

#[cfg(feature = "http3")]
fn measure_h3_codec_and_timer_steady_state() -> usize {
    let mut encoder = H3FrameEncoder::new();
    let mut parser = H3FrameParser::new(H3FrameParserConfig::default()).expect("H3FrameParser");
    let mut qpack_enc = QpackEncoder::new(0);
    let mut qpack_dec = QpackDecoder::new(QpackConfig::default());
    let mut enc_stream = Vec::with_capacity(64);
    let mut dec_stream = Vec::with_capacity(64);
    let mut decoded_headers: Vec<QpackRawHeader> = Vec::with_capacity(16);
    let mut wire = PieceChain::empty();

    let mut req_head = RequestHead::new(Method::Post, Piece::from_static(b"/echo"));
    req_head.scheme = Some(Scheme::Https);
    req_head.authority =
        Some(Authority::parse(Piece::from_static(b"localhost:8443")).expect("authority"));
    req_head.headers.push(
        KnownHeader::ContentType,
        HeaderValue::from_static("application/octet-stream").expect("header value"),
    );
    req_head.headers.push(
        KnownHeader::Accept,
        HeaderValue::from_static("*/*").expect("header value"),
    );
    let payload = Piece::from_static(b"hello-http3-steady-state");

    // Pre-sized IndexedHeap modeling QUIC per-connection timer updates (0 allocations in steady state).
    let base = Instant::now();
    let mut timers: IndexedHeap<Instant> = IndexedHeap::with_capacity(16);
    for slot in 0..16 {
        timers
            .push(slot, base + Duration::from_millis((slot + 1) as u64))
            .expect("timer slot");
    }

    #[allow(clippy::too_many_arguments)]
    let run_once = |iter: usize,
                    encoder: &mut H3FrameEncoder,
                    parser: &mut H3FrameParser,
                    qpack_enc: &mut QpackEncoder,
                    qpack_dec: &mut QpackDecoder,
                    enc_stream: &mut Vec<u8>,
                    dec_stream: &mut Vec<u8>,
                    decoded_headers: &mut Vec<QpackRawHeader>,
                    wire: &mut PieceChain,
                    timers: &mut IndexedHeap<Instant>| {
        wire.clear();
        enc_stream.clear();
        dec_stream.clear();
        decoded_headers.clear();

        let stream_id = (iter as u64) * 4;
        let header_block = qpack_enc.encode_request(stream_id, &req_head, enc_stream);
        encoder
            .encode_headers(header_block, wire)
            .expect("H3 HEADERS encode");
        let mut data_chain = PieceChain::empty();
        data_chain.push(payload.clone());
        encoder
            .encode_data(data_chain, wire)
            .expect("H3 DATA encode");

        let mut saw_headers = false;
        let mut saw_data = 0usize;
        for seg in wire.iter() {
            parser.push(seg.clone());
            while let Some(frame) = parser.next_frame().expect("H3 parse") {
                match frame {
                    H3Frame::Headers(block) => {
                        let status = qpack_dec
                            .decode_field_section(
                                stream_id,
                                block.as_slice(),
                                0,
                                decoded_headers,
                                dec_stream,
                            )
                            .expect("QPACK decode");
                        assert_eq!(
                            status,
                            QpackDecodeStatus::Decoded {
                                required_insert_count: 0
                            }
                        );
                        saw_headers = true;
                    }
                    H3Frame::Data { data, .. } => {
                        saw_data += data.len();
                    }
                    _ => {}
                }
            }
        }
        wire.clear();
        assert!(saw_headers);
        assert_eq!(saw_data, payload.len());

        // Exercise timer heap reschedule in place.
        let slot = iter % 16;
        let _ = timers
            .update(slot, base + Duration::from_millis((iter as u64) + 100))
            .expect("update timer");
        let _ = timers.peek();
    };

    for i in 0..WARMUP_ITERS {
        run_once(
            i,
            &mut encoder,
            &mut parser,
            &mut qpack_enc,
            &mut qpack_dec,
            &mut enc_stream,
            &mut dec_stream,
            &mut decoded_headers,
            &mut wire,
            &mut timers,
        );
    }

    let before = allocations();
    for i in 0..MEASURED_ITERS {
        run_once(
            WARMUP_ITERS + i,
            &mut encoder,
            &mut parser,
            &mut qpack_enc,
            &mut qpack_dec,
            &mut enc_stream,
            &mut dec_stream,
            &mut decoded_headers,
            &mut wire,
            &mut timers,
        );
    }
    allocations() - before
}

#[test]
fn steady_state_http_engines_allocate_nothing() {
    let probe = allocations();
    drop(std::hint::black_box(Box::new(42u64)));
    assert!(
        allocations() > probe,
        "counting global allocator must observe heap allocations"
    );

    let h1_allocs = measure_h1_steady_state();
    assert_eq!(
        h1_allocs, 0,
        "HTTP/1.1 steady-state loop ({MEASURED_ITERS} exchanges) allocated {h1_allocs} times"
    );

    #[cfg(feature = "http2")]
    {
        let h2_allocs = measure_h2_steady_state();
        assert_eq!(
            h2_allocs, 0,
            "HTTP/2 steady-state loop ({MEASURED_ITERS} exchanges) allocated {h2_allocs} times"
        );
    }

    #[cfg(feature = "http3")]
    {
        let h3_allocs = measure_h3_codec_and_timer_steady_state();
        assert_eq!(
            h3_allocs, 0,
            "HTTP/3 codec + QPACK + timer steady-state loop ({MEASURED_ITERS} exchanges) allocated {h3_allocs} times"
        );
    }
}
