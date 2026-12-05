use crate::message::{
    Authority, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, ResponseHead,
    Scheme, Version,
};
use crate::piece::Piece;

use super::{
    H3HeaderValidationError, QPACK_STATIC_TABLE, QPACK_STATIC_TABLE_LEN, QpackConfig,
    QpackDecodeStatus, QpackDecoder, QpackEncoder, QpackError, QpackRawHeader,
    static_index_for_known, static_table_get, validate_request_headers, validate_response_headers,
    validate_trailers,
};

#[test]
fn static_table_has_99_entries_and_matches_known_header_reverse_index() {
    assert_eq!(QPACK_STATIC_TABLE.len(), QPACK_STATIC_TABLE_LEN);
    assert_eq!(static_table_get(0), Some((":authority", "")));
    assert_eq!(
        static_table_get(98),
        Some(("x-frame-options", "sameorigin"))
    );
    assert_eq!(static_table_get(99), None);

    for (idx, &(name, _)) in QPACK_STATIC_TABLE.iter().enumerate() {
        if name.starts_with(':') || name == "x-xss-protection" || name == "expect-ct" {
            continue;
        }
        let known = KnownHeader::from_lowercase_bytes(name.as_bytes())
            .unwrap_or_else(|| panic!("static header {name} missing from KnownHeader"));
        let mapped = static_index_for_known(known).expect("mapped index");
        assert_eq!(QPACK_STATIC_TABLE[mapped].0, name, "idx={idx}");
    }
}

#[test]
fn static_mode_round_trip_never_indexed_sensitive_and_bad_huffman_refusal() {
    let mut enc = QpackEncoder::new(0);
    let mut dec = QpackDecoder::new(QpackConfig::default());
    let mut enc_stream = Vec::new();
    let mut dec_stream = Vec::new();

    let mut req = RequestHead::new(Method::Get, Piece::from_static(b"/hello"))
        .with_version(Version::Http3)
        .with_scheme(Scheme::Https)
        .with_authority(Authority::parse_static("example.com").unwrap());
    req.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer secret-token")
            .unwrap()
            .with_sensitive(true),
    );
    req.headers.push(
        KnownHeader::Cookie,
        HeaderValue::from_static("s=123")
            .unwrap()
            .with_sensitive(true),
    );
    req.headers.push(
        HeaderName::from_static("x-custom-secret").unwrap(),
        HeaderValue::from_static("val")
            .unwrap()
            .with_sensitive(true),
    );

    let block = enc.encode_request(0, &req, &mut enc_stream);
    assert!(
        enc_stream.is_empty(),
        "static-only mode emits no encoder stream bytes"
    );
    // Prefix bytes in static-only mode MUST be [0x00, 0x00].
    assert_eq!(&block.as_slice()[..2], &[0x00, 0x00]);

    let mut raw = Vec::new();
    let status = dec
        .decode_field_section(0, block.as_slice(), 0, &mut raw, &mut dec_stream)
        .unwrap();
    assert_eq!(
        status,
        QpackDecodeStatus::Decoded {
            required_insert_count: 0
        }
    );
    assert!(dec_stream.is_empty());

    // Sensitive headers MUST have been encoded with N=1 (`never_indexed == true`).
    for name in [b"authorization".as_slice(), b"cookie", b"x-custom-secret"] {
        let found = raw.iter().find(|h| h.name.as_slice() == name).unwrap();
        assert!(found.never_indexed);
    }

    let validated = validate_request_headers(&raw).unwrap();
    assert_eq!(validated.head, req);

    // Non-zero Required Insert Count when max_table_capacity == 0 -> QPACK_DECOMPRESSION_FAILED.
    let mut bad_out = Vec::new();
    assert_eq!(
        dec.decode_field_section(0, &[0x01, 0x00, 0xd1], 0, &mut bad_out, &mut dec_stream),
        Err(QpackError::DecompressionFailed)
    );

    // Invalid Huffman padding (0x06) inside literal value -> QPACK_DECOMPRESSION_FAILED.
    // Prefix [0, 0], Literal With Name Ref static 0 (:authority): 0x50, Huff len 1: 0x81, byte 0x06.
    assert_eq!(
        dec.decode_field_section(
            0,
            &[0x00, 0x00, 0x50, 0x81, 0x06],
            0,
            &mut bad_out,
            &mut dec_stream
        ),
        Err(QpackError::DecompressionFailed)
    );
}

#[test]
fn dynamic_table_encoder_decoder_streams_blocked_stream_and_invalid_reference() {
    let mut enc = QpackEncoder::new(4096);
    let mut dec = QpackDecoder::new(QpackConfig {
        max_table_capacity: 4096,
        max_blocked_streams: 2,
        ..QpackConfig::default()
    });
    let mut enc_stream = Vec::new();
    let mut dec_stream = Vec::new();

    enc.set_peer_settings(4096, 2, &mut enc_stream);

    let mut resp = ResponseHead::new(200).with_version(Version::Http3);
    resp.headers.push(
        HeaderName::from_static("x-dynamic-hdr").unwrap(),
        HeaderValue::from_static("dynamic-val").unwrap(),
    );
    resp.headers.push(
        KnownHeader::SetCookie,
        HeaderValue::from_static("sid=xyz")
            .unwrap()
            .with_sensitive(true),
    );
    let block = enc.encode_response(0, &resp, &mut enc_stream);
    assert!(enc.insert_count() >= 1);
    assert!(!enc_stream.is_empty());

    // Decoding BEFORE encoder stream arrives -> Blocked (since max_blocked_streams == 2 > 0).
    let mut raw = Vec::new();
    let blocked = dec
        .decode_field_section(0, block.as_slice(), 0, &mut raw, &mut dec_stream)
        .unwrap();
    assert_eq!(
        blocked,
        QpackDecodeStatus::Blocked {
            required_insert_count: 1
        }
    );

    // Exceeding max_blocked_streams -> QPACK_DECOMPRESSION_FAILED.
    assert_eq!(
        dec.decode_field_section(4, block.as_slice(), 2, &mut raw, &mut dec_stream),
        Err(QpackError::DecompressionFailed)
    );

    // Feed encoder stream 1 byte at a time -> dynamic table populates and emits InsertCountIncrement.
    for &b in &enc_stream {
        dec.feed_encoder_stream(&[b], &mut dec_stream).unwrap();
    }
    assert_eq!(dec.insert_count(), enc.insert_count());

    // Now blocked stream 0 decodes cleanly and emits SectionAcknowledgment!
    raw.clear();
    let decoded = dec
        .decode_field_section(0, block.as_slice(), 0, &mut raw, &mut dec_stream)
        .unwrap();
    assert_eq!(
        decoded,
        QpackDecodeStatus::Decoded {
            required_insert_count: 1
        }
    );
    let validated = validate_response_headers(&raw).unwrap();
    assert_eq!(validated.head, resp);
    // Set-Cookie must remain never-indexed (never placed in dynamic table!).
    assert_eq!(dec.insert_count(), 1);

    // Feed decoder stream (InsertCountIncrement + SectionAck) back into encoder.
    enc.feed_decoder_stream(&dec_stream).unwrap();
    assert_eq!(enc.known_received_count(), 1);

    // Decoder stream InsertCountIncrement(0) -> QPACK_DECODER_STREAM_ERROR.
    assert_eq!(
        enc.feed_decoder_stream(&[0x00]),
        Err(QpackError::DecoderStreamError)
    );

    // Encoder stream SetDynamicTableCapacity > max_table_capacity (4097) -> QPACK_ENCODER_STREAM_ERROR.
    let mut bad_cap = Vec::new();
    crate::proto::huffman::encode_prefix_int(0x20, 5, 4097, &mut bad_cap);
    assert_eq!(
        dec.feed_encoder_stream(&bad_cap, &mut dec_stream),
        Err(QpackError::EncoderStreamError)
    );

    // Invalid dynamic relative index (base=1, rel=5 -> out of bounds) -> QPACK_DECOMPRESSION_FAILED.
    // Prefix: RIC=1 (encoded=2), Sign=0 DeltaBase=0 -> [0x02, 0x00]; Indexed dynamic rel=5 -> 0x85.
    raw.clear();
    assert_eq!(
        dec.decode_field_section(8, &[0x02, 0x00, 0x85], 0, &mut raw, &mut dec_stream),
        Err(QpackError::DecompressionFailed)
    );
}

#[test]
fn rfc_9114_section_4_3_header_and_trailer_validation() {
    let mk = |n: &'static str, v: &'static str| QpackRawHeader {
        name: Piece::from_static(n.as_bytes()),
        value: Piece::from_static(v.as_bytes()),
        never_indexed: false,
    };

    assert_eq!(
        validate_request_headers(&[
            mk(":method", "GET"),
            mk(":scheme", "https"),
            mk(":path", "/"),
            mk("Connection", "keep-alive"),
        ]),
        Err(H3HeaderValidationError::UppercaseHeaderName)
    );
    assert_eq!(
        validate_request_headers(&[
            mk(":method", "GET"),
            mk(":scheme", "https"),
            mk(":path", "/"),
            mk("connection", "keep-alive"),
        ]),
        Err(H3HeaderValidationError::ConnectionSpecificHeader)
    );
    assert_eq!(
        validate_response_headers(&[mk(":status", "101")]),
        Err(H3HeaderValidationError::SwitchingProtocolsForbidden)
    );
    assert!(validate_trailers(&[mk("x-trailer", "ok")]).is_ok());
    assert_eq!(
        validate_trailers(&[mk(":status", "200")]),
        Err(H3HeaderValidationError::ForbiddenTrailerHeader)
    );
    // CONNECT requires explicit :authority pseudo-header (host alone MUST fail).
    assert_eq!(
        validate_request_headers(&[mk(":method", "CONNECT"), mk("host", "example.com:443")]),
        Err(H3HeaderValidationError::MissingPseudoHeader)
    );
    assert!(
        validate_request_headers(&[
            mk(":method", "CONNECT"),
            mk(":authority", "example.com:443"),
        ])
        .is_ok()
    );
    let mut trailers = HeaderList::new();
    trailers.push(
        HeaderName::from_static("x-digest").unwrap(),
        HeaderValue::from_static("sha256=abc").unwrap(),
    );
    let mut enc = QpackEncoder::new(0);
    let mut dec = QpackDecoder::new(QpackConfig::default());
    let mut es = Vec::new();
    let mut ds = Vec::new();
    let block = enc.encode_trailers(0, &trailers, &mut es);
    let mut raw = Vec::new();
    dec.decode_field_section(0, block.as_slice(), 0, &mut raw, &mut ds)
        .unwrap();
    assert_eq!(validate_trailers(&raw).unwrap(), trailers);
}

#[test]
fn encoded_ric_uses_peer_unclamped_max_table_capacity() {
    // Local encoder caps active table at 256 B (8 entries), while peer advertises 4096 B
    // (128 entries -> full_range = 256). Wrap-around at >16 inserts MUST use peer's 256,
    // NOT local 16!
    let mut enc = QpackEncoder::new(256);
    let mut dec = QpackDecoder::new(QpackConfig {
        max_table_capacity: 4096,
        max_blocked_streams: 4,
        ..QpackConfig::default()
    });
    let mut enc_stream = Vec::new();
    let mut dec_stream = Vec::new();
    enc.set_peer_settings(4096, 4, &mut enc_stream);
    dec.feed_encoder_stream(&enc_stream, &mut dec_stream)
        .unwrap();
    enc_stream.clear();

    // Insert and acknowledge 20 distinct small headers so required_insert_count = 20 > 2*8 = 16.
    for i in 0u64..20 {
        let sid = i * 4;
        let mut resp = ResponseHead::new(200).with_version(Version::Http3);
        let name = format!("x-k{i}");
        let val = format!("v{i}");
        resp.headers.push(
            HeaderName::from_piece(Piece::from(name.into_bytes())).unwrap(),
            HeaderValue::from_bytes(val.as_bytes()).unwrap(),
        );
        let block = enc.encode_response(sid, &resp, &mut enc_stream);
        dec.feed_encoder_stream(&enc_stream, &mut dec_stream)
            .unwrap();
        enc_stream.clear();

        let mut raw = Vec::new();
        let status = dec
            .decode_field_section(sid, block.as_slice(), 0, &mut raw, &mut dec_stream)
            .unwrap();
        assert_eq!(
            status,
            QpackDecodeStatus::Decoded {
                required_insert_count: i + 1
            }
        );
        assert_eq!(validate_response_headers(&raw).unwrap().head, resp);

        enc.feed_decoder_stream(&dec_stream).unwrap();
        dec_stream.clear();
    }
    assert_eq!(enc.insert_count(), 20);
    assert_eq!(enc.known_received_count(), 20);
}

#[test]
fn encoder_respects_blocked_stream_cap_unacked_refs_and_strict_section_ack() {
    // Active table capacity = 64 bytes -> fits at most ONE ~40-byte entry at a time.
    let mut enc = QpackEncoder::new(64);
    let mut dec = QpackDecoder::new(QpackConfig {
        max_table_capacity: 64,
        max_blocked_streams: 1,
        ..QpackConfig::default()
    });
    let mut enc_stream = Vec::new();
    let mut dec_stream = Vec::new();

    // 1. With peer_max_blocked_streams == 0, encoder MUST NOT emit blocking dynamic refs.
    enc.set_peer_settings(64, 0, &mut enc_stream);
    let mut r0 = ResponseHead::new(200).with_version(Version::Http3);
    r0.headers.push(
        HeaderName::from_static("x-aa").unwrap(),
        HeaderValue::from_static("val0").unwrap(),
    );
    let b0 = enc.encode_response(0, &r0, &mut enc_stream);
    assert_eq!(
        &b0.as_slice()[..2],
        &[0x00, 0x00],
        "peer_max_blocked_streams == 0 must not emit blocking dynamic references"
    );

    // 2. Allow 1 blocked stream: stream 4 references entry 0 (or inserts & references entry 1),
    // pinning it while unacknowledged; stream 8 MUST fall back to literal (blocked cap = 1)
    // AND MUST NOT evict stream 4's unacknowledged entry!
    enc.set_peer_settings(64, 1, &mut enc_stream);
    dec.feed_encoder_stream(&enc_stream, &mut dec_stream)
        .unwrap();
    enc_stream.clear();
    // Do NOT feed dec_stream back yet so known_received_count stays 0!
    dec_stream.clear();

    let b4 = enc.encode_response(4, &r0, &mut enc_stream);
    assert_ne!(
        &b4.as_slice()[..2],
        &[0x00, 0x00],
        "first blocked stream may reference unacknowledged dynamic entry"
    );
    let ic_after_s4 = enc.insert_count();

    let mut r1 = ResponseHead::new(200).with_version(Version::Http3);
    r1.headers.push(
        HeaderName::from_static("x-bb").unwrap(),
        HeaderValue::from_static("val1").unwrap(),
    );
    let b8 = enc.encode_response(8, &r1, &mut enc_stream);
    assert_eq!(
        &b8.as_slice()[..2],
        &[0x00, 0x00],
        "second stream must fall back to literal when blocked stream cap is reached"
    );
    assert_eq!(
        enc.insert_count(),
        ic_after_s4,
        "encoder must NOT evict entry still referenced by unacknowledged stream 4"
    );

    // Stream 4 still decodes cleanly against decoder dynamic table and emits SectionAck(4).
    dec.feed_encoder_stream(&enc_stream, &mut dec_stream)
        .unwrap();
    enc_stream.clear();
    let mut raw = Vec::new();
    dec.decode_field_section(4, b4.as_slice(), 0, &mut raw, &mut dec_stream)
        .unwrap();
    assert_eq!(validate_response_headers(&raw).unwrap().head, r0);

    // Feed ONLY SectionAcknowledgment(4) (without InsertCountIncrement) -> advances
    // known_received_count and releases ref_count so a new entry can now be inserted!
    let mut only_ack4 = Vec::new();
    crate::proto::huffman::encode_prefix_int(0x80, 7, 4, &mut only_ack4);
    enc.feed_decoder_stream(&only_ack4).unwrap();
    assert_eq!(enc.known_received_count(), ic_after_s4);

    // Duplicate/unknown SectionAcknowledgment(4) MUST fail with DecoderStreamError.
    assert_eq!(
        enc.feed_decoder_stream(&only_ack4),
        Err(QpackError::DecoderStreamError)
    );

    // Now entry 0 is unreferenced: stream 12 can insert & reference r1!
    let b12 = enc.encode_response(12, &r1, &mut enc_stream);
    assert!(enc.insert_count() > ic_after_s4);
    assert_ne!(&b12.as_slice()[..2], &[0x00, 0x00]);

    // StreamCancellation(12) releases stream 12's reference so r0 can be inserted again.
    let mut cancel12 = Vec::new();
    QpackDecoder::encode_stream_cancellation(12, &mut cancel12);
    enc.feed_decoder_stream(&cancel12).unwrap();
    let ic_before_s16 = enc.insert_count();
    let _b16 = enc.encode_response(16, &r0, &mut enc_stream);
    assert!(
        enc.insert_count() > ic_before_s16,
        "StreamCancellation must release references so table space can be reused"
    );
}

#[test]
fn encoder_stream_rejects_oversized_length_prefix_before_buffering() {
    // 1. At capacity = 0: InsertWithLiteralName with huge length prefix rejects immediately.
    let mut dec0 = QpackDecoder::new(QpackConfig::default());
    let mut ds = Vec::new();
    let mut huge_lit = Vec::new();
    // 01 H=0 NameLen(5) = 1_000_000 followed by only 4 bytes.
    crate::proto::huffman::encode_prefix_int(0x40, 5, 1_000_000, &mut huge_lit);
    huge_lit.extend_from_slice(b"abcd");
    assert_eq!(
        dec0.feed_encoder_stream(&huge_lit, &mut ds),
        Err(QpackError::EncoderStreamError)
    );
    assert!(dec0.encoder_stream_buf.is_empty());

    // 2. At active capacity = 128: InsertWithNameReference (static :path, len 5) with value
    //    length prefix = 500 (> 128 - 32 - 5 = 91) rejects immediately before remaining bytes.
    let mut dec128 = QpackDecoder::new(QpackConfig {
        max_table_capacity: 128,
        max_blocked_streams: 1,
        ..QpackConfig::default()
    });
    let mut init = Vec::new();
    crate::proto::huffman::encode_prefix_int(0x20, 5, 128, &mut init);
    dec128.feed_encoder_stream(&init, &mut ds).unwrap();

    let mut huge_val = Vec::new();
    // InsertWithNameReference static idx 1 (:path): 1 1 000001 = 0xc1
    crate::proto::huffman::encode_prefix_int(0xc0, 6, 1, &mut huge_val);
    // Non-Huffman value length = 500, only 3 bytes sent so far.
    crate::proto::huffman::encode_prefix_int(0x00, 7, 500, &mut huge_val);
    huge_val.extend_from_slice(b"xyz");
    assert_eq!(
        dec128.feed_encoder_stream(&huge_val, &mut ds),
        Err(QpackError::EncoderStreamError)
    );
    assert!(dec128.encoder_stream_buf.is_empty());
}
