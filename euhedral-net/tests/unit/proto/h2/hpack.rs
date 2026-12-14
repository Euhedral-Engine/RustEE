use crate::message::{
    Authority, HeaderField, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead,
    ResponseHead, Scheme, Version,
};
use crate::piece::Piece;
use crate::proto::huffman::HUFFMAN_TABLE;

use super::{
    DEFAULT_HEADER_TABLE_SIZE, HeaderValidationError, HpackDecoder, HpackEncoder, HpackError,
    HuffmanMode, RawHeader, STATIC_TABLE, STATIC_TABLE_LEN, decode_int, encode_int, huffman_decode,
    huffman_encode, static_index_for_known, static_table_get, validate_request_headers,
    validate_response_headers, validate_trailers,
};

fn from_hex(hex: &str) -> Vec<u8> {
    let clean: Vec<u8> = hex.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    assert_eq!(clean.len() % 2, 0);
    let mut out = Vec::with_capacity(clean.len() / 2);
    for pair in clean.as_chunks::<2>().0 {
        let s = std::str::from_utf8(pair).unwrap();
        out.push(u8::from_str_radix(s, 16).unwrap());
    }
    out
}

fn raw(name: &'static str, value: &'static str) -> RawHeader {
    RawHeader {
        name: Piece::from_static(name.as_bytes()),
        value: Piece::from_static(value.as_bytes()),
        never_indexed: false,
    }
}

#[test]
fn huffman_table_satisfies_kraft_equality_and_canonical_order() {
    // Exact Kraft equality sum 2^(30 - len) == 2^30 proves completeness and zero length typos.
    let mut kraft: u64 = 0;
    for &(_, len) in &HUFFMAN_TABLE {
        assert!((5..=30).contains(&len));
        kraft += 1u64 << (30 - len);
    }
    assert_eq!(kraft, 1u64 << 30);

    // Verify strict canonical code assignment across all 257 symbols.
    let mut next_code: u32 = 0;
    let mut prev_len: u8 = 0;
    for bit_len in 5u8..=30 {
        let mut any_at_len = false;
        for &(code, len) in &HUFFMAN_TABLE {
            if len == bit_len {
                if !any_at_len && prev_len > 0 {
                    next_code <<= bit_len - prev_len;
                }
                any_at_len = true;
                assert_eq!(code, next_code, "canonical mismatch at len={bit_len}");
                next_code += 1;
                prev_len = bit_len;
            }
        }
    }
}

#[test]
fn huffman_round_trips_all_256_bytes_and_refuses_malformed_inputs() {
    let all_bytes: Vec<u8> = (0u8..=255).collect();
    let mut encoded = Vec::new();
    huffman_encode(&all_bytes, &mut encoded);
    let mut decoded = Vec::new();
    huffman_decode(&encoded, &mut decoded, 1024).unwrap();
    assert_eq!(decoded, all_bytes);

    // Padding longer than 7 bits (extra 0xff byte appended after byte-aligned code).
    // 'a' (5 bits: 00011) + 'c' (5 bits: 00100) + 'e' (5 bits: 00101) + 'i' (5 bits: 00110)
    // + 'o' (5 bits: 00111) + 's' (5 bits: 01000) + 't' (5 bits: 01001) + '0' (5 bits: 00000)
    // = 40 bits = exact 5 bytes. Appending 0xff gives 8 bits of 1-padding -> must fail!
    let mut exact_5_bytes = Vec::new();
    huffman_encode(b"aceiost0", &mut exact_5_bytes);
    assert_eq!(exact_5_bytes.len(), 5);
    exact_5_bytes.push(0xff);
    decoded.clear();
    assert_eq!(
        huffman_decode(&exact_5_bytes, &mut decoded, 1024),
        Err(HpackError::InvalidHuffman)
    );

    // Padding bits not all 1s ('0' = 00000, valid pad is 111 -> 0x07; 0x06 has trailing 0).
    decoded.clear();
    assert_eq!(
        huffman_decode(&[0x06], &mut decoded, 1024),
        Err(HpackError::InvalidHuffman)
    );
    decoded.clear();
    huffman_decode(&[0x07], &mut decoded, 1024).unwrap();
    assert_eq!(decoded, b"0");

    // Embedded EOS (30 consecutive 1 bits: 0xff, 0xff, 0xff, 0xfc) -> must fail.
    decoded.clear();
    assert_eq!(
        huffman_decode(&[0xff, 0xff, 0xff, 0xfc], &mut decoded, 1024),
        Err(HpackError::InvalidHuffman)
    );

    // Truncated multi-byte symbol (first byte of a 13-bit code).
    decoded.clear();
    assert_eq!(
        huffman_decode(&[0xfe], &mut decoded, 1024),
        Err(HpackError::InvalidHuffman)
    );
}

#[test]
fn static_table_and_known_header_reverse_index_match() {
    assert_eq!(STATIC_TABLE.len(), STATIC_TABLE_LEN);
    assert_eq!(static_table_get(0), None);
    assert_eq!(static_table_get(1), Some((":authority", "")));
    assert_eq!(static_table_get(61), Some(("www-authenticate", "")));
    assert_eq!(static_table_get(62), None);

    for idx in 15..=STATIC_TABLE_LEN {
        let (name, _) = STATIC_TABLE[idx - 1];
        let known = KnownHeader::from_lowercase_bytes(name.as_bytes())
            .expect("every regular HPACK static header must be in KnownHeader");
        assert_eq!(static_index_for_known(known), Some(idx));
    }
}

#[test]
fn rfc_7541_appendix_c1_integer_examples_and_overflow_refusal() {
    // C.1.1: 10 with 5-bit prefix -> 0x0a
    let mut buf = Vec::new();
    encode_int(0x00, 5, 10, &mut buf);
    assert_eq!(buf, [0x0a]);
    assert_eq!(decode_int(&buf, 5), Ok((10, 1)));

    // C.1.2: 1337 with 5-bit prefix -> 0x1f 0x9a 0x0a
    buf.clear();
    encode_int(0x00, 5, 1337, &mut buf);
    assert_eq!(buf, [0x1f, 0x9a, 0x0a]);
    assert_eq!(decode_int(&buf, 5), Ok((1337, 3)));

    // C.1.3: 42 starting at octet boundary (8-bit prefix) -> 0x2a
    buf.clear();
    encode_int(0x00, 8, 42, &mut buf);
    assert_eq!(buf, [0x2a]);
    assert_eq!(decode_int(&buf, 8), Ok((42, 1)));

    // Overflow refusal (11 continuation bytes / > u64::MAX).
    let overflow = [
        0x1f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02,
    ];
    assert_eq!(decode_int(&overflow, 5), Err(HpackError::IntegerOverflow));
    assert_eq!(decode_int(&[0x1f, 0x80], 5), Err(HpackError::Truncated));
}

#[test]
fn rfc_7541_appendix_c2_header_field_examples() {
    // C.2.1: Literal Header Field with Indexing -> custom-key: custom-header
    let mut dec = HpackDecoder::new(DEFAULT_HEADER_TABLE_SIZE, 64 * 1024, 128);
    let mut out = Vec::new();
    let c21 = from_hex("400a 6375 7374 6f6d 2d6b 6579 0d63 7573 746f 6d2d 6865 6164 6572");
    dec.decode(&c21, &mut out).unwrap();
    assert_eq!(out, vec![raw("custom-key", "custom-header")]);
    assert_eq!(dec.dynamic_table_len(), 1);
    assert_eq!(dec.dynamic_table_size(), 55);

    // C.2.2: Literal Header Field without Indexing -> :path: /sample/path
    out.clear();
    let c22 = from_hex("040c 2f73 616d 706c 652f 7061 7468");
    dec.decode(&c22, &mut out).unwrap();
    assert_eq!(out, vec![raw(":path", "/sample/path")]);
    assert_eq!(dec.dynamic_table_len(), 1);

    // C.2.3: Literal Header Field Never Indexed -> password: secret
    out.clear();
    let c23 = from_hex("1008 7061 7373 776f 7264 0673 6563 7265 74");
    dec.decode(&c23, &mut out).unwrap();
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].name.as_slice(), b"password");
    assert_eq!(out[0].value.as_slice(), b"secret");
    assert!(out[0].never_indexed);
    assert_eq!(dec.dynamic_table_len(), 1);

    // C.2.4: Indexed Header Field -> :method: GET
    out.clear();
    dec.decode(&[0x82], &mut out).unwrap();
    assert_eq!(out, vec![raw(":method", "GET")]);
}

#[test]
fn rfc_7541_appendix_c3_and_c4_request_vectors_without_and_with_huffman() {
    // C.3 (Without Huffman)
    let mut dec = HpackDecoder::new(DEFAULT_HEADER_TABLE_SIZE, 64 * 1024, 128);
    let mut enc = HpackEncoder::new(DEFAULT_HEADER_TABLE_SIZE, DEFAULT_HEADER_TABLE_SIZE);
    enc.set_huffman_mode(HuffmanMode::Never);

    let c31_wire = from_hex("8286 8441 0f77 7777 2e65 7861 6d70 6c65 2e63 6f6d");
    let r1 = [
        (b":method".as_slice(), b"GET".as_slice(), false),
        (b":scheme".as_slice(), b"http".as_slice(), false),
        (b":path".as_slice(), b"/".as_slice(), false),
        (
            b":authority".as_slice(),
            b"www.example.com".as_slice(),
            false,
        ),
    ];
    assert_eq!(enc.encode_raw(r1).as_slice(), c31_wire.as_slice());
    let mut out = Vec::new();
    dec.decode(&c31_wire, &mut out).unwrap();
    assert_eq!(
        out,
        vec![
            raw(":method", "GET"),
            raw(":scheme", "http"),
            raw(":path", "/"),
            raw(":authority", "www.example.com"),
        ]
    );
    assert_eq!(dec.dynamic_table_size(), 57);

    let c32_wire = from_hex("8286 84be 5808 6e6f 2d63 6163 6865");
    let r2 = [
        (b":method".as_slice(), b"GET".as_slice(), false),
        (b":scheme".as_slice(), b"http".as_slice(), false),
        (b":path".as_slice(), b"/".as_slice(), false),
        (
            b":authority".as_slice(),
            b"www.example.com".as_slice(),
            false,
        ),
        (b"cache-control".as_slice(), b"no-cache".as_slice(), false),
    ];
    assert_eq!(enc.encode_raw(r2).as_slice(), c32_wire.as_slice());
    out.clear();
    dec.decode(&c32_wire, &mut out).unwrap();
    assert_eq!(out.len(), 5);
    assert_eq!(out[4], raw("cache-control", "no-cache"));
    assert_eq!(dec.dynamic_table_size(), 110);

    let c33_wire =
        from_hex("8287 85bf 400a 6375 7374 6f6d 2d6b 6579 0c63 7573 746f 6d2d 7661 6c75 65");
    let r3 = [
        (b":method".as_slice(), b"GET".as_slice(), false),
        (b":scheme".as_slice(), b"https".as_slice(), false),
        (b":path".as_slice(), b"/index.html".as_slice(), false),
        (
            b":authority".as_slice(),
            b"www.example.com".as_slice(),
            false,
        ),
        (b"custom-key".as_slice(), b"custom-value".as_slice(), false),
    ];
    assert_eq!(enc.encode_raw(r3).as_slice(), c33_wire.as_slice());
    out.clear();
    dec.decode(&c33_wire, &mut out).unwrap();
    assert_eq!(out[4], raw("custom-key", "custom-value"));
    assert_eq!(dec.dynamic_table_size(), 164);

    // C.4 (With Huffman)
    let mut hdec = HpackDecoder::new(DEFAULT_HEADER_TABLE_SIZE, 64 * 1024, 128);
    let mut henc = HpackEncoder::new(DEFAULT_HEADER_TABLE_SIZE, DEFAULT_HEADER_TABLE_SIZE);
    henc.set_huffman_mode(HuffmanMode::Always);

    let c41_wire = from_hex("8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff");
    assert_eq!(henc.encode_raw(r1).as_slice(), c41_wire.as_slice());
    out.clear();
    hdec.decode(&c41_wire, &mut out).unwrap();
    assert_eq!(out[3], raw(":authority", "www.example.com"));

    let c42_wire = from_hex("8286 84be 5886 a8eb 1064 9cbf");
    assert_eq!(henc.encode_raw(r2).as_slice(), c42_wire.as_slice());
    out.clear();
    hdec.decode(&c42_wire, &mut out).unwrap();
    assert_eq!(out[4], raw("cache-control", "no-cache"));

    let c43_wire = from_hex("8287 85bf 4088 25a8 49e9 5ba9 7d7f 8925 a849 e95b b8e8 b4bf");
    assert_eq!(henc.encode_raw(r3).as_slice(), c43_wire.as_slice());
    out.clear();
    hdec.decode(&c43_wire, &mut out).unwrap();
    assert_eq!(out[4], raw("custom-key", "custom-value"));
    assert_eq!(hdec.dynamic_table_size(), 164);
}

#[test]
fn rfc_7541_appendix_c5_and_c6_response_vectors_with_eviction() {
    // C.5: 256-byte dynamic table without Huffman (tests FIFO eviction across 3 responses).
    let mut dec = HpackDecoder::new(256, 64 * 1024, 128);
    let mut out = Vec::new();

    let c51 = from_hex(
        "4803 3330 3258 0770 7269 7661 7465 611d \
         4d6f 6e2c 2032 3120 4f63 7420 3230 3133 \
         2032 303a 3133 3a32 3120 474d 546e 1768 \
         7474 7073 3a2f 2f77 7777 2e65 7861 6d70 \
         6c65 2e63 6f6d",
    );
    dec.decode(&c51, &mut out).unwrap();
    assert_eq!(
        out,
        vec![
            raw(":status", "302"),
            raw("cache-control", "private"),
            raw("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
            raw("location", "https://www.example.com"),
        ]
    );
    assert_eq!(dec.dynamic_table_size(), 222);

    let c52 = from_hex("4803 3330 37c1 c0bf");
    out.clear();
    dec.decode(&c52, &mut out).unwrap();
    assert_eq!(out[0], raw(":status", "307"));
    assert_eq!(out[1], raw("cache-control", "private"));
    assert_eq!(out[2], raw("date", "Mon, 21 Oct 2013 20:13:21 GMT"));
    assert_eq!(out[3], raw("location", "https://www.example.com"));
    assert_eq!(dec.dynamic_table_size(), 222);

    let c53 = from_hex(
        "88c1 611d 4d6f 6e2c 2032 3120 4f63 7420 \
         3230 3133 2032 303a 3133 3a32 3220 474d \
         54c0 5a04 677a 6970 7738 666f 6f3d 4153 \
         444a 4b48 514b 425a 584f 5157 454f 5049 \
         5541 5851 5745 4f49 553b 206d 6178 2d61 \
         6765 3d33 3630 303b 2076 6572 7369 6f6e \
         3d31",
    );
    out.clear();
    dec.decode(&c53, &mut out).unwrap();
    assert_eq!(out[0], raw(":status", "200"));
    assert_eq!(out[1], raw("cache-control", "private"));
    assert_eq!(out[2], raw("date", "Mon, 21 Oct 2013 20:13:22 GMT"));
    assert_eq!(out[3], raw("location", "https://www.example.com"));
    assert_eq!(out[4], raw("content-encoding", "gzip"));
    assert_eq!(
        out[5],
        raw(
            "set-cookie",
            "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
        )
    );
    assert_eq!(dec.dynamic_table_size(), 215);

    // C.6: Same sequence with Huffman coding.
    let mut hdec = HpackDecoder::new(256, 64 * 1024, 128);
    let c61 = from_hex(
        "4882 6402 5885 aec3 771a 4b61 96d0 7abe \
         9410 54d4 44a8 2005 9504 0b81 66e0 82a6 \
         2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 \
         e9ae 82ae 43d3",
    );
    out.clear();
    hdec.decode(&c61, &mut out).unwrap();
    assert_eq!(out[0], raw(":status", "302"));
    assert_eq!(out[3], raw("location", "https://www.example.com"));
    assert_eq!(hdec.dynamic_table_size(), 222);

    let c62 = from_hex("4883 640e ffc1 c0bf");
    out.clear();
    hdec.decode(&c62, &mut out).unwrap();
    assert_eq!(out[0], raw(":status", "307"));
    assert_eq!(hdec.dynamic_table_size(), 222);

    let c63 = from_hex(
        "88c1 6196 d07a be94 1054 d444 a820 0595 \
         040b 8166 e084 a62d 1bff c05a 839b d9ab \
         77ad 94e7 821d d7f2 e6c7 b335 dfdf cd5b \
         3960 d5af 2708 7f36 72c1 ab27 0fb5 291f \
         9587 3160 65c0 03ed 4ee5 b106 3d50 07",
    );
    out.clear();
    hdec.decode(&c63, &mut out).unwrap();
    assert_eq!(out[4], raw("content-encoding", "gzip"));
    assert_eq!(
        out[5],
        raw(
            "set-cookie",
            "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
        )
    );
    assert_eq!(hdec.dynamic_table_size(), 215);
}

#[test]
fn dynamic_table_size_updates_enforced_only_at_start_and_within_limit() {
    let mut dec = HpackDecoder::new(256, 64 * 1024, 128);
    let mut out = Vec::new();
    // Size update 128 at start followed by :method: GET -> OK.
    let mut wire = Vec::new();
    encode_int(0x20, 5, 128, &mut wire);
    wire.push(0x82);
    dec.decode(&wire, &mut out).unwrap();
    assert_eq!(dec.dynamic_table_max_size(), 128);

    // Mid-block size update after :method: GET -> CompressionError.
    out.clear();
    let mid_block = [0x82, 0x20];
    assert_eq!(
        dec.decode(&mid_block, &mut out),
        Err(HpackError::DynamicTableSizeUpdateNotAtStart)
    );

    // Exceeding negotiated limit (257 > 256) -> CompressionError.
    let mut over = Vec::new();
    encode_int(0x20, 5, 257, &mut over);
    assert_eq!(
        dec.decode(&over, &mut out),
        Err(HpackError::DynamicTableSizeExceedsLimit {
            requested: 257,
            max: 256,
        })
    );

    // Encoder emits min-then-final size update when resized twice between blocks.
    let mut enc = HpackEncoder::new(4096, 4096);
    enc.update_max_table_size(64);
    enc.update_max_table_size(256);
    let encoded = enc.encode_raw([(b":method".as_slice(), b"GET".as_slice(), false)]);
    let mut peer_dec = HpackDecoder::new(4096, 64 * 1024, 128);
    out.clear();
    peer_dec.decode(encoded.as_slice(), &mut out).unwrap();
    assert_eq!(peer_dec.dynamic_table_max_size(), 256);
    assert_eq!(out, vec![raw(":method", "GET")]);
}

#[test]
fn sensitive_headers_always_encode_as_never_indexed_0x10_on_wire() {
    let mut enc = HpackEncoder::new(4096, 4096);
    enc.set_huffman_mode(HuffmanMode::Never);

    let mut list = HeaderList::new();
    list.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer topsecret").unwrap(),
    );
    list.push(
        KnownHeader::ProxyAuthorization,
        HeaderValue::from_static("Basic abc").unwrap(),
    );
    list.push(
        KnownHeader::Cookie,
        HeaderValue::from_static("sid=123").unwrap(),
    );
    list.push(
        KnownHeader::SetCookie,
        HeaderValue::from_static("sid=456").unwrap(),
    );
    list.push(
        HeaderName::from_static("x-api-key").unwrap(),
        HeaderValue::from_static("custom-secret")
            .unwrap()
            .with_sensitive(true),
    );

    let wire = enc.encode_trailers(&list);
    assert_eq!(enc.dynamic_table_len(), 0);
    // First byte must have 0x10 never-indexed prefix (high nibble == 0x1).
    assert_eq!(wire.as_slice()[0] & 0xf0, 0x10);

    let mut dec = HpackDecoder::new(4096, 64 * 1024, 128);
    let mut decoded = Vec::new();
    dec.decode(wire.as_slice(), &mut decoded).unwrap();
    assert_eq!(decoded.len(), 5);
    for hdr in &decoded {
        assert!(
            hdr.never_indexed,
            "header {} must be never_indexed",
            std::str::from_utf8(hdr.name.as_slice()).unwrap()
        );
    }
    assert_eq!(dec.dynamic_table_len(), 0);
}

#[test]
fn rfc_9113_section_8_request_response_and_trailer_validation() {
    // Valid request with te: trailers and matching identical content-length.
    let valid_req = vec![
        raw(":method", "POST"),
        raw(":scheme", "https"),
        raw(":authority", "api.example.com:8443"),
        raw(":path", "/v1/items"),
        raw("te", "trailers"),
        raw("content-length", "42"),
        raw("content-length", "42"),
        raw("x-trace", "abc"),
    ];
    let parsed = validate_request_headers(&valid_req).unwrap();
    assert_eq!(parsed.head.version, Version::Http2);
    assert_eq!(parsed.head.method, Method::Post);
    assert_eq!(parsed.head.scheme, Some(Scheme::Https));
    assert_eq!(
        parsed.head.authority,
        Some(Authority::parse_static("api.example.com:8443").unwrap())
    );
    assert_eq!(parsed.head.target.as_slice(), b"/v1/items");
    assert_eq!(parsed.content_length, Some(42));

    // Valid OPTIONS * and CONNECT.
    let opt = vec![
        raw(":method", "OPTIONS"),
        raw(":scheme", "https"),
        raw(":path", "*"),
    ];
    assert!(validate_request_headers(&opt).is_ok());
    let conn = vec![
        raw(":method", "CONNECT"),
        raw(":authority", "proxy.example.com:443"),
    ];
    assert!(validate_request_headers(&conn).is_ok());

    // CONNECT with :scheme or :path -> refused.
    let bad_conn = vec![
        raw(":method", "CONNECT"),
        raw(":scheme", "https"),
        raw(":authority", "proxy.example.com:443"),
    ];
    assert_eq!(
        validate_request_headers(&bad_conn),
        Err(HeaderValidationError::InvalidPath)
    );

    // CONNECT with host header only and missing :authority -> refused (RFC 9113 s8.5).
    let conn_host_only = vec![
        raw(":method", "CONNECT"),
        raw("host", "proxy.example.com:443"),
    ];
    assert_eq!(
        validate_request_headers(&conn_host_only),
        Err(HeaderValidationError::MissingPseudoHeader)
    );

    // Uppercase header name -> refused.
    let upper = vec![
        raw(":method", "GET"),
        raw(":scheme", "https"),
        raw(":path", "/"),
        raw("X-Upper", "1"),
    ];
    assert_eq!(
        validate_request_headers(&upper),
        Err(HeaderValidationError::UppercaseHeaderName)
    );

    // Misordered pseudo-header -> refused.
    let misordered = vec![
        raw(":method", "GET"),
        raw("x-early", "1"),
        raw(":scheme", "https"),
        raw(":path", "/"),
    ];
    assert_eq!(
        validate_request_headers(&misordered),
        Err(HeaderValidationError::PseudoHeaderAfterRegular)
    );

    // Duplicate pseudo-header -> refused.
    let dup_pseudo = vec![
        raw(":method", "GET"),
        raw(":method", "POST"),
        raw(":scheme", "https"),
        raw(":path", "/"),
    ];
    assert_eq!(
        validate_request_headers(&dup_pseudo),
        Err(HeaderValidationError::DuplicatePseudoHeader)
    );

    // Unknown pseudo-header -> refused.
    let unknown_pseudo = vec![
        raw(":method", "GET"),
        raw(":scheme", "https"),
        raw(":path", "/"),
        raw(":status", "200"),
    ];
    assert_eq!(
        validate_request_headers(&unknown_pseudo),
        Err(HeaderValidationError::UnknownPseudoHeader)
    );

    // Empty :path -> refused.
    let empty_path = vec![
        raw(":method", "GET"),
        raw(":scheme", "https"),
        raw(":path", ""),
    ];
    assert_eq!(
        validate_request_headers(&empty_path),
        Err(HeaderValidationError::InvalidPath)
    );

    // Connection-specific headers and te != trailers -> refused.
    for (bad_name, bad_val) in [
        ("connection", "keep-alive"),
        ("keep-alive", "timeout=5"),
        ("proxy-connection", "keep-alive"),
        ("transfer-encoding", "chunked"),
        ("upgrade", "h2c"),
        ("te", "gzip"),
        ("te", "trailers, deflate"),
    ] {
        let bad = vec![
            raw(":method", "GET"),
            raw(":scheme", "https"),
            raw(":path", "/"),
            raw(bad_name, bad_val),
        ];
        assert_eq!(
            validate_request_headers(&bad),
            Err(HeaderValidationError::ConnectionSpecificHeader),
            "header {bad_name}: {bad_val}"
        );
    }

    // Conflicting content-length -> refused.
    let bad_cl = vec![
        raw(":method", "POST"),
        raw(":scheme", "https"),
        raw(":path", "/"),
        raw("content-length", "10"),
        raw("content-length", "20"),
    ];
    assert_eq!(
        validate_request_headers(&bad_cl),
        Err(HeaderValidationError::InvalidContentLength)
    );

    // Response 101 Switching Protocols -> refused.
    let r101 = vec![raw(":status", "101")];
    assert_eq!(
        validate_response_headers(&r101),
        Err(HeaderValidationError::SwitchingProtocolsForbidden)
    );

    // Valid response + round-trip via HpackEncoder.
    let mut resp = ResponseHead::new(200).with_version(Version::Http2);
    resp.headers.push_field(HeaderField::new(
        KnownHeader::ContentType,
        HeaderValue::from_static("text/plain").unwrap(),
    ));
    let mut enc = HpackEncoder::new(4096, 4096);
    let mut dec = HpackDecoder::new(4096, 64 * 1024, 128);
    let wire = enc.encode_response(&resp);
    let mut raw_out = Vec::new();
    dec.decode(wire.as_slice(), &mut raw_out).unwrap();
    let validated = validate_response_headers(&raw_out).unwrap();
    assert_eq!(validated.head, resp);

    // Request encode/decode round-trip.
    let mut req = RequestHead::new(Method::Get, Piece::from_static(b"/hello"))
        .with_version(Version::Http2)
        .with_scheme(Scheme::Https)
        .with_authority(Authority::parse_static("example.com").unwrap());
    req.headers.push(
        KnownHeader::UserAgent,
        HeaderValue::from_static("euhedral-test").unwrap(),
    );
    let req_wire = enc.encode_request(&req);
    raw_out.clear();
    dec.decode(req_wire.as_slice(), &mut raw_out).unwrap();
    let validated_req = validate_request_headers(&raw_out).unwrap();
    assert_eq!(validated_req.head, req);

    // Trailers: valid custom trailer passes; pseudo-header and forbidden trailers rejected.
    assert!(validate_trailers(&[raw("grpc-status", "0")]).is_ok());
    assert_eq!(
        validate_trailers(&[raw(":status", "200")]),
        Err(HeaderValidationError::ForbiddenTrailerHeader)
    );
    for forbidden in [
        "content-length",
        "transfer-encoding",
        "host",
        "authorization",
        "cookie",
    ] {
        assert_eq!(
            validate_trailers(&[raw(forbidden, "1")]),
            Err(HeaderValidationError::ForbiddenTrailerHeader)
        );
    }
}

#[test]
fn hpack_decoder_rejects_invalid_index_truncation_and_header_list_limit() {
    let mut dec = HpackDecoder::new(4096, 100, 4);
    let mut out = Vec::new();
    // Index 0 is forbidden (0x80).
    assert_eq!(
        dec.decode(&[0x80], &mut out),
        Err(HpackError::InvalidIndex(0))
    );
    // Index 62 when dynamic table is empty -> InvalidIndex(62).
    assert_eq!(
        dec.decode(&[0x80 | 62], &mut out),
        Err(HpackError::InvalidIndex(62))
    );
    // Truncated literal string.
    assert_eq!(
        dec.decode(&[0x00, 0x05, b'a', b'b'], &mut out),
        Err(HpackError::Truncated)
    );
    // Header list byte budget exceeded (3 static headers exceed 100 bytes with 32 B overhead each).
    assert_eq!(
        dec.decode(&[0x82, 0x86, 0x84], &mut out),
        Err(HpackError::HeaderListTooLarge)
    );
}
