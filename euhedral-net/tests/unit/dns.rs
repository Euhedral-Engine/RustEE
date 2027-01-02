use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use super::{
    DEFAULT_EDNS_UDP_PAYLOAD_SIZE, DEFAULT_MAX_CNAME_HOPS, DEFAULT_NDOTS, DnsCache,
    DnsCancelHandle, DnsConfigError, DnsConfigSnapshot, DnsError, DnsIpRecord, DnsResolverConfig,
    IpFamilyPreference, MAX_COMPRESSION_JUMPS, MAX_DNS_LABEL_LEN, MAX_DNS_NAME_TEXT_LEN,
    MAX_DNS_WIRE_NAME_LEN, MAX_NDOTS, RecordType, ResolvConf, decode_name, decode_response,
    encode_query, expand_search_candidates, normalize_host, normalize_search_domain,
    parse_hosts_file, parse_ip_literal, parse_resolv_conf, read_bounded_text,
};

/// Encodes a dotted hostname into uncompressed RFC 1035 wire labels.
fn encode_labels(host: &str, out: &mut Vec<u8>) {
    for label in host.split('.') {
        out.push(label.len() as u8);
        out.extend_from_slice(label.as_bytes());
    }
    out.push(0);
}

/// Builds a DNS response header + single question section.
fn build_response_head(
    txid: u16,
    flags: u16,
    ancount: u16,
    qname: &str,
    qtype: RecordType,
) -> Vec<u8> {
    let mut pkt = Vec::new();
    pkt.extend_from_slice(&txid.to_be_bytes());
    pkt.extend_from_slice(&flags.to_be_bytes());
    pkt.extend_from_slice(&1u16.to_be_bytes()); // QDCOUNT = 1
    pkt.extend_from_slice(&ancount.to_be_bytes());
    pkt.extend_from_slice(&0u16.to_be_bytes()); // NSCOUNT = 0
    pkt.extend_from_slice(&0u16.to_be_bytes()); // ARCOUNT = 0
    encode_labels(qname, &mut pkt);
    pkt.extend_from_slice(&qtype.as_u16().to_be_bytes());
    pkt.extend_from_slice(&1u16.to_be_bytes()); // QCLASS = IN
    pkt
}

/// Appends one answer resource record whose owner name is either compressed pointer or raw labels.
fn push_rr_ptr(pkt: &mut Vec<u8>, ptr_offset: u16, rr_type: RecordType, ttl: u32, rdata: &[u8]) {
    let ptr = 0xC000u16 | ptr_offset;
    pkt.extend_from_slice(&ptr.to_be_bytes());
    pkt.extend_from_slice(&rr_type.as_u16().to_be_bytes());
    pkt.extend_from_slice(&1u16.to_be_bytes()); // CLASS = IN
    pkt.extend_from_slice(&ttl.to_be_bytes());
    pkt.extend_from_slice(&(rdata.len() as u16).to_be_bytes());
    pkt.extend_from_slice(rdata);
}

fn push_rr_name(pkt: &mut Vec<u8>, name: &str, rr_type: RecordType, ttl: u32, rdata: &[u8]) {
    encode_labels(name, pkt);
    pkt.extend_from_slice(&rr_type.as_u16().to_be_bytes());
    pkt.extend_from_slice(&1u16.to_be_bytes());
    pkt.extend_from_slice(&ttl.to_be_bytes());
    pkt.extend_from_slice(&(rdata.len() as u16).to_be_bytes());
    pkt.extend_from_slice(rdata);
}

#[test]
fn record_type_and_family_preference_discriminants_round_trip() {
    for (raw, expected) in [
        (1u16, RecordType::A),
        (5, RecordType::Cname),
        (28, RecordType::Aaaa),
        (41, RecordType::Opt),
    ] {
        assert_eq!(expected.as_u16(), raw);
        assert_eq!(expected as u16, raw);
        assert_eq!(RecordType::from_u16(raw), Some(expected));
    }
    assert_eq!(RecordType::from_u16(0), None);
    assert_eq!(RecordType::from_u16(2), None);
    assert_eq!(RecordType::from_u16(255), None);

    for (raw, expected) in [
        (0u8, IpFamilyPreference::DualStackPreferV6),
        (1, IpFamilyPreference::DualStackPreferV4),
        (2, IpFamilyPreference::V4Only),
        (3, IpFamilyPreference::V6Only),
    ] {
        assert_eq!(expected.as_u8(), raw);
        assert_eq!(expected as u8, raw);
        assert_eq!(IpFamilyPreference::from_u8(raw), Some(expected));
    }
    assert_eq!(IpFamilyPreference::from_u8(4), None);
    assert_eq!(IpFamilyPreference::from_u8(u8::MAX), None);
}

#[test]
fn encode_query_encodes_header_question_and_edns0_opt() {
    let wire = encode_query(0xBEEF, "Example.COM.", RecordType::Aaaa, 1232).expect("valid query");
    assert_eq!(u16::from_be_bytes([wire[0], wire[1]]), 0xBEEF);
    assert_eq!(u16::from_be_bytes([wire[2], wire[3]]), 0x0100); // RD=1
    assert_eq!(u16::from_be_bytes([wire[4], wire[5]]), 1); // QDCOUNT
    assert_eq!(u16::from_be_bytes([wire[6], wire[7]]), 0); // ANCOUNT
    assert_eq!(u16::from_be_bytes([wire[8], wire[9]]), 0); // NSCOUNT
    assert_eq!(u16::from_be_bytes([wire[10], wire[11]]), 1); // ARCOUNT = OPT

    let (qname, after_qname) = decode_name(&wire, 12).expect("decode question name");
    assert_eq!(qname, "example.com");
    assert_eq!(
        u16::from_be_bytes([wire[after_qname], wire[after_qname + 1]]),
        RecordType::Aaaa.as_u16()
    );
    assert_eq!(
        u16::from_be_bytes([wire[after_qname + 2], wire[after_qname + 3]]),
        1
    );

    let opt = &wire[after_qname + 4..];
    assert_eq!(opt.len(), 11);
    assert_eq!(opt[0], 0); // root name
    assert_eq!(
        u16::from_be_bytes([opt[1], opt[2]]),
        RecordType::Opt.as_u16()
    );
    assert_eq!(u16::from_be_bytes([opt[3], opt[4]]), 1232);
    assert_eq!(&opt[5..9], &[0, 0, 0, 0]);
    assert_eq!(u16::from_be_bytes([opt[9], opt[10]]), 0);

    // Values below 512 are clamped to 512 per RFC 6891.
    let clamped = encode_query(1, "a.test", RecordType::A, 256).expect("clamped");
    let opt_start = clamped.len() - 11;
    assert_eq!(
        u16::from_be_bytes([clamped[opt_start + 3], clamped[opt_start + 4]]),
        512
    );
}

#[test]
fn encode_query_validates_host_labels_and_wire_length() {
    for bad in [
        "",
        ".",
        ".example.com",
        "example..com",
        "example.com..",
        "-bad.example.com",
        "bad-.example.com",
        "bad host.com",
        "bad/host.com",
        "bad:host.com",
        "bad\0host.com",
    ] {
        assert!(
            matches!(
                encode_query(1, bad, RecordType::A, DEFAULT_EDNS_UDP_PAYLOAD_SIZE),
                Err(DnsError::InvalidHost)
            ),
            "expected InvalidHost for {bad:?}"
        );
    }

    // Reject OPT as query type.
    assert!(matches!(
        encode_query(1, "example.com", RecordType::Opt, 1232),
        Err(DnsError::MalformedPacket)
    ));

    // 63-byte label succeeds; 64-byte label fails.
    let label_63 = "a".repeat(MAX_DNS_LABEL_LEN);
    assert!(normalize_host(&label_63).is_ok());
    let label_64 = "a".repeat(MAX_DNS_LABEL_LEN + 1);
    assert!(matches!(
        normalize_host(&label_64),
        Err(DnsError::InvalidHost)
    ));

    // Wire length exact 255 octets: 3 * (1+63) + (1+61) + 1 = 192 + 62 + 1 = 255.
    let ok_255 = format!(
        "{}.{}.{}.{}",
        "a".repeat(63),
        "b".repeat(63),
        "c".repeat(63),
        "d".repeat(61)
    );
    assert!(encode_query(7, &ok_255, RecordType::A, 1232).is_ok());

    // Wire length 256 octets fails.
    let bad_256 = format!(
        "{}.{}.{}.{}",
        "a".repeat(63),
        "b".repeat(63),
        "c".repeat(63),
        "d".repeat(62)
    );
    assert!(matches!(
        encode_query(7, &bad_256, RecordType::A, 1232),
        Err(DnsError::InvalidHost)
    ));
}

#[test]
fn decode_response_decodes_a_aaaa_and_compressed_cname_chain() {
    // Direct A response with case-insensitive question match and compressed owner name.
    let mut pkt = build_response_head(0x1234, 0x8180, 2, "Example.COM", RecordType::A);
    push_rr_ptr(&mut pkt, 12, RecordType::A, 120, &[93, 184, 216, 34]);
    push_rr_ptr(&mut pkt, 12, RecordType::A, 60, &[93, 184, 216, 35]);

    let decoded = decode_response(
        &pkt,
        0x1234,
        "example.com.",
        RecordType::A,
        DEFAULT_MAX_CNAME_HOPS,
    )
    .expect("decode A");
    assert!(!decoded.truncated);
    assert_eq!(decoded.rcode, 0);
    assert!(decoded.cname_chain.is_empty());
    assert_eq!(
        decoded.records,
        vec![
            DnsIpRecord {
                ip: IpAddr::V4(Ipv4Addr::new(93, 184, 216, 34)),
                ttl: 120,
            },
            DnsIpRecord {
                ip: IpAddr::V4(Ipv4Addr::new(93, 184, 216, 35)),
                ttl: 60,
            },
        ]
    );

    // Multi-hop CNAME chain (out of order in packet!) leading to AAAA record; TTL clamped
    // to minimum CNAME TTL.
    let v6 = Ipv6Addr::new(0x2001, 0x0db8, 0, 0, 0, 0, 0, 1);
    let mut pkt = build_response_head(0x5555, 0x8180, 3, "www.example.com", RecordType::Aaaa);
    let mut hop2_rdata = Vec::new();
    encode_labels("origin.example.com", &mut hop2_rdata);
    // Put hop2 BEFORE hop1 to prove order-independent CNAME chaining.
    push_rr_name(
        &mut pkt,
        "cdn.example.com",
        RecordType::Cname,
        30,
        &hop2_rdata,
    );
    let mut hop1_rdata = Vec::new();
    // Compress ".example.com" suffix by pointing to offset 16 inside QNAME (`\x03www\x07example\x03com\x00`).
    hop1_rdata.push(3);
    hop1_rdata.extend_from_slice(b"cdn");
    hop1_rdata.extend_from_slice(&0xC010u16.to_be_bytes());
    push_rr_ptr(&mut pkt, 12, RecordType::Cname, 90, &hop1_rdata);
    push_rr_name(
        &mut pkt,
        "origin.example.com",
        RecordType::Aaaa,
        300,
        &v6.octets(),
    );

    let decoded = decode_response(&pkt, 0x5555, "www.example.com", RecordType::Aaaa, 8)
        .expect("decode CNAME + AAAA");
    assert_eq!(
        decoded.cname_chain,
        vec!["cdn.example.com", "origin.example.com"]
    );
    assert_eq!(
        decoded.records,
        vec![DnsIpRecord {
            ip: IpAddr::V6(v6),
            ttl: 30,
        }]
    );

    // Unrelated answer owner names are ignored (cannot poison result for queried host).
    let mut unrelated = build_response_head(0x7777, 0x8180, 1, "want.test", RecordType::A);
    push_rr_name(
        &mut unrelated,
        "other.test",
        RecordType::A,
        60,
        &[6, 6, 6, 6],
    );
    let decoded = decode_response(&unrelated, 0x7777, "want.test", RecordType::A, 8)
        .expect("unrelated owner yields NODATA");
    assert!(decoded.records.is_empty());
}

#[test]
fn decode_response_enforces_max_cname_hops_and_rejects_cname_cycles() {
    // 2-hop chain: max_cname_hops = 2 succeeds; max_cname_hops = 1 fails.
    let mut pkt = build_response_head(0x0042, 0x8180, 3, "h0.test", RecordType::A);
    let mut r1 = Vec::new();
    encode_labels("h1.test", &mut r1);
    let mut r2 = Vec::new();
    encode_labels("h2.test", &mut r2);
    push_rr_name(&mut pkt, "h0.test", RecordType::Cname, 60, &r1);
    push_rr_name(&mut pkt, "h1.test", RecordType::Cname, 60, &r2);
    push_rr_name(&mut pkt, "h2.test", RecordType::A, 60, &[10, 0, 0, 1]);

    assert!(decode_response(&pkt, 0x0042, "h0.test", RecordType::A, 2).is_ok());
    assert!(matches!(
        decode_response(&pkt, 0x0042, "h0.test", RecordType::A, 1),
        Err(DnsError::TooManyCnameHops)
    ));

    // 2-node CNAME cycle: a.test -> b.test -> a.test.
    let mut cyc = build_response_head(0x0043, 0x8180, 2, "a.test", RecordType::A);
    let mut to_b = Vec::new();
    encode_labels("b.test", &mut to_b);
    let mut to_a = Vec::new();
    encode_labels("a.test", &mut to_a);
    push_rr_name(&mut cyc, "a.test", RecordType::Cname, 60, &to_b);
    push_rr_name(&mut cyc, "b.test", RecordType::Cname, 60, &to_a);
    assert!(matches!(
        decode_response(&cyc, 0x0043, "a.test", RecordType::A, 8),
        Err(DnsError::TooManyCnameHops)
    ));
}

#[test]
fn decode_response_handles_rcodes_truncation_and_mismatches() {
    // NXDOMAIN (RCODE = 3).
    let nx = build_response_head(1, 0x8183, 0, "missing.test", RecordType::A);
    assert!(matches!(
        decode_response(&nx, 1, "missing.test", RecordType::A, 8),
        Err(DnsError::NxDomain)
    ));

    // SERVFAIL (RCODE = 2).
    let sf = build_response_head(1, 0x8182, 0, "fail.test", RecordType::A);
    assert!(matches!(
        decode_response(&sf, 1, "fail.test", RecordType::A, 8),
        Err(DnsError::ServerFailure)
    ));

    // REFUSED (RCODE = 5).
    let rf = build_response_head(1, 0x8185, 0, "refused.test", RecordType::A);
    assert!(matches!(
        decode_response(&rf, 1, "refused.test", RecordType::A, 8),
        Err(DnsError::Refused)
    ));

    // TC = 1 returns truncated=true even when ANCOUNT=5 and answer section is truncated!
    let mut tc = build_response_head(9, 0x8380, 5, "big.test", RecordType::A);
    tc.extend_from_slice(&[0xC0, 0x0C, 0x00]); // partial cut-off RR
    let decoded = decode_response(&tc, 9, "big.test", RecordType::A, 8)
        .expect("TC=1 accepted for TCP fallback");
    assert!(decoded.truncated);
    assert!(decoded.records.is_empty());

    // Mismatched txid, QR=0, wrong qname, wrong qtype, short packet.
    let ok = build_response_head(0xABCD, 0x8180, 0, "ok.test", RecordType::A);
    assert!(matches!(
        decode_response(&ok[..11], 0xABCD, "ok.test", RecordType::A, 8),
        Err(DnsError::MalformedPacket)
    ));
    assert!(matches!(
        decode_response(&ok, 0x9999, "ok.test", RecordType::A, 8),
        Err(DnsError::MalformedPacket)
    ));
    assert!(matches!(
        decode_response(&ok, 0xABCD, "other.test", RecordType::A, 8),
        Err(DnsError::MalformedPacket)
    ));
    assert!(matches!(
        decode_response(&ok, 0xABCD, "ok.test", RecordType::Aaaa, 8),
        Err(DnsError::MalformedPacket)
    ));
    let mut query_qr0 = ok.clone();
    query_qr0[2] &= !0x80; // clear QR bit
    assert!(matches!(
        decode_response(&query_qr0, 0xABCD, "ok.test", RecordType::A, 8),
        Err(DnsError::MalformedPacket)
    ));

    // Invalid A rdlength (3 bytes instead of 4).
    let mut bad_a = build_response_head(1, 0x8180, 1, "bad.test", RecordType::A);
    push_rr_ptr(&mut bad_a, 12, RecordType::A, 60, &[1, 2, 3]);
    assert!(matches!(
        decode_response(&bad_a, 1, "bad.test", RecordType::A, 8),
        Err(DnsError::MalformedPacket)
    ));
}

#[test]
fn decode_name_compression_pointer_loop_and_bounds_corpus() {
    // 1. Self-pointer at offset 12: `0xC0 0x0C`.
    let mut self_ptr = vec![0u8; 14];
    self_ptr[12] = 0xC0;
    self_ptr[13] = 0x0C;
    assert!(matches!(
        decode_name(&self_ptr, 12),
        Err(DnsError::MalformedPacket)
    ));

    // 2. Pointer into DNS header (offset < 12).
    let mut hdr_ptr = vec![0u8; 16];
    hdr_ptr[14] = 0xC0;
    hdr_ptr[15] = 0x0B; // byte 11 is still inside header
    assert!(matches!(
        decode_name(&hdr_ptr, 14),
        Err(DnsError::MalformedPacket)
    ));

    // 3. Forward pointer jump (12 -> 14).
    let mut fwd_ptr = vec![0u8; 20];
    fwd_ptr[12] = 0xC0;
    fwd_ptr[13] = 0x0E;
    fwd_ptr[14] = 0x00;
    assert!(matches!(
        decode_name(&fwd_ptr, 12),
        Err(DnsError::MalformedPacket)
    ));

    // 4. Label-advance cycle (`19 -> 14 -> label(5 bytes: \x04abcd) -> 19`).
    // Checking `ptr < current_cursor` alone would fail to catch this because reading
    // `\x04abcd` advances cursor from 14 to 19, where `14 < 19` would repeat forever.
    // Strictly monotonic `ptr < min_visited_offset` rejects on the second jump!
    let mut label_cycle = vec![0u8; 22];
    label_cycle[14] = 4; // label len = 4 ("abcd"), spans bytes 14..19
    label_cycle[15..19].copy_from_slice(b"abcd");
    label_cycle[19] = 0xC0; // pointer at offset 19 -> offset 14
    label_cycle[20] = 14;
    assert!(matches!(
        decode_name(&label_cycle, 19),
        Err(DnsError::MalformedPacket)
    ));

    // 5. Reserved label types `0b01` (0x40, also covers length 64) and `0b10` (0x80).
    for reserved in [0x40u8, 0x41, 0x7F, 0x80, 0xBF] {
        let mut pkt = vec![0u8; 128];
        pkt[12] = reserved;
        assert!(
            matches!(decode_name(&pkt, 12), Err(DnsError::MalformedPacket)),
            "reserved label prefix {reserved:#04x} must fail"
        );
    }

    // 6. Jump count bound: 16 strictly decreasing jumps succeed; 17 jumps fail.
    let build_jump_chain = |num_jumps: usize| -> (Vec<u8>, usize) {
        let mut pkt = vec![0u8; 12];
        // Offset 12: root label `0x00` (1 byte).
        pkt.push(0);
        let mut prev_offset = 12usize;
        // Each hop adds label `\x01a` (2 bytes) + 2-byte pointer to `prev_offset`.
        for _ in 0..num_jumps {
            let this_offset = pkt.len();
            pkt.push(1);
            pkt.push(b'a');
            pkt.extend_from_slice(&(0xC000u16 | (prev_offset as u16)).to_be_bytes());
            prev_offset = this_offset;
        }
        (pkt, prev_offset)
    };
    let (ok_16, start_16) = build_jump_chain(MAX_COMPRESSION_JUMPS);
    let (name_16, end_16) = decode_name(&ok_16, start_16).expect("16 jumps allowed");
    assert_eq!(name_16.split('.').count(), MAX_COMPRESSION_JUMPS);
    assert_eq!(end_16, start_16 + 4);

    let (bad_17, start_17) = build_jump_chain(MAX_COMPRESSION_JUMPS + 1);
    assert!(matches!(
        decode_name(&bad_17, start_17),
        Err(DnsError::MalformedPacket)
    ));

    // 7. Expanded wire length > 255 octets via compression pointers fails.
    // Construct 4 labels of 63 bytes each (4 * 64 + 1 = 257 > 255) chained via 3 jumps.
    let mut big = vec![0u8; 12];
    let o0 = big.len();
    big.push(63);
    big.extend_from_slice(&[b'a'; 63]);
    big.push(0); // o0 = 64 + 1 = 65 wire bytes
    let mut prev = o0;
    for ch in *b"bcd" {
        let cur = big.len();
        big.push(63);
        big.extend_from_slice(&[ch; 63]);
        big.extend_from_slice(&(0xC000u16 | (prev as u16)).to_be_bytes());
        prev = cur;
    }
    assert!(matches!(
        decode_name(&big, prev),
        Err(DnsError::MalformedPacket)
    ));

    // 8. Truncated compression pointer (only 1 byte left) and embedded dot in label.
    let mut trunc_ptr = vec![0u8; 13];
    trunc_ptr[12] = 0xC0;
    assert!(matches!(
        decode_name(&trunc_ptr, 12),
        Err(DnsError::MalformedPacket)
    ));

    let mut dot_label = vec![0u8; 12];
    dot_label.push(3);
    dot_label.extend_from_slice(b"a.b");
    dot_label.push(0);
    assert!(matches!(
        decode_name(&dot_label, 12),
        Err(DnsError::MalformedPacket)
    ));

    // Exact 255-octet wire name decodes cleanly.
    let mut exact_255 = vec![0u8; 12];
    for (len, ch) in [(63usize, b'a'), (63, b'b'), (63, b'c'), (61, b'd')] {
        exact_255.push(len as u8);
        exact_255.extend(std::iter::repeat_n(ch, len));
    }
    exact_255.push(0);
    assert_eq!(exact_255.len() - 12, MAX_DNS_WIRE_NAME_LEN);
    let (decoded_255, end_255) = decode_name(&exact_255, 12).expect("255 wire bytes valid");
    assert_eq!(end_255, exact_255.len());
    assert_eq!(decoded_255.len(), 253);
}

#[test]
fn parse_ip_literal_handles_ipv4_ipv6_and_bracketed_ipv6() {
    assert_eq!(
        parse_ip_literal("127.0.0.1"),
        Some(IpAddr::V4(Ipv4Addr::LOCALHOST))
    );
    assert_eq!(
        parse_ip_literal("::1"),
        Some(IpAddr::V6(Ipv6Addr::LOCALHOST))
    );
    assert_eq!(
        parse_ip_literal("[::1]"),
        Some(IpAddr::V6(Ipv6Addr::LOCALHOST))
    );
    assert_eq!(
        parse_ip_literal("[2001:db8::42]"),
        Some(IpAddr::V6(Ipv6Addr::new(
            0x2001, 0xdb8, 0, 0, 0, 0, 0, 0x42
        )))
    );
    assert_eq!(parse_ip_literal("[127.0.0.1]"), None);
    assert_eq!(parse_ip_literal("127.0.0.1:80"), None);
    assert_eq!(parse_ip_literal("localhost"), None);
    assert_eq!(parse_ip_literal(""), None);
}

#[test]
fn parse_hosts_file_parses_unix_and_windows_formats() {
    let sample = "\
# Comment line
\r\n
127.0.0.1   localhost LOCALHOST. local.test # inline comment\r\n
::1\tlocalhost ip6-localhost\n
127.0.0.1   localhost
10.0.0.5    api.internal
not-an-ip   ignored.host
fe80::1%eth0 scoped-ignored.host
";
    let hosts = parse_hosts_file(sample);
    assert_eq!(
        hosts.get("localhost"),
        Some(&vec![
            IpAddr::V4(Ipv4Addr::LOCALHOST),
            IpAddr::V6(Ipv6Addr::LOCALHOST),
        ])
    );
    assert_eq!(
        hosts.get("local.test"),
        Some(&vec![IpAddr::V4(Ipv4Addr::LOCALHOST)])
    );
    assert_eq!(
        hosts.get("ip6-localhost"),
        Some(&vec![IpAddr::V6(Ipv6Addr::LOCALHOST)])
    );
    assert_eq!(
        hosts.get("api.internal"),
        Some(&vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 5))])
    );
    assert!(!hosts.contains_key("ignored.host"));
    assert!(!hosts.contains_key("scoped-ignored.host"));
}

#[test]
fn dns_cache_enforces_capacity_lru_ttl_clamping_and_expiration() {
    let t0 = Instant::now();
    let ip1 = vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1))];
    let ip2 = vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2))];
    let ip3 = vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 3))];

    // Capacity 0 disables caching completely.
    let mut disabled = DnsCache::new(0, Duration::from_secs(1), Duration::from_secs(60));
    disabled.insert(
        "a.test",
        IpFamilyPreference::V4Only,
        ip1.clone(),
        Duration::from_secs(30),
        t0,
    );
    assert!(disabled.is_empty());
    assert_eq!(disabled.get("a.test", IpFamilyPreference::V4Only, t0), None);

    // TTL clamping: min_ttl = 5s, max_ttl = 30s.
    let mut cache = DnsCache::new(2, Duration::from_secs(5), Duration::from_secs(30));
    // Insert with raw TTL 1s -> clamped up to 5s.
    cache.insert(
        "short.test",
        IpFamilyPreference::V4Only,
        ip1.clone(),
        Duration::from_secs(1),
        t0,
    );
    assert_eq!(
        cache.get(
            "short.test",
            IpFamilyPreference::V4Only,
            t0 + Duration::from_secs(4)
        ),
        Some(ip1.clone())
    );
    assert_eq!(
        cache.get(
            "short.test",
            IpFamilyPreference::V4Only,
            t0 + Duration::from_secs(5)
        ),
        None
    );

    // Insert with raw TTL 999s -> clamped down to 30s.
    cache.insert(
        "long.test",
        IpFamilyPreference::V4Only,
        ip1.clone(),
        Duration::from_secs(999),
        t0,
    );
    assert_eq!(
        cache.get(
            "long.test",
            IpFamilyPreference::V4Only,
            t0 + Duration::from_secs(29)
        ),
        Some(ip1.clone())
    );
    assert_eq!(
        cache.get(
            "long.test",
            IpFamilyPreference::V4Only,
            t0 + Duration::from_secs(30)
        ),
        None
    );

    // LRU eviction with capacity 2: insert a, insert b, touch a, insert c -> b evicted!
    cache.insert(
        "a.test",
        IpFamilyPreference::V4Only,
        ip1.clone(),
        Duration::from_secs(20),
        t0,
    );
    cache.insert(
        "b.test",
        IpFamilyPreference::V4Only,
        ip2.clone(),
        Duration::from_secs(20),
        t0,
    );
    // Touch a.test so b.test becomes LRU.
    assert_eq!(
        cache.get("a.test", IpFamilyPreference::V4Only, t0),
        Some(ip1.clone())
    );
    cache.insert(
        "c.test",
        IpFamilyPreference::V4Only,
        ip3.clone(),
        Duration::from_secs(20),
        t0,
    );
    assert_eq!(cache.len(), 2);
    assert_eq!(cache.get("b.test", IpFamilyPreference::V4Only, t0), None);
    assert_eq!(
        cache.get("a.test", IpFamilyPreference::V4Only, t0),
        Some(ip1)
    );
    assert_eq!(
        cache.get("c.test", IpFamilyPreference::V4Only, t0),
        Some(ip3)
    );

    // Reconfigure with clear=false shrinks to new capacity; clear=true empties cache.
    cache.reconfigure(1, Duration::from_secs(5), Duration::from_secs(30), false);
    assert_eq!(cache.len(), 1);
    cache.reconfigure(4, Duration::from_secs(5), Duration::from_secs(30), true);
    assert!(cache.is_empty());
}

#[test]
fn dns_resolver_config_validation_rejects_out_of_range_values() {
    let mut cfg = DnsResolverConfig::default();
    assert!(cfg.validate().is_ok());
    assert_eq!(cfg.validate_with_servers(), Err(DnsConfigError::NoServers));

    cfg.servers
        .push(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 53)));
    assert!(cfg.validate_with_servers().is_ok());

    for bad_edns in [0u16, 511, 4097, u16::MAX] {
        let mut c = cfg.clone();
        c.edns_udp_payload_size = bad_edns;
        let err = c.validate().unwrap_err();
        assert_eq!(err, DnsConfigError::InvalidEdnsPayloadSize(bad_edns));
        assert!(err.to_string().contains(&bad_edns.to_string()));
    }

    let mut zero_timeout = cfg.clone();
    zero_timeout.query_timeout = Duration::ZERO;
    assert_eq!(
        zero_timeout.validate(),
        Err(DnsConfigError::ZeroQueryTimeout)
    );

    let mut zero_attempts = cfg.clone();
    zero_attempts.max_attempts_per_server = 0;
    assert_eq!(
        zero_attempts.validate(),
        Err(DnsConfigError::ZeroMaxAttempts)
    );

    let mut bad_ttl = cfg.clone();
    bad_ttl.min_ttl = Duration::from_secs(10);
    bad_ttl.max_ttl = Duration::from_secs(5);
    assert_eq!(
        bad_ttl.validate(),
        Err(DnsConfigError::InvalidTtlBounds {
            min_ttl: Duration::from_secs(10),
            max_ttl: Duration::from_secs(5),
        })
    );

    let mut bad_static = cfg.clone();
    bad_static.static_hosts.insert(
        "bad..host".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::LOCALHOST)],
    );
    assert_eq!(
        bad_static.validate(),
        Err(DnsConfigError::InvalidStaticHost("bad..host".to_owned()))
    );
    assert_eq!(
        DnsConfigSnapshot::new(bad_static),
        Err(DnsConfigError::InvalidStaticHost("bad..host".to_owned()))
    );

    // Snapshot normalizes static hosts keys.
    let mut snap_cfg = cfg;
    snap_cfg.static_hosts.insert(
        "Service.LOCAL.".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::LOCALHOST)],
    );
    let snap = DnsConfigSnapshot::new(snap_cfg).expect("valid snapshot");
    assert_eq!(
        snap.lookup_static("service.local"),
        Some(&[IpAddr::V4(Ipv4Addr::LOCALHOST)][..])
    );
}

#[test]
fn dns_cancel_handle_is_idempotent() {
    let flag = Arc::new(AtomicBool::new(false));
    let hook_calls = Arc::new(AtomicUsize::new(0));
    let hook_counter = hook_calls.clone();
    let handle = DnsCancelHandle::with_hook(
        flag.clone(),
        Arc::new(move || {
            hook_counter.fetch_add(1, Ordering::AcqRel);
        }),
    );
    assert!(!handle.is_canceled());
    handle.cancel();
    handle.cancel();
    assert!(handle.is_canceled());
    assert!(flag.load(Ordering::Acquire));
    assert_eq!(hook_calls.load(Ordering::Acquire), 1);
}

#[test]
fn parse_resolv_conf_handles_nameservers_comments_search_domain_and_ndots() {
    let sample = "\
# Leading hash comment\r\n\
; Leading semicolon comment\n\
nameserver 10.96.0.10 # inline hash\r\n\
nameserver 10.96.0.10 ; duplicate ignored\n\
nameserver 2001:4860:4860::8888\n\
nameserver 2001:4860:4860::8888 ; duplicate v6 ignored\n\
nameserver fe80::1%eth0 ; zone-scoped IPv6 ignored\n\
nameserver not-an-ip\n\
nameserver [::1]\n\
domain first.example ignored.second\n\
search .Default.Svc.Cluster.Local. svc.cluster.local. CLUSTER.LOCAL svc.cluster.local ..bad.dot bad.dot.. a..b . ..\n\
options timeout:2 ndots:5 attempts:3\n\
options ndots:+2 ndots:-1 ndots:abc ndots:\n\
";
    let parsed = parse_resolv_conf(sample);
    assert_eq!(
        parsed,
        ResolvConf {
            nameservers: vec![
                SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 96, 0, 10)), 53),
                SocketAddr::new(
                    IpAddr::V6(Ipv6Addr::new(0x2001, 0x4860, 0x4860, 0, 0, 0, 0, 0x8888)),
                    53,
                ),
            ],
            search_domains: vec![
                "default.svc.cluster.local".to_owned(),
                "svc.cluster.local".to_owned(),
                "cluster.local".to_owned(),
            ],
            ndots: 5,
        }
    );

    // Last-wins: domain overrides prior search, and empty search or bare domain clears earlier entries.
    let domain_wins = parse_resolv_conf("search a.local b.local\ndomain Only.One. extra.ignored\n");
    assert_eq!(domain_wins.search_domains, vec!["only.one".to_owned()]);
    assert_eq!(domain_wins.ndots, DEFAULT_NDOTS);

    let cleared_by_search = parse_resolv_conf("domain kept.local\nsearch   # cleared\n");
    assert!(cleared_by_search.search_domains.is_empty());

    let cleared_by_bare_domain =
        parse_resolv_conf("search kept.local other.local\ndomain  ; bare\n");
    assert!(cleared_by_bare_domain.search_domains.is_empty());

    // ndots edge cases: 0, 15, >15, u8::MAX (255), u8::MAX+1 (256), >u32::MAX, and invalid tokens.
    assert_eq!(parse_resolv_conf("options ndots:0\n").ndots, 0);
    assert_eq!(parse_resolv_conf("options ndots:15\n").ndots, MAX_NDOTS);
    assert_eq!(parse_resolv_conf("options ndots:16\n").ndots, MAX_NDOTS);
    assert_eq!(parse_resolv_conf("options ndots:255\n").ndots, MAX_NDOTS);
    assert_eq!(parse_resolv_conf("options ndots:256\n").ndots, MAX_NDOTS);
    assert_eq!(
        parse_resolv_conf("options ndots:9999999999999999999999999\n").ndots,
        MAX_NDOTS
    );
    assert_eq!(parse_resolv_conf("options ndots:+5\n").ndots, DEFAULT_NDOTS);
    assert_eq!(parse_resolv_conf("options ndots:-1\n").ndots, DEFAULT_NDOTS);
    assert_eq!(
        parse_resolv_conf("options ndots:5\noptions ndots:2\n").ndots,
        2
    );

    // Search domain normalization rejects repeated leading/trailing/internal dots.
    assert_eq!(
        normalize_search_domain(".Example.COM.").unwrap(),
        "example.com"
    );
    for bad in [
        "", ".", "..", "...", "..a.com", "a.com..", "a..com", "-a.com", "a-.com",
    ] {
        assert!(
            matches!(normalize_search_domain(bad), Err(DnsError::InvalidHost)),
            "expected InvalidHost for {bad:?}"
        );
    }
}

#[test]
fn read_bounded_text_and_from_system_texts_behave_deterministically() {
    // Under bound and exact bound keep complete input even without trailing newline.
    let short = b"nameserver 1.1.1.1";
    assert_eq!(
        read_bounded_text(&short[..], 64).as_deref(),
        Some("nameserver 1.1.1.1")
    );
    assert_eq!(
        read_bounded_text(&short[..], short.len()).as_deref(),
        Some("nameserver 1.1.1.1")
    );

    // Oversized input truncates cleanly at the last newline within the bound.
    let multi = b"nameserver 1.1.1.1\nnameserver 8.8.8.8\nnameserver 9.9.9.9\n";
    let truncated = read_bounded_text(&multi[..], 28).expect("keeps first full line");
    assert_eq!(truncated, "nameserver 1.1.1.1\n");

    // Oversized input without any newline inside the bound drops partial data cleanly.
    let no_newline = b"nameserver 1.1.1.1 without newline";
    assert_eq!(read_bounded_text(&no_newline[..], 10), None);

    // (None, None) matches DnsResolverConfig::default() exactly.
    let empty_cfg = DnsResolverConfig::from_system_texts(None, None);
    assert_eq!(empty_cfg, DnsResolverConfig::default());

    // (Some(_), None) populates resolv.conf fields and leaves static_hosts empty.
    let resolv_only = DnsResolverConfig::from_system_texts(
        Some("nameserver 127.0.0.53\nsearch svc.local\noptions ndots:5\n"),
        None,
    );
    assert_eq!(
        resolv_only.servers,
        vec![SocketAddr::new(
            IpAddr::V4(Ipv4Addr::new(127, 0, 0, 53)),
            53
        )]
    );
    assert_eq!(resolv_only.search_domains, vec!["svc.local".to_owned()]);
    assert_eq!(resolv_only.ndots, 5);
    assert!(resolv_only.static_hosts.is_empty());
    assert!(resolv_only.validate().is_ok());

    // (None, Some(_)) populates static_hosts and leaves resolv.conf fields at defaults.
    let hosts_only = DnsResolverConfig::from_system_texts(None, Some("127.0.0.1 localhost db\n"));
    assert!(hosts_only.servers.is_empty());
    assert!(hosts_only.search_domains.is_empty());
    assert_eq!(hosts_only.ndots, DEFAULT_NDOTS);
    assert_eq!(
        hosts_only.static_hosts.get("db"),
        Some(&vec![IpAddr::V4(Ipv4Addr::LOCALHOST)])
    );
    assert!(hosts_only.validate().is_ok());

    // (Some(_), Some(_)) combines both sources.
    let both = DnsResolverConfig::from_system_texts(
        Some("nameserver 127.0.0.53\nsearch svc.local\noptions ndots:5\n"),
        Some("127.0.0.1 localhost db\n"),
    );
    assert_eq!(both.servers, resolv_only.servers);
    assert_eq!(both.search_domains, resolv_only.search_domains);
    assert_eq!(both.ndots, 5);
    assert_eq!(both.static_hosts, hosts_only.static_hosts);
    assert!(both.validate().is_ok());
}

#[test]
fn config_and_snapshot_validate_search_domains_ndots_and_expand_candidates() {
    let mut cfg = DnsResolverConfig::default();
    assert_eq!(cfg.ndots, DEFAULT_NDOTS);
    assert!(cfg.search_domains.is_empty());

    // Out-of-range ndots rejected with rejected value in error.
    let mut bad_ndots = cfg.clone();
    bad_ndots.ndots = MAX_NDOTS + 1;
    let err = bad_ndots.validate().unwrap_err();
    assert_eq!(err, DnsConfigError::InvalidNdots(16));
    assert!(err.to_string().contains("16"));
    assert_eq!(
        DnsConfigSnapshot::new(bad_ndots),
        Err(DnsConfigError::InvalidNdots(16))
    );

    // Invalid search domain rejected by both validate() and DnsConfigSnapshot::new().
    for bad_domain in [
        "",
        ".",
        "..corp.local",
        "corp.local..",
        "corp..local",
        "bad host",
    ] {
        let mut bad_cfg = cfg.clone();
        bad_cfg.search_domains.push(bad_domain.to_owned());
        assert_eq!(
            bad_cfg.validate(),
            Err(DnsConfigError::InvalidSearchDomain(bad_domain.to_owned()))
        );
        assert_eq!(
            DnsConfigSnapshot::new(bad_cfg),
            Err(DnsConfigError::InvalidSearchDomain(bad_domain.to_owned()))
        );
    }

    // Valid snapshot normalizes and deduplicates search domains.
    cfg.ndots = 5;
    cfg.search_domains = vec![
        "Default.Svc.Cluster.Local.".to_owned(),
        ".svc.cluster.local".to_owned(),
        "SVC.CLUSTER.LOCAL.".to_owned(),
        "cluster.local".to_owned(),
    ];
    cfg.static_hosts.insert(
        "LocalDb".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 9))],
    );
    let snap = DnsConfigSnapshot::new(cfg).expect("valid snapshot");
    assert_eq!(snap.ndots(), 5);
    assert_eq!(
        snap.search_domains(),
        &[
            "default.svc.cluster.local".to_owned(),
            "svc.cluster.local".to_owned(),
            "cluster.local".to_owned(),
        ]
    );

    // Short service name with dot_count (0) < ndots (5): search suffixes first, bare last.
    assert_eq!(
        snap.resolve_candidates("api").unwrap(),
        vec![
            "api.default.svc.cluster.local",
            "api.svc.cluster.local",
            "api.cluster.local",
            "api",
        ]
    );

    // Host with dot_count (5) >= ndots (5): bare first, then search suffixes.
    assert_eq!(
        snap.resolve_candidates("a.b.c.d.e.f").unwrap(),
        vec![
            "a.b.c.d.e.f",
            "a.b.c.d.e.f.default.svc.cluster.local",
            "a.b.c.d.e.f.svc.cluster.local",
            "a.b.c.d.e.f.cluster.local",
        ]
    );

    // Trailing-dot FQDN bypasses search domains even when dot_count < ndots.
    assert_eq!(
        snap.resolve_candidates("api.internal.").unwrap(),
        vec!["api.internal"]
    );

    // `files dns` static host precedence: bare placed FIRST even when dot_count < ndots.
    assert_eq!(
        snap.resolve_candidates("LOCALDB").unwrap(),
        vec![
            "localdb",
            "localdb.default.svc.cluster.local",
            "localdb.svc.cluster.local",
            "localdb.cluster.local",
        ]
    );

    // Overlong (> 253 bytes) and invalid search_domains entries are skipped, exact 253-byte
    // candidates stay, and standalone expand_search_candidates deduplicates case-insensitively.
    let long_label = "a".repeat(60);
    let long_host = format!("{long_label}.{long_label}.{long_label}.{long_label}");
    assert_eq!(long_host.len(), 243);
    // 243 + 1 + 9 = 253 (fits), 243 + 1 + 10 = 254 (filtered).
    let domains = vec![
        "..invalid.domain".to_owned(),
        "1234567890".to_owned(),
        "Fit9Chars".to_owned(),
        "fit9chars.".to_owned(),
    ];
    let expanded = expand_search_candidates(&long_host, &domains, 5, |_| false).unwrap();
    assert_eq!(expanded.len(), 2);
    assert_eq!(expanded[0].len(), MAX_DNS_NAME_TEXT_LEN);
    assert_eq!(expanded[0], format!("{long_host}.fit9chars"));
    assert_eq!(expanded[1], long_host);
}
