//! Lattice-native, non-blocking, immediately cancellable RFC 1035 / RFC 6891 (EDNS0) DNS
//! resolver.
//!
//! This module provides:
//! - [`codec`]: pure sans-IO RFC 1035 / EDNS0 query encoding and strict response decoding with
//!   strictly monotonic compression-pointer loop defense (`#![forbid(unsafe_code)]`, portable to
//!   all targets and Miri-clean).
//! - [`DnsResolverConfig`], [`DnsConfigSnapshot`], [`parse_hosts_file`], and [`DnsCache`]:
//!   explicitly validated configuration, immutable config snapshots for lock-free live reload
//!   (`ES-7`), `/etc/hosts` / Windows hosts parsing, and bounded TTL caching.
//! - [`DnsResolver`] and [`DnsCancelHandle`]: non-blocking continuation-based resolver boundary
//!   with refusal semantics (`Refused<DnsContinuation>`) and immediate in-flight cancellation.
//! - [`AsyncDnsResolver`] (on Linux, Android, and Windows): single-writer `Station` +
//!   `SourceCell` resolver over `euhedral_io::AsyncIo` UDP (with `meta.peer` spoofing rejection
//!   and address-family-matched ephemeral binds), RFC 1035 `TC == 1` TCP fallback, multi-server
//!   retries, and non-refusable `ControlInbox` live config reload.

use std::collections::{BTreeMap, HashMap};
use std::error::Error;
use std::fmt;
use std::io;
use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use euhedral_core::frames::FrameBox;

use crate::error::Refused;

/// Default EDNS0 UDP payload size (RFC 6891 / DNS Flag Day 2020), avoiding IP fragmentation.
pub const DEFAULT_EDNS_UDP_PAYLOAD_SIZE: u16 = 1232;

/// Minimum permitted EDNS0 UDP payload size in [`DnsResolverConfig`].
pub const MIN_EDNS_UDP_PAYLOAD_SIZE: u16 = 512;

/// Maximum permitted EDNS0 UDP payload size in [`DnsResolverConfig`].
pub const MAX_EDNS_UDP_PAYLOAD_SIZE: u16 = 4096;

/// Default maximum `CNAME` chain hops followed in a single DNS response.
pub const DEFAULT_MAX_CNAME_HOPS: u8 = 8;

/// Default per-attempt UDP/TCP query timeout.
pub const DEFAULT_QUERY_TIMEOUT: Duration = Duration::from_secs(2);

/// Default attempts per configured upstream nameserver before falling back to the next server.
pub const DEFAULT_MAX_ATTEMPTS_PER_SERVER: u32 = 2;

/// Default bounded [`DnsCache`] entry capacity.
pub const DEFAULT_CACHE_CAPACITY: usize = 1024;

/// Default lower TTL clamp applied to cached DNS records.
pub const DEFAULT_MIN_TTL: Duration = Duration::from_secs(1);

/// Default upper TTL clamp applied to cached DNS records.
pub const DEFAULT_MAX_TTL: Duration = Duration::from_secs(3600);

/// Maximum RFC 1035 wire-format domain name length in octets (including root null terminator).
pub const MAX_DNS_WIRE_NAME_LEN: usize = 255;

/// Maximum RFC 1035 label length in octets.
pub const MAX_DNS_LABEL_LEN: usize = 63;

/// Maximum compression pointer jumps permitted while decoding a single domain name.
pub const MAX_COMPRESSION_JUMPS: usize = 16;

/// DNS header length in bytes (RFC 1035 section 4.1.1).
const DNS_HEADER_LEN: usize = 12;

/// DNS `IN` class (Internet).
const DNS_CLASS_IN: u16 = 1;

/// DNS header flag bits.
const FLAG_QR: u16 = 0x8000;
const FLAG_TC: u16 = 0x0200;
const FLAG_RD: u16 = 0x0100;
const MASK_RCODE: u16 = 0x000F;

/// DNS RCODE values (RFC 1035 section 4.1.1).
const RCODE_NOERROR: u8 = 0;
const RCODE_NXDOMAIN: u8 = 3;
const RCODE_REFUSED: u8 = 5;

/// Supported RFC 1035 / RFC 6891 DNS resource record types.
#[repr(u16)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordType {
    /// IPv4 host address (`1`).
    A = 1,
    /// Canonical name alias (`5`).
    Cname = 5,
    /// IPv6 host address (`28`).
    Aaaa = 28,
    /// EDNS0 option pseudo-record (`41`, RFC 6891).
    Opt = 41,
}

impl RecordType {
    /// Returns the 16-bit wire type code.
    #[inline]
    pub const fn as_u16(self) -> u16 {
        self as u16
    }

    /// Decodes a [`RecordType`] from its 16-bit wire type code.
    #[inline]
    pub const fn from_u16(raw: u16) -> Option<Self> {
        match raw {
            1 => Some(Self::A),
            5 => Some(Self::Cname),
            28 => Some(Self::Aaaa),
            41 => Some(Self::Opt),
            _ => None,
        }
    }
}

/// Address-family preference controlling which DNS record types are queried and how resolved
/// IP addresses are ordered.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum IpFamilyPreference {
    /// Query both `AAAA` and `A`, ordering IPv6 addresses before IPv4.
    #[default]
    DualStackPreferV6 = 0,
    /// Query both `A` and `AAAA`, ordering IPv4 addresses before IPv6.
    DualStackPreferV4 = 1,
    /// Query only `A` (IPv4) records.
    V4Only = 2,
    /// Query only `AAAA` (IPv6) records.
    V6Only = 3,
}

impl IpFamilyPreference {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes an [`IpFamilyPreference`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::DualStackPreferV6),
            1 => Some(Self::DualStackPreferV4),
            2 => Some(Self::V4Only),
            3 => Some(Self::V6Only),
            _ => None,
        }
    }

    #[inline]
    const fn wants_v4(self) -> bool {
        !matches!(self, Self::V6Only)
    }

    #[inline]
    const fn wants_v6(self) -> bool {
        !matches!(self, Self::V4Only)
    }
}

/// Errors produced by DNS encoding, decoding, or asynchronous resolution.
#[derive(Debug)]
pub enum DnsError {
    /// Hostname failed RFC 1035 label or wire-length validation.
    InvalidHost,
    /// Network resolution was required but no upstream nameservers are configured.
    NoServers,
    /// DNS packet violated RFC 1035 framing, header/question invariants, or pointer bounds.
    MalformedPacket,
    /// Authoritative non-existent domain (`RCODE = 3`, `NXDOMAIN`).
    NxDomain,
    /// Nameserver returned a failure response (`SERVFAIL`, `FORMERR`, `NOTIMP`, or other error).
    ServerFailure,
    /// Resolution succeeded with `NOERROR` but returned zero matching IP records.
    NoRecords,
    /// Per-attempt timeout or overall caller deadline expired before resolution finished.
    Timeout,
    /// Resolution was canceled by the caller or resolver shutdown.
    Canceled,
    /// Underlying socket or transport I/O error.
    Io(io::Error),
    /// Nameserver refused the query (`RCODE = 5`, `REFUSED`).
    Refused,
    /// Response `CNAME` chain exceeded `max_cname_hops` or formed a cycle.
    TooManyCnameHops,
}

impl fmt::Display for DnsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidHost => f.write_str("invalid DNS hostname"),
            Self::NoServers => f.write_str("no upstream DNS servers configured"),
            Self::MalformedPacket => f.write_str("malformed DNS packet"),
            Self::NxDomain => f.write_str("DNS domain does not exist (NXDOMAIN)"),
            Self::ServerFailure => f.write_str("DNS server returned failure"),
            Self::NoRecords => f.write_str("DNS query returned no matching IP records"),
            Self::Timeout => f.write_str("DNS query timed out"),
            Self::Canceled => f.write_str("DNS query was canceled"),
            Self::Io(err) => write!(f, "DNS transport I/O error: {err}"),
            Self::Refused => f.write_str("DNS server refused query (REFUSED)"),
            Self::TooManyCnameHops => f.write_str("DNS CNAME chain exceeded hop limit or looped"),
        }
    }
}

impl Error for DnsError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            _ => None,
        }
    }
}

/// Validation or startup error for [`DnsResolverConfig`], [`DnsConfigSnapshot`], or
/// [`AsyncDnsResolver`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DnsConfigError {
    /// `edns_udp_payload_size` was outside `512..=4096`.
    InvalidEdnsPayloadSize(u16),
    /// `query_timeout` was zero.
    ZeroQueryTimeout,
    /// `max_attempts_per_server` was zero.
    ZeroMaxAttempts,
    /// `max_ttl` was strictly less than `min_ttl`.
    InvalidTtlBounds {
        min_ttl: Duration,
        max_ttl: Duration,
    },
    /// A key in `static_hosts` failed RFC 1035 hostname validation.
    InvalidStaticHost(String),
    /// Upstream `servers` list was empty when network servers were explicitly required.
    NoServers,
    /// Attaching the resolver source to the `ControlPlaneLattice` failed.
    LatticeAttachFailed,
}

impl fmt::Display for DnsConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidEdnsPayloadSize(size) => write!(
                f,
                "edns_udp_payload_size must be in {MIN_EDNS_UDP_PAYLOAD_SIZE}..={MAX_EDNS_UDP_PAYLOAD_SIZE}, got {size}"
            ),
            Self::ZeroQueryTimeout => f.write_str("query_timeout must be greater than zero"),
            Self::ZeroMaxAttempts => {
                f.write_str("max_attempts_per_server must be at least 1, got 0")
            }
            Self::InvalidTtlBounds { min_ttl, max_ttl } => write!(
                f,
                "max_ttl ({max_ttl:?}) must be greater than or equal to min_ttl ({min_ttl:?})"
            ),
            Self::InvalidStaticHost(host) => {
                write!(f, "invalid static_hosts hostname: {host:?}")
            }
            Self::NoServers => f.write_str("DNS resolver requires at least one upstream server"),
            Self::LatticeAttachFailed => {
                f.write_str("failed to attach DNS resolver source to control-plane lattice")
            }
        }
    }
}

impl Error for DnsConfigError {}

/// Pure sans-IO RFC 1035 and RFC 6891 (EDNS0) DNS wire codec.
pub mod codec {
    use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

    use super::{
        DNS_CLASS_IN, DNS_HEADER_LEN, DnsError, FLAG_QR, FLAG_RD, FLAG_TC, MASK_RCODE,
        MAX_COMPRESSION_JUMPS, MAX_DNS_LABEL_LEN, MAX_DNS_WIRE_NAME_LEN, MIN_EDNS_UDP_PAYLOAD_SIZE,
        RCODE_NOERROR, RCODE_NXDOMAIN, RCODE_REFUSED, RecordType,
    };

    /// One decoded IP address record and its wire TTL in seconds.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct DnsIpRecord {
        pub ip: IpAddr,
        pub ttl: u32,
    }

    /// Validated output of [`decode_response`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct DnsDecodedResponse {
        pub txid: u16,
        pub truncated: bool,
        pub rcode: u8,
        pub records: Vec<DnsIpRecord>,
        pub cname_chain: Vec<String>,
    }

    /// Parses an IPv4 (`127.0.0.1`), plain IPv6 (`::1`), or bracketed IPv6 (`[::1]`) literal
    /// synchronously in O(1) with zero network traffic.
    ///
    /// Bracketed IPv4 literals such as `[127.0.0.1]` are rejected and return `None`.
    #[inline]
    pub fn parse_ip_literal(host: &str) -> Option<IpAddr> {
        if let Some(inner) = host.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            return inner.parse::<Ipv6Addr>().ok().map(IpAddr::V6);
        }
        host.parse::<IpAddr>().ok()
    }

    /// Validates `host` against RFC 1035 label and total wire-length limits, stripping at most
    /// one trailing `.` and returning the ASCII-lowercased normalized hostname.
    ///
    /// Fails with [`DnsError::InvalidHost`] on empty names, empty labels, labels longer than
    /// `63` octets, total wire length above `255` octets, non-ASCII or illegal characters, or
    /// labels starting/ending with `-`.
    pub fn normalize_host(host: &str) -> Result<String, DnsError> {
        let trimmed = host.strip_suffix('.').unwrap_or(host);
        if trimmed.is_empty() {
            return Err(DnsError::InvalidHost);
        }

        let mut wire_len: usize = 1; // root null terminator
        for label in trimmed.split('.') {
            let len = label.len();
            if len == 0 || len > MAX_DNS_LABEL_LEN {
                return Err(DnsError::InvalidHost);
            }
            let bytes = label.as_bytes();
            if bytes[0] == b'-' || bytes[len - 1] == b'-' {
                return Err(DnsError::InvalidHost);
            }
            if !bytes
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || *b == b'-' || *b == b'_')
            {
                return Err(DnsError::InvalidHost);
            }
            wire_len = wire_len.checked_add(1 + len).ok_or(DnsError::InvalidHost)?;
            if wire_len > MAX_DNS_WIRE_NAME_LEN {
                return Err(DnsError::InvalidHost);
            }
        }

        Ok(trimmed.to_ascii_lowercase())
    }

    /// Encodes a standard RFC 1035 DNS query (`RD = 1`, `QDCOUNT = 1`, `ARCOUNT = 1`) with an
    /// RFC 6891 EDNS0 `OPT` pseudo-record advertising `edns_udp_payload_size` (clamped to at
    /// least `512` per RFC 6891 section 6.2.3).
    pub fn encode_query(
        txid: u16,
        host: &str,
        qtype: RecordType,
        edns_udp_payload_size: u16,
    ) -> Result<Vec<u8>, DnsError> {
        if qtype == RecordType::Opt {
            return Err(DnsError::MalformedPacket);
        }
        let normalized = normalize_host(host)?;
        let udp_size = edns_udp_payload_size.max(MIN_EDNS_UDP_PAYLOAD_SIZE);

        // Header (12) + wire QNAME (normalized.len() + 2) + QTYPE/QCLASS (4) + OPT RR (11).
        let mut buf = Vec::with_capacity(DNS_HEADER_LEN + normalized.len() + 2 + 4 + 11);

        // DNS Header.
        buf.extend_from_slice(&txid.to_be_bytes());
        buf.extend_from_slice(&FLAG_RD.to_be_bytes());
        buf.extend_from_slice(&1u16.to_be_bytes()); // QDCOUNT = 1
        buf.extend_from_slice(&0u16.to_be_bytes()); // ANCOUNT = 0
        buf.extend_from_slice(&0u16.to_be_bytes()); // NSCOUNT = 0
        buf.extend_from_slice(&1u16.to_be_bytes()); // ARCOUNT = 1 (EDNS0 OPT)

        // Question section: QNAME, QTYPE, QCLASS.
        for label in normalized.split('.') {
            buf.push(label.len() as u8);
            buf.extend_from_slice(label.as_bytes());
        }
        buf.push(0); // Root label terminator.
        buf.extend_from_slice(&qtype.as_u16().to_be_bytes());
        buf.extend_from_slice(&DNS_CLASS_IN.to_be_bytes());

        // Additional section: EDNS0 OPT pseudo-RR (RFC 6891 section 6.1.2).
        buf.push(0); // NAME = root
        buf.extend_from_slice(&RecordType::Opt.as_u16().to_be_bytes()); // TYPE = 41
        buf.extend_from_slice(&udp_size.to_be_bytes()); // CLASS = UDP payload size
        buf.extend_from_slice(&0u32.to_be_bytes()); // TTL = extended RCODE / version / flags
        buf.extend_from_slice(&0u16.to_be_bytes()); // RDLENGTH = 0

        Ok(buf)
    }

    /// Decodes a possibly compressed RFC 1035 domain name starting at `start_offset`, returning
    /// `(decoded_name, next_offset)` where `next_offset` is the byte immediately following the
    /// name representation in `packet`.
    ///
    /// Enforces strictly monotonic backward compression jumps:
    /// - Every `0xC0` pointer must satisfy `12 <= ptr_offset && ptr_offset < min_visited_offset`,
    ///   updating `min_visited_offset = ptr_offset` on each jump (blocking self-pointers,
    ///   forward jumps, header jumps, and label-advance cycles).
    /// - At most `16` pointer jumps (`MAX_COMPRESSION_JUMPS`).
    /// - Total decoded wire length `<= 255` octets (`MAX_DNS_WIRE_NAME_LEN`) and each label
    ///   `<= 63` octets (`MAX_DNS_LABEL_LEN`).
    /// - Reserved label types (`0b01`, `0b10`) and non-ASCII/control/whitespace/dot label bytes
    ///   return [`DnsError::MalformedPacket`].
    pub fn decode_name(packet: &[u8], start_offset: usize) -> Result<(String, usize), DnsError> {
        if start_offset >= packet.len() {
            return Err(DnsError::MalformedPacket);
        }

        let mut offset = start_offset;
        let mut min_visited_offset = start_offset;
        let mut next_offset: Option<usize> = None;
        let mut jumps: usize = 0;
        let mut wire_len: usize = 0;
        let mut name = String::new();

        loop {
            if offset >= packet.len() {
                return Err(DnsError::MalformedPacket);
            }
            let len_byte = packet[offset];
            match len_byte & 0xC0 {
                0x00 => {
                    if len_byte == 0 {
                        wire_len = wire_len.checked_add(1).ok_or(DnsError::MalformedPacket)?;
                        if wire_len > MAX_DNS_WIRE_NAME_LEN {
                            return Err(DnsError::MalformedPacket);
                        }
                        let end = next_offset.unwrap_or(offset + 1);
                        return Ok((name, end));
                    }
                    let label_len = usize::from(len_byte);
                    debug_assert!(label_len <= MAX_DNS_LABEL_LEN);
                    let label_start = offset + 1;
                    let label_end = label_start
                        .checked_add(label_len)
                        .ok_or(DnsError::MalformedPacket)?;
                    if label_end > packet.len() {
                        return Err(DnsError::MalformedPacket);
                    }
                    wire_len = wire_len
                        .checked_add(1 + label_len)
                        .ok_or(DnsError::MalformedPacket)?;
                    // Reserve at least 1 octet for the terminating root null label.
                    if wire_len >= MAX_DNS_WIRE_NAME_LEN {
                        return Err(DnsError::MalformedPacket);
                    }
                    let label_bytes = &packet[label_start..label_end];
                    if label_bytes.iter().any(|b| {
                        !b.is_ascii()
                            || b.is_ascii_control()
                            || b.is_ascii_whitespace()
                            || *b == b'.'
                    }) {
                        return Err(DnsError::MalformedPacket);
                    }
                    if !name.is_empty() {
                        name.push('.');
                    }
                    for &b in label_bytes {
                        name.push(char::from(b));
                    }
                    offset = label_end;
                }
                0xC0 => {
                    if offset + 1 >= packet.len() {
                        return Err(DnsError::MalformedPacket);
                    }
                    let ptr_offset =
                        (usize::from(len_byte & 0x3F) << 8) | usize::from(packet[offset + 1]);
                    jumps += 1;
                    if jumps > MAX_COMPRESSION_JUMPS {
                        return Err(DnsError::MalformedPacket);
                    }
                    if ptr_offset < DNS_HEADER_LEN || ptr_offset >= min_visited_offset {
                        return Err(DnsError::MalformedPacket);
                    }
                    if next_offset.is_none() {
                        next_offset = Some(offset + 2);
                    }
                    min_visited_offset = ptr_offset;
                    offset = ptr_offset;
                }
                // Reserved label types `0b01` (0x40) and `0b10` (0x80).
                _ => return Err(DnsError::MalformedPacket),
            }
        }
    }

    /// Strictly decodes an RFC 1035 DNS response packet against the expected transaction id,
    /// question hostname, and question record type.
    ///
    /// When `TC == 1` and `RCODE == 0`, returns `Ok(DnsDecodedResponse { truncated: true, .. })`
    /// after verifying the header and question so the caller can fall back to TCP even if the
    /// truncated UDP payload cut off mid-answer.
    pub fn decode_response(
        packet: &[u8],
        expected_txid: u16,
        expected_host: &str,
        expected_qtype: RecordType,
        max_cname_hops: u8,
    ) -> Result<DnsDecodedResponse, DnsError> {
        let normalized_host = normalize_host(expected_host)?;
        if packet.len() < DNS_HEADER_LEN {
            return Err(DnsError::MalformedPacket);
        }

        let txid = u16::from_be_bytes([packet[0], packet[1]]);
        let flags = u16::from_be_bytes([packet[2], packet[3]]);
        let qdcount = u16::from_be_bytes([packet[4], packet[5]]);
        let ancount = u16::from_be_bytes([packet[6], packet[7]]);

        if (flags & FLAG_QR) == 0 || txid != expected_txid || qdcount != 1 {
            return Err(DnsError::MalformedPacket);
        }

        let truncated = (flags & FLAG_TC) != 0;
        let rcode = (flags & MASK_RCODE) as u8;

        // Verify the single question entry matches the query we issued.
        let (qname, q_after) = decode_name(packet, DNS_HEADER_LEN)?;
        if !qname.eq_ignore_ascii_case(&normalized_host) {
            return Err(DnsError::MalformedPacket);
        }
        if q_after + 4 > packet.len() {
            return Err(DnsError::MalformedPacket);
        }
        let qtype = u16::from_be_bytes([packet[q_after], packet[q_after + 1]]);
        let qclass = u16::from_be_bytes([packet[q_after + 2], packet[q_after + 3]]);
        if qtype != expected_qtype.as_u16() || qclass != DNS_CLASS_IN {
            return Err(DnsError::MalformedPacket);
        }

        match rcode {
            RCODE_NOERROR => {}
            RCODE_NXDOMAIN => return Err(DnsError::NxDomain),
            RCODE_REFUSED => return Err(DnsError::Refused),
            _ => return Err(DnsError::ServerFailure),
        }

        if truncated {
            return Ok(DnsDecodedResponse {
                txid,
                truncated: true,
                rcode,
                records: Vec::new(),
                cname_chain: Vec::new(),
            });
        }

        let mut offset = q_after + 4;
        let mut cnames: Vec<(String, String, u32)> = Vec::new();
        let mut a_records: Vec<(String, DnsIpRecord)> = Vec::new();
        let mut aaaa_records: Vec<(String, DnsIpRecord)> = Vec::new();

        for _ in 0..ancount {
            let (rr_name, after_name) = decode_name(packet, offset)?;
            if after_name + 10 > packet.len() {
                return Err(DnsError::MalformedPacket);
            }
            let rr_type = u16::from_be_bytes([packet[after_name], packet[after_name + 1]]);
            let rr_class = u16::from_be_bytes([packet[after_name + 2], packet[after_name + 3]]);
            let rr_ttl = u32::from_be_bytes([
                packet[after_name + 4],
                packet[after_name + 5],
                packet[after_name + 6],
                packet[after_name + 7],
            ]);
            let rdlength = usize::from(u16::from_be_bytes([
                packet[after_name + 8],
                packet[after_name + 9],
            ]));
            let rdata_start = after_name + 10;
            let rdata_end = rdata_start
                .checked_add(rdlength)
                .ok_or(DnsError::MalformedPacket)?;
            if rdata_end > packet.len() {
                return Err(DnsError::MalformedPacket);
            }

            if rr_class == DNS_CLASS_IN {
                match RecordType::from_u16(rr_type) {
                    Some(RecordType::Cname) => {
                        let (target, consumed_end) = decode_name(packet, rdata_start)?;
                        if consumed_end != rdata_end || target.is_empty() {
                            return Err(DnsError::MalformedPacket);
                        }
                        cnames.push((rr_name, target, rr_ttl));
                    }
                    Some(RecordType::A) => {
                        if rdlength != 4 {
                            return Err(DnsError::MalformedPacket);
                        }
                        let ip = IpAddr::V4(Ipv4Addr::new(
                            packet[rdata_start],
                            packet[rdata_start + 1],
                            packet[rdata_start + 2],
                            packet[rdata_start + 3],
                        ));
                        a_records.push((rr_name, DnsIpRecord { ip, ttl: rr_ttl }));
                    }
                    Some(RecordType::Aaaa) => {
                        if rdlength != 16 {
                            return Err(DnsError::MalformedPacket);
                        }
                        let mut octets = [0u8; 16];
                        octets.copy_from_slice(&packet[rdata_start..rdata_end]);
                        let ip = IpAddr::V6(Ipv6Addr::from(octets));
                        aaaa_records.push((rr_name, DnsIpRecord { ip, ttl: rr_ttl }));
                    }
                    Some(RecordType::Opt) | None => {}
                }
            }

            offset = rdata_end;
        }

        // Follow CNAME chain from `normalized_host`, bounding hops and rejecting cycles.
        let mut current = normalized_host.clone();
        let mut cname_chain: Vec<String> = Vec::new();
        let mut hops: u8 = 0;
        let mut min_cname_ttl = u32::MAX;

        loop {
            let next_hop = cnames
                .iter()
                .find(|(owner, _, _)| owner.eq_ignore_ascii_case(&current));
            let Some((_, target, ttl)) = next_hop else {
                break;
            };
            if target.eq_ignore_ascii_case(&normalized_host)
                || cname_chain
                    .iter()
                    .any(|seen| seen.eq_ignore_ascii_case(target))
            {
                return Err(DnsError::TooManyCnameHops);
            }
            if hops >= max_cname_hops {
                return Err(DnsError::TooManyCnameHops);
            }
            hops += 1;
            min_cname_ttl = min_cname_ttl.min(*ttl);
            cname_chain.push(target.clone());
            current = target.clone();
        }

        let source_records = match expected_qtype {
            RecordType::A => a_records.as_slice(),
            RecordType::Aaaa => aaaa_records.as_slice(),
            RecordType::Cname | RecordType::Opt => &[],
        };

        let records = source_records
            .iter()
            .filter(|(owner, _)| owner.eq_ignore_ascii_case(&current))
            .map(|(_, rec)| DnsIpRecord {
                ip: rec.ip,
                ttl: rec.ttl.min(min_cname_ttl),
            })
            .collect();

        Ok(DnsDecodedResponse {
            txid,
            truncated: false,
            rcode,
            records,
            cname_chain,
        })
    }
}

pub use codec::{
    DnsDecodedResponse, DnsIpRecord, decode_name, decode_response, encode_query, normalize_host,
    parse_ip_literal,
};

/// Parses a Unix (`/etc/hosts`) or Windows (`%SystemRoot%\System32\drivers\etc\hosts`) hosts
/// file into a normalized lowercase hostname-to-IP map, preserving address order and removing
/// duplicate IPs per hostname.
///
/// Comments (`#` to end of line), blank lines, and lines whose first token is not a valid IPv4
/// or IPv6 literal are skipped.
pub fn parse_hosts_file(contents: &str) -> BTreeMap<String, Vec<IpAddr>> {
    let mut hosts: BTreeMap<String, Vec<IpAddr>> = BTreeMap::new();
    for raw_line in contents.lines() {
        let line = raw_line.split('#').next().unwrap_or("");
        let mut tokens = line.split_ascii_whitespace();
        let Some(ip_token) = tokens.next() else {
            continue;
        };
        let Ok(ip) = ip_token.parse::<IpAddr>() else {
            continue;
        };
        for name_token in tokens {
            let Ok(normalized) = normalize_host(name_token) else {
                continue;
            };
            let entry = hosts.entry(normalized).or_default();
            if !entry.contains(&ip) {
                entry.push(ip);
            }
        }
    }
    hosts
}

/// Caller-supplied configuration for [`AsyncDnsResolver`].
///
/// Every timeout, retry count, EDNS buffer size, cache bound, and upstream server list is
/// caller-configured and validated at construction (`ES-5`, `ES-11`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DnsResolverConfig {
    /// Ordered upstream DNS nameserver socket addresses (`ip:port`, typically port `53`).
    pub servers: Vec<SocketAddr>,
    /// Per-attempt UDP/TCP timeout (`> Duration::ZERO`).
    pub query_timeout: Duration,
    /// Attempts per server before falling back to the next server (`>= 1`).
    pub max_attempts_per_server: u32,
    /// Address-family query and ordering preference.
    pub family_preference: IpFamilyPreference,
    /// EDNS0 UDP payload size advertised in `OPT` records (`512..=4096`, default `1232`).
    pub edns_udp_payload_size: u16,
    /// Maximum `CNAME` hops followed per DNS response (default `8`).
    pub max_cname_hops: u8,
    /// Bounded [`DnsCache`] capacity (`0` disables caching).
    pub cache_capacity: usize,
    /// Lower TTL clamp for cached entries.
    pub min_ttl: Duration,
    /// Upper TTL clamp for cached entries (`>= min_ttl`).
    pub max_ttl: Duration,
    /// Static hostname overrides (for example parsed via [`parse_hosts_file`]).
    pub static_hosts: BTreeMap<String, Vec<IpAddr>>,
    /// Whether live [`AsyncDnsResolver::reload_config`] clears previously cached entries.
    pub clear_cache_on_reload: bool,
}

impl Default for DnsResolverConfig {
    fn default() -> Self {
        Self {
            servers: Vec::new(),
            query_timeout: DEFAULT_QUERY_TIMEOUT,
            max_attempts_per_server: DEFAULT_MAX_ATTEMPTS_PER_SERVER,
            family_preference: IpFamilyPreference::DualStackPreferV6,
            edns_udp_payload_size: DEFAULT_EDNS_UDP_PAYLOAD_SIZE,
            max_cname_hops: DEFAULT_MAX_CNAME_HOPS,
            cache_capacity: DEFAULT_CACHE_CAPACITY,
            min_ttl: DEFAULT_MIN_TTL,
            max_ttl: DEFAULT_MAX_TTL,
            static_hosts: BTreeMap::new(),
            clear_cache_on_reload: true,
        }
    }
}

impl DnsResolverConfig {
    /// Validates all configuration bounds (`ES-5`, `ES-11`).
    ///
    /// Empty `servers` is permitted so static-hosts-only configurations can be built; network
    /// lookups against an empty server list fail cleanly with [`DnsError::NoServers`]. Call
    /// [`validate_with_servers`](Self::validate_with_servers) to require at least one upstream
    /// nameserver upfront.
    pub fn validate(&self) -> Result<(), DnsConfigError> {
        if !(MIN_EDNS_UDP_PAYLOAD_SIZE..=MAX_EDNS_UDP_PAYLOAD_SIZE)
            .contains(&self.edns_udp_payload_size)
        {
            return Err(DnsConfigError::InvalidEdnsPayloadSize(
                self.edns_udp_payload_size,
            ));
        }
        if self.query_timeout.is_zero() {
            return Err(DnsConfigError::ZeroQueryTimeout);
        }
        if self.max_attempts_per_server == 0 {
            return Err(DnsConfigError::ZeroMaxAttempts);
        }
        if self.max_ttl < self.min_ttl {
            return Err(DnsConfigError::InvalidTtlBounds {
                min_ttl: self.min_ttl,
                max_ttl: self.max_ttl,
            });
        }
        for raw_host in self.static_hosts.keys() {
            if normalize_host(raw_host).is_err() {
                return Err(DnsConfigError::InvalidStaticHost(raw_host.clone()));
            }
        }
        Ok(())
    }

    /// Validates all configuration bounds and requires `servers` to be non-empty.
    pub fn validate_with_servers(&self) -> Result<(), DnsConfigError> {
        self.validate()?;
        if self.servers.is_empty() {
            return Err(DnsConfigError::NoServers);
        }
        Ok(())
    }
}

/// Validated, immutable DNS configuration snapshot published via [`AsyncDnsResolver::reload_config`]
/// (`ES-7`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DnsConfigSnapshot {
    config: DnsResolverConfig,
    normalized_static_hosts: BTreeMap<String, Vec<IpAddr>>,
}

impl DnsConfigSnapshot {
    /// Validates `config`, normalizes its `static_hosts` keys to lowercase ASCII without trailing
    /// dots, and wraps the immutable snapshot in an `Arc`.
    pub fn new(config: DnsResolverConfig) -> Result<Arc<Self>, DnsConfigError> {
        config.validate()?;
        let mut normalized_static_hosts: BTreeMap<String, Vec<IpAddr>> = BTreeMap::new();
        for (raw_host, ips) in &config.static_hosts {
            let normalized = normalize_host(raw_host)
                .map_err(|_| DnsConfigError::InvalidStaticHost(raw_host.clone()))?;
            let entry = normalized_static_hosts.entry(normalized).or_default();
            for &ip in ips {
                if !entry.contains(&ip) {
                    entry.push(ip);
                }
            }
        }
        Ok(Arc::new(Self {
            config,
            normalized_static_hosts,
        }))
    }

    /// Returns the validated [`DnsResolverConfig`].
    #[inline]
    pub fn config(&self) -> &DnsResolverConfig {
        &self.config
    }

    /// Looks up a normalized (lowercase, no trailing dot) hostname in the static hosts table.
    #[inline]
    pub fn lookup_static(&self, normalized_host: &str) -> Option<&[IpAddr]> {
        self.normalized_static_hosts
            .get(normalized_host)
            .map(Vec::as_slice)
    }
}

/// Orders and deduplicates `ips` according to `preference`.
fn filter_and_order_ips(ips: &[IpAddr], preference: IpFamilyPreference) -> Vec<IpAddr> {
    let mut v4 = Vec::new();
    let mut v6 = Vec::new();
    for &ip in ips {
        match ip {
            IpAddr::V4(_) if preference.wants_v4() && !v4.contains(&ip) => {
                v4.push(ip);
            }
            IpAddr::V6(_) if preference.wants_v6() && !v6.contains(&ip) => {
                v6.push(ip);
            }
            _ => {}
        }
    }
    match preference {
        IpFamilyPreference::DualStackPreferV6 => {
            v6.extend(v4);
            v6
        }
        IpFamilyPreference::DualStackPreferV4 => {
            v4.extend(v6);
            v4
        }
        IpFamilyPreference::V4Only => v4,
        IpFamilyPreference::V6Only => v6,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct CacheKey {
    host: String,
    family: IpFamilyPreference,
}

#[derive(Clone, Debug)]
struct CacheEntry {
    addrs: Vec<IpAddr>,
    expires_at: Instant,
    last_used: u64,
}

/// Bounded LRU DNS response cache with caller-configured TTL clamping and explicit monotonic
/// [`Instant`] timestamps.
///
/// Setting `capacity == 0` disables caching completely. All operations take `now: Instant`
/// explicitly so expiration is deterministic under virtual/stepped clocks (`ES-19`, `ES-23`).
#[derive(Debug)]
pub struct DnsCache {
    capacity: usize,
    min_ttl: Duration,
    max_ttl: Duration,
    seq: u64,
    entries: HashMap<CacheKey, CacheEntry>,
    lru: BTreeMap<u64, CacheKey>,
}

impl DnsCache {
    /// Creates a new bounded [`DnsCache`]. `capacity == 0` disables caching.
    pub fn new(capacity: usize, min_ttl: Duration, max_ttl: Duration) -> Self {
        let clamped_max = max_ttl.max(min_ttl);
        Self {
            capacity,
            min_ttl,
            max_ttl: clamped_max,
            seq: 0,
            entries: HashMap::with_capacity(capacity.min(64)),
            lru: BTreeMap::new(),
        }
    }

    /// Returns the maximum number of cached entries (`0` means caching is disabled).
    #[inline]
    pub const fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returns the number of currently stored entries (including any not yet lazily expired).
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the cache holds zero entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Removes all cached entries.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.lru.clear();
    }

    /// Applies updated capacity and TTL clamp bounds, optionally clearing existing entries.
    pub fn reconfigure(
        &mut self,
        capacity: usize,
        min_ttl: Duration,
        max_ttl: Duration,
        clear: bool,
    ) {
        self.capacity = capacity;
        self.min_ttl = min_ttl;
        self.max_ttl = max_ttl.max(min_ttl);
        if clear || self.capacity == 0 {
            self.clear();
            return;
        }
        while self.entries.len() > self.capacity {
            self.evict_lru();
        }
    }

    /// Looks up `(host, family)` at monotonic timestamp `now`.
    ///
    /// Lazily removes expired entries (`now >= expires_at`) and refreshes LRU recency on hit.
    pub fn get(
        &mut self,
        normalized_host: &str,
        family: IpFamilyPreference,
        now: Instant,
    ) -> Option<Vec<IpAddr>> {
        if self.capacity == 0 {
            return None;
        }
        let key = CacheKey {
            host: normalized_host.to_owned(),
            family,
        };
        let expired = now >= self.entries.get(&key)?.expires_at;
        if expired {
            if let Some(removed) = self.entries.remove(&key) {
                self.lru.remove(&removed.last_used);
            }
            return None;
        }
        let entry = self.entries.get_mut(&key)?;
        self.lru.remove(&entry.last_used);
        self.seq = self.seq.wrapping_add(1);
        entry.last_used = self.seq;
        self.lru.insert(self.seq, key);
        Some(entry.addrs.clone())
    }

    /// Inserts resolved `addrs` for `(normalized_host, family)` with `raw_ttl` clamped to
    /// `[min_ttl, max_ttl]` relative to `now`.
    ///
    /// No-op when caching is disabled (`capacity == 0`), `addrs` is empty, or the clamped TTL is
    /// zero.
    pub fn insert(
        &mut self,
        normalized_host: &str,
        family: IpFamilyPreference,
        addrs: Vec<IpAddr>,
        raw_ttl: Duration,
        now: Instant,
    ) {
        if self.capacity == 0 || addrs.is_empty() {
            return;
        }
        let clamped_ttl = raw_ttl.clamp(self.min_ttl, self.max_ttl);
        if clamped_ttl.is_zero() {
            return;
        }
        let Some(expires_at) = now.checked_add(clamped_ttl) else {
            return;
        };

        let key = CacheKey {
            host: normalized_host.to_owned(),
            family,
        };
        if let Some(existing) = self.entries.remove(&key) {
            self.lru.remove(&existing.last_used);
        }
        while self.entries.len() >= self.capacity {
            if !self.evict_lru() {
                break;
            }
        }
        self.seq = self.seq.wrapping_add(1);
        let seq = self.seq;
        self.lru.insert(seq, key.clone());
        self.entries.insert(
            key,
            CacheEntry {
                addrs,
                expires_at,
                last_used: seq,
            },
        );
    }

    fn evict_lru(&mut self) -> bool {
        let Some((_, oldest_key)) = self.lru.pop_first() else {
            return false;
        };
        self.entries.remove(&oldest_key);
        true
    }
}

/// Continuation invoked once when a [`DnsResolver::resolve`] call finishes, returning the next
/// lattice [`FrameBox`] to offer to the ingest sink.
pub type DnsContinuation = Box<dyn FnOnce(Result<Vec<SocketAddr>, DnsError>) -> FrameBox + Send>;

type CancelHook = Arc<dyn Fn() + Send + Sync>;

struct DnsCancelInner {
    flag: Arc<AtomicBool>,
    notified: AtomicBool,
    on_cancel: Option<CancelHook>,
}

/// Clonable handle for canceling an in-flight DNS lookup immediately from any thread.
///
/// Calling [`cancel`](Self::cancel) sets the shared `AtomicBool` kill switch and triggers the
/// resolver's non-blocking cancellation path to call `AsyncIo::cancel` on every active UDP/TCP
/// operation and cancel any active attempt timer. Idempotent: repeated calls are safe no-ops.
#[derive(Clone)]
pub struct DnsCancelHandle {
    inner: Arc<DnsCancelInner>,
}

impl DnsCancelHandle {
    /// Creates an already-completed handle (used by synchronous fast paths that perform no I/O).
    pub fn completed(flag: Arc<AtomicBool>) -> Self {
        Self {
            inner: Arc::new(DnsCancelInner {
                flag,
                notified: AtomicBool::new(true),
                on_cancel: None,
            }),
        }
    }

    /// Creates a handle backed by `flag` and an idempotent `on_cancel` wakeup hook.
    pub fn with_hook(flag: Arc<AtomicBool>, on_cancel: CancelHook) -> Self {
        Self {
            inner: Arc::new(DnsCancelInner {
                flag,
                notified: AtomicBool::new(false),
                on_cancel: Some(on_cancel),
            }),
        }
    }

    /// Cancels the lookup immediately. Safe to call from any thread; idempotent.
    pub fn cancel(&self) {
        self.inner.flag.store(true, Ordering::SeqCst);
        if self
            .inner
            .notified
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
            && let Some(hook) = &self.inner.on_cancel
        {
            hook();
        }
    }

    /// Returns `true` once cancellation has been requested.
    #[inline]
    pub fn is_canceled(&self) -> bool {
        self.inner.flag.load(Ordering::Acquire)
    }
}

impl fmt::Debug for DnsCancelHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DnsCancelHandle")
            .field("canceled", &self.is_canceled())
            .finish()
    }
}

/// Non-blocking, immediately cancellable DNS resolver boundary.
///
/// Implementations never block the calling thread (`ES-21`) and never invoke
/// `std::net::ToSocketAddrs` or `libc::getaddrinfo`. On refusal (for example when the resolver
/// has been stopped), `then` is returned untouched inside [`Refused`] with zero side effects.
pub trait DnsResolver: Send + Sync + 'static {
    /// Resolves `host` without blocking, invoking `then` once with the resolved socket addresses
    /// (each carrying `port`) or [`DnsError`], and returning a [`DnsCancelHandle`] that cancels
    /// the in-flight lookup at once.
    fn resolve(
        &self,
        host: &str,
        port: u16,
        cancel: &Arc<AtomicBool>,
        deadline: Option<Instant>,
        then: DnsContinuation,
    ) -> Result<DnsCancelHandle, Refused<DnsContinuation>>;
}

impl<R: DnsResolver + ?Sized> DnsResolver for Arc<R> {
    #[inline]
    fn resolve(
        &self,
        host: &str,
        port: u16,
        cancel: &Arc<AtomicBool>,
        deadline: Option<Instant>,
        then: DnsContinuation,
    ) -> Result<DnsCancelHandle, Refused<DnsContinuation>> {
        (**self).resolve(host, port, cancel, deadline, then)
    }
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
mod async_resolver {
    use std::collections::BTreeMap;
    use std::fmt;
    use std::io;
    use std::mem::take;
    use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
    #[cfg(unix)]
    use std::os::fd::AsRawFd;
    #[cfg(windows)]
    use std::os::windows::io::AsRawSocket;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::{Arc, Weak};
    use std::time::{Duration, Instant};

    use euhedral_core::control_plane::ControlPlaneLattice;
    use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
    use euhedral_core::generics::{LatticeReceiver, LatticeSource, SourceCell};
    use euhedral_core::ingest::QueueIngestSink;
    use euhedral_graph::{Completions, TimerHandle};
    use euhedral_hashing::hasher_api::{hash_str, mix, mix_with_zero_check};
    use euhedral_io::{
        AsyncIo, Cancelled, IoBuf, IoDone, IoFrame, LimitPassed, OpId, OpOptions, OwnedSock,
        RawSock, UdpRecvDone, UdpSendDone, UdpSendMeta, UdpSocketOptions,
    };

    use super::{
        DNS_HEADER_LEN, DnsCache, DnsCancelHandle, DnsConfigError, DnsConfigSnapshot,
        DnsContinuation, DnsError, DnsIpRecord, DnsResolver, DnsResolverConfig, IpFamilyPreference,
        MIN_EDNS_UDP_PAYLOAD_SIZE, RecordType, decode_response, encode_query, filter_and_order_ips,
        normalize_host, parse_ip_literal,
    };
    use crate::error::{RefuseReason, Refused};
    use crate::station::{Drive, Station};

    const FAMILY_A_IDX: usize = 0;
    const FAMILY_AAAA_IDX: usize = 1;
    const TCP_READ_CHUNK_BYTES: usize = 4096;

    #[cfg(unix)]
    #[inline]
    fn raw_sock(socket: &OwnedSock) -> RawSock {
        socket.as_raw_fd()
    }

    #[cfg(windows)]
    #[inline]
    fn raw_sock(socket: &OwnedSock) -> RawSock {
        socket.as_raw_socket()
    }

    #[inline]
    fn normalize_ip(ip: IpAddr) -> IpAddr {
        match ip {
            IpAddr::V6(v6) => v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4),
            IpAddr::V4(v4) => IpAddr::V4(v4),
        }
    }

    #[inline]
    fn peers_match(actual: SocketAddr, expected: SocketAddr) -> bool {
        actual.port() == expected.port() && normalize_ip(actual.ip()) == normalize_ip(expected.ip())
    }

    /// Frame scheduled on [`Completions::at`] for a single sub-query attempt deadline.
    ///
    /// Unlike `station::Post`, dropping this frame on [`TimerHandle::cancel`] does NOT post a
    /// spurious timeout event.
    struct AttemptTimerFrame {
        owner: Weak<DnsActor>,
        query_id: u64,
        family_idx: usize,
        attempt_gen: u64,
    }

    impl AttemptTimerFrame {
        fn into_box(
            owner: &Arc<DnsActor>,
            query_id: u64,
            family_idx: usize,
            attempt_gen: u64,
        ) -> FrameBox {
            let mut header = FrameHeader::new(0x444E_5354_494D_4552);
            let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
            header.randomize_hash(seed.wrapping_add(1));
            FrameBox::new(
                header,
                Self {
                    owner: Arc::downgrade(owner),
                    query_id,
                    family_idx,
                    attempt_gen,
                },
            )
        }
    }

    impl Frame for AttemptTimerFrame {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            if let Some(owner) = self.owner.upgrade() {
                owner.station.post(DnsEvent::AttemptTimeout {
                    query_id: self.query_id,
                    family_idx: self.family_idx,
                    attempt_gen: self.attempt_gen,
                });
            }
            Ok(())
        }
    }

    /// Reusable `IoFrame` delivering an `AsyncIo` completion directly into `DnsActor`'s station
    /// without allocating a boxed closure.
    struct DnsIoFrame<O: IntoDnsEvent + Send + 'static> {
        owner: Arc<DnsActor>,
        query_id: u64,
        family_idx: usize,
        kind: IoEventKind,
        outcome: Option<O>,
        delivered: bool,
    }

    #[derive(Clone, Copy)]
    enum IoEventKind {
        UdpSend,
        UdpRecv,
        TcpConnect,
        TcpSend,
        TcpRecv,
    }

    impl<O: IntoDnsEvent + Send + 'static> DnsIoFrame<O> {
        fn new(
            owner: &Arc<DnsActor>,
            query_id: u64,
            family_idx: usize,
            kind: IoEventKind,
        ) -> TypedFrame<Self> {
            let mut header = FrameHeader::new(0x444E_5349_4F46_524D);
            let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
            header.randomize_hash(seed.wrapping_add(1));
            TypedFrame::new(
                header,
                Self {
                    owner: owner.clone(),
                    query_id,
                    family_idx,
                    kind,
                    outcome: None,
                    delivered: false,
                },
            )
        }

        fn disarm(&mut self) {
            self.delivered = true;
            self.outcome = None;
        }
    }

    trait IntoDnsEvent: Sized {
        fn into_event(self, query_id: u64, family_idx: usize, kind: IoEventKind) -> DnsEvent;
    }

    impl IntoDnsEvent for UdpSendDone {
        fn into_event(self, query_id: u64, family_idx: usize, _kind: IoEventKind) -> DnsEvent {
            DnsEvent::UdpSent {
                query_id,
                family_idx,
                done: self,
            }
        }
    }

    impl IntoDnsEvent for UdpRecvDone {
        fn into_event(self, query_id: u64, family_idx: usize, _kind: IoEventKind) -> DnsEvent {
            DnsEvent::UdpReceived {
                query_id,
                family_idx,
                done: self,
            }
        }
    }

    impl IntoDnsEvent for io::Result<()> {
        fn into_event(self, query_id: u64, family_idx: usize, _kind: IoEventKind) -> DnsEvent {
            DnsEvent::TcpConnected {
                query_id,
                family_idx,
                result: self,
            }
        }
    }

    impl IntoDnsEvent for IoDone {
        fn into_event(self, query_id: u64, family_idx: usize, kind: IoEventKind) -> DnsEvent {
            match kind {
                IoEventKind::TcpSend => DnsEvent::TcpSent {
                    query_id,
                    family_idx,
                    done: self,
                },
                IoEventKind::TcpRecv => DnsEvent::TcpReceived {
                    query_id,
                    family_idx,
                    done: self,
                },
                _ => unreachable!("IoDone only used for TcpSend/TcpRecv"),
            }
        }
    }

    impl<O: IntoDnsEvent + Send + 'static> IoFrame<O> for DnsIoFrame<O> {
        fn complete_io(&mut self, _header: &mut FrameHeader, outcome: O) {
            self.outcome = Some(outcome);
        }
    }

    impl<O: IntoDnsEvent + Send + 'static> Frame for DnsIoFrame<O> {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.deliver();
            Ok(())
        }
    }

    impl<O: IntoDnsEvent + Send + 'static> DnsIoFrame<O> {
        fn deliver(&mut self) {
            if self.delivered {
                return;
            }
            self.delivered = true;
            if let Some(outcome) = self.outcome.take() {
                self.owner.station.post(outcome.into_event(
                    self.query_id,
                    self.family_idx,
                    self.kind,
                ));
            } else {
                self.owner.station.post(DnsEvent::IoAbandoned {
                    query_id: self.query_id,
                    family_idx: self.family_idx,
                });
            }
        }
    }

    impl<O: IntoDnsEvent + Send + 'static> Drop for DnsIoFrame<O> {
        fn drop(&mut self) {
            self.deliver();
        }
    }

    struct PendingResolve {
        query_id: u64,
        host: String,
        port: u16,
        cancel: Arc<AtomicBool>,
        deadline: Option<Instant>,
        sink: Arc<QueueIngestSink>,
        then: Option<DnsContinuation>,
    }

    impl Drop for PendingResolve {
        fn drop(&mut self) {
            if let Some(then) = self.then.take() {
                let _ = self.sink.offer(then(Err(DnsError::Canceled)));
            }
        }
    }

    enum DnsEvent {
        Resolve(PendingResolve),
        ReloadConfig(Arc<DnsConfigSnapshot>),
        CancelQuery(u64),
        AttemptTimeout {
            query_id: u64,
            family_idx: usize,
            attempt_gen: u64,
        },
        UdpSent {
            query_id: u64,
            family_idx: usize,
            done: UdpSendDone,
        },
        UdpReceived {
            query_id: u64,
            family_idx: usize,
            done: UdpRecvDone,
        },
        TcpConnected {
            query_id: u64,
            family_idx: usize,
            result: io::Result<()>,
        },
        TcpSent {
            query_id: u64,
            family_idx: usize,
            done: IoDone,
        },
        TcpReceived {
            query_id: u64,
            family_idx: usize,
            done: IoDone,
        },
        IoAbandoned {
            query_id: u64,
            family_idx: usize,
        },
        Stop(FrameBox),
        Released,
    }

    enum SubQueryOutcome {
        Records(Vec<DnsIpRecord>),
        NxDomain,
        Error(DnsError),
    }

    struct SubQuery {
        qtype: RecordType,
        server_idx: usize,
        attempt: u32,
        attempt_gen: u64,
        txid: u16,
        wire_query: Vec<u8>,
        attempt_deadline: Instant,
        timed_out_by_timer: bool,
        socket: Option<OwnedSock>,
        active_op: Option<OpId>,
        timer: Option<TimerHandle>,
        tcp_read_buf: Vec<u8>,
        tcp_expected_len: Option<usize>,
        last_error: Option<DnsError>,
    }

    impl SubQuery {
        fn new(qtype: RecordType, now: Instant) -> Self {
            Self {
                qtype,
                server_idx: 0,
                attempt: 0,
                attempt_gen: 0,
                txid: 0,
                wire_query: Vec::new(),
                attempt_deadline: now,
                timed_out_by_timer: false,
                socket: None,
                active_op: None,
                timer: None,
                tcp_read_buf: Vec::new(),
                tcp_expected_len: None,
                last_error: None,
            }
        }

        fn cancel_timer(&mut self) {
            if let Some(timer) = self.timer.take() {
                timer.cancel();
            }
        }

        fn close_socket(&mut self, io: Option<&AsyncIo>) {
            if let Some(sock) = self.socket.take() {
                if let Some(io) = io {
                    io.forget_socket(raw_sock(&sock));
                }
                drop(sock);
            }
        }
    }

    struct InFlightQuery {
        host: String,
        port: u16,
        cancel: Arc<AtomicBool>,
        canceled: bool,
        deadline: Option<Instant>,
        config: Arc<DnsConfigSnapshot>,
        config_gen: u64,
        sink: Arc<QueueIngestSink>,
        then: Option<DnsContinuation>,
        subqueries: [Option<SubQuery>; 2],
        outcomes: [Option<SubQueryOutcome>; 2],
    }

    impl InFlightQuery {
        #[inline]
        fn is_canceled(&self) -> bool {
            self.canceled || self.cancel.load(Ordering::Acquire)
        }

        #[inline]
        fn has_active_subqueries(&self) -> bool {
            self.subqueries[FAMILY_A_IDX].is_some() || self.subqueries[FAMILY_AAAA_IDX].is_some()
        }

        fn deliver(&mut self, result: Result<Vec<SocketAddr>, DnsError>) {
            if let Some(then) = self.then.take() {
                let _ = self.sink.offer(then(result));
            }
        }
    }

    impl Drop for InFlightQuery {
        fn drop(&mut self) {
            for sub in self.subqueries.iter_mut().flatten() {
                sub.cancel_timer();
                sub.close_socket(None);
            }
            if let Some(then) = self.then.take() {
                let _ = self.sink.offer(then(Err(DnsError::Canceled)));
            }
        }
    }

    struct DnsState {
        io: Weak<AsyncIo>,
        sink: Arc<QueueIngestSink>,
        timers: Option<Arc<Completions>>,
        config: Arc<DnsConfigSnapshot>,
        config_gen: u64,
        cache: DnsCache,
        active_queries: BTreeMap<u64, InFlightQuery>,
        txid_seed: u64,
        txid_counter: u64,
        attempt_gen_counter: u64,
        stopping: bool,
        finished: bool,
        released: bool,
        completed: bool,
        stops: Vec<FrameBox>,
    }

    impl DnsState {
        fn now(&self) -> Instant {
            self.timers.as_ref().map_or_else(Instant::now, |t| t.now())
        }

        fn next_txid(&mut self, host: &str, qtype: RecordType) -> u16 {
            self.txid_counter = self.txid_counter.wrapping_add(1);
            let h = mix(self.txid_seed
                ^ self.txid_counter.wrapping_mul(0x9E37_79B9_7F4A_7C15)
                ^ hash_str(host)
                ^ u64::from(qtype.as_u16()));
            ((h >> 32) ^ h) as u16
        }

        fn next_attempt_gen(&mut self) -> u64 {
            self.attempt_gen_counter = self.attempt_gen_counter.wrapping_add(1);
            self.attempt_gen_counter
        }
    }

    struct DnsActor {
        stopped: AtomicBool,
        next_query_id: AtomicU64,
        frame_seed: AtomicU64,
        sink: Arc<QueueIngestSink>,
        state: SourceCell<DnsState>,
        station: Station<DnsActor>,
    }

    impl LatticeSource for DnsActor {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            self.station.add_downstream(self.clone(), downstream);
        }

        fn pull(
            &self,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> u64 {
            0
        }

        fn request(&self, demand: u64) {
            self.station.request(demand);
        }

        fn complete(&self) {
            self.station.complete();
        }

        fn is_complete(&self) -> bool {
            self.station.is_complete()
        }
    }

    impl Drive for DnsActor {
        type Event = DnsEvent;

        fn station(&self) -> &Station<Self> {
            &self.station
        }

        fn run(self: &Arc<Self>, event: Self::Event) {
            let mut state = self.state.enter();
            match event {
                DnsEvent::Resolve(req) => self.on_resolve(&mut state, req),
                DnsEvent::ReloadConfig(snapshot) => self.on_reload_config(&mut state, snapshot),
                DnsEvent::CancelQuery(query_id) => self.on_cancel_query(&mut state, query_id),
                DnsEvent::AttemptTimeout {
                    query_id,
                    family_idx,
                    attempt_gen,
                } => self.on_attempt_timeout(&mut state, query_id, family_idx, attempt_gen),
                DnsEvent::UdpSent {
                    query_id,
                    family_idx,
                    done,
                } => self.on_udp_sent(&mut state, query_id, family_idx, done),
                DnsEvent::UdpReceived {
                    query_id,
                    family_idx,
                    done,
                } => self.on_udp_received(&mut state, query_id, family_idx, done),
                DnsEvent::TcpConnected {
                    query_id,
                    family_idx,
                    result,
                } => self.on_tcp_connected(&mut state, query_id, family_idx, result),
                DnsEvent::TcpSent {
                    query_id,
                    family_idx,
                    done,
                } => self.on_tcp_sent(&mut state, query_id, family_idx, done),
                DnsEvent::TcpReceived {
                    query_id,
                    family_idx,
                    done,
                } => self.on_tcp_received(&mut state, query_id, family_idx, done),
                DnsEvent::IoAbandoned {
                    query_id,
                    family_idx,
                } => self.on_io_abandoned(&mut state, query_id, family_idx),
                DnsEvent::Stop(frame) => self.on_stop(&mut state, frame),
                DnsEvent::Released => self.on_released(&mut state),
            }
        }
    }

    impl DnsActor {
        fn on_resolve(self: &Arc<Self>, state: &mut DnsState, mut req: PendingResolve) {
            let Some(then) = req.then.take() else {
                return;
            };
            if state.stopping || state.finished || req.cancel.load(Ordering::Acquire) {
                let _ = state.sink.offer(then(Err(DnsError::Canceled)));
                return;
            }
            let now = state.now();
            if req.deadline.is_some_and(|d| now >= d) {
                let _ = state.sink.offer(then(Err(DnsError::Timeout)));
                return;
            }

            let pref = state.config.config().family_preference;

            // Fast path 1: static hosts table.
            if let Some(static_ips) = state.config.lookup_static(&req.host) {
                let ordered = filter_and_order_ips(static_ips, pref);
                let result = if ordered.is_empty() {
                    Err(DnsError::NoRecords)
                } else {
                    Ok(ordered
                        .into_iter()
                        .map(|ip| SocketAddr::new(ip, req.port))
                        .collect())
                };
                let _ = state.sink.offer(then(result));
                return;
            }

            // Fast path 2: bounded TTL cache hit.
            if let Some(cached_ips) = state.cache.get(&req.host, pref, now) {
                let addrs = cached_ips
                    .into_iter()
                    .map(|ip| SocketAddr::new(ip, req.port))
                    .collect();
                let _ = state.sink.offer(then(Ok(addrs)));
                return;
            }

            // Network resolution requires at least one configured upstream server.
            if state.config.config().servers.is_empty() {
                let _ = state.sink.offer(then(Err(DnsError::NoServers)));
                return;
            }

            let subqueries = [
                pref.wants_v4().then(|| SubQuery::new(RecordType::A, now)),
                pref.wants_v6()
                    .then(|| SubQuery::new(RecordType::Aaaa, now)),
            ];
            let query = InFlightQuery {
                host: req.host.clone(),
                port: req.port,
                cancel: req.cancel.clone(),
                canceled: false,
                deadline: req.deadline,
                config: state.config.clone(),
                config_gen: state.config_gen,
                sink: state.sink.clone(),
                then: Some(then),
                subqueries,
                outcomes: [None, None],
            };
            let query_id = req.query_id;
            state.active_queries.insert(query_id, query);

            if pref.wants_v4() {
                self.start_udp_attempt(state, query_id, FAMILY_A_IDX);
            }
            if pref.wants_v6() {
                self.start_udp_attempt(state, query_id, FAMILY_AAAA_IDX);
            }
        }

        fn on_reload_config(&self, state: &mut DnsState, snapshot: Arc<DnsConfigSnapshot>) {
            let cfg = snapshot.config();
            state.cache.reconfigure(
                cfg.cache_capacity,
                cfg.min_ttl,
                cfg.max_ttl,
                cfg.clear_cache_on_reload,
            );
            state.config = snapshot;
            state.config_gen = state.config_gen.wrapping_add(1);
        }

        fn on_cancel_query(self: &Arc<Self>, state: &mut DnsState, query_id: u64) {
            let io = state.io.upgrade();
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            query.canceled = true;
            let mut canceled_any_op = false;
            for family_idx in [FAMILY_A_IDX, FAMILY_AAAA_IDX] {
                if let Some(sub) = query.subqueries[family_idx].as_mut() {
                    sub.cancel_timer();
                    if let Some(op_id) = sub.active_op {
                        canceled_any_op = true;
                        if let Some(io) = io.as_deref() {
                            io.cancel(op_id);
                        }
                    } else {
                        sub.close_socket(io.as_deref());
                        query.subqueries[family_idx] = None;
                        query.outcomes[family_idx] =
                            Some(SubQueryOutcome::Error(DnsError::Canceled));
                    }
                }
            }
            if !canceled_any_op || !query.has_active_subqueries() {
                self.maybe_finish_query(state, query_id);
            }
        }

        fn on_attempt_timeout(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            attempt_gen: u64,
        ) {
            let io = state.io.upgrade();
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            if sub.attempt_gen != attempt_gen {
                return;
            }
            sub.timer = None;
            sub.timed_out_by_timer = true;
            if let Some(op_id) = sub.active_op
                && let Some(io) = io.as_deref()
            {
                io.cancel(op_id);
            }
        }

        fn start_udp_attempt(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
        ) {
            let now = state.now();
            let io_arc = state.io.upgrade();

            let (host, qtype, server, edns_size, query_timeout, deadline, is_canceled) = {
                let Some(query) = state.active_queries.get(&query_id) else {
                    return;
                };
                let Some(sub) = query.subqueries[family_idx].as_ref() else {
                    return;
                };
                let cfg = query.config.config();
                (
                    query.host.clone(),
                    sub.qtype,
                    cfg.servers[sub.server_idx],
                    cfg.edns_udp_payload_size,
                    cfg.query_timeout,
                    query.deadline,
                    query.is_canceled(),
                )
            };

            if is_canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }

            let per_attempt = now.checked_add(query_timeout).unwrap_or(now);
            let attempt_deadline = match deadline {
                Some(overall) => overall.min(per_attempt),
                None => per_attempt,
            };
            let remaining = attempt_deadline.saturating_duration_since(now);
            if remaining.is_zero() {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Timeout),
                );
                return;
            }

            let Some(io) = io_arc else {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            };

            let txid = state.next_txid(&host, qtype);
            let attempt_gen = state.next_attempt_gen();
            let wire_query = match encode_query(txid, &host, qtype, edns_size) {
                Ok(wire) => wire,
                Err(err) => {
                    self.finish_subquery(state, query_id, family_idx, SubQueryOutcome::Error(err));
                    return;
                }
            };

            let bind_addr = if server.is_ipv4() {
                SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))
            } else {
                SocketAddr::V6(SocketAddrV6::new(Ipv6Addr::UNSPECIFIED, 0, 0, 0))
            };
            let udp_opts = UdpSocketOptions {
                dual_stack: false,
                recv_buf_bytes: None,
                send_buf_bytes: None,
                dont_fragment: false,
                enable_pktinfo: false,
                enable_ecn: false,
                enable_gro: false,
            };

            let sock = match io.udp_socket_bind(bind_addr, udp_opts) {
                Ok((sock, _caps)) => sock,
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                    return;
                }
            };
            let raw = raw_sock(&sock);

            let timer = state.timers.as_ref().and_then(|timers| {
                timers
                    .at(
                        attempt_deadline,
                        AttemptTimerFrame::into_box(self, query_id, family_idx, attempt_gen),
                    )
                    .ok()
            });

            {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    if let Some(t) = timer {
                        t.cancel();
                    }
                    io.forget_socket(raw);
                    return;
                };
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    if let Some(t) = timer {
                        t.cancel();
                    }
                    io.forget_socket(raw);
                    return;
                };
                sub.cancel_timer();
                sub.close_socket(Some(&io));
                sub.txid = txid;
                sub.attempt_gen = attempt_gen;
                sub.attempt_deadline = attempt_deadline;
                sub.timed_out_by_timer = false;
                sub.wire_query = wire_query.clone();
                sub.socket = Some(sock);
                sub.timer = timer;
            }

            let filled = wire_query.len();
            let frame =
                DnsIoFrame::<UdpSendDone>::new(self, query_id, family_idx, IoEventKind::UdpSend);
            let meta = UdpSendMeta {
                peer: server,
                local_ip: None,
                ecn: None,
                gso_stride: None,
            };
            match io.send_udp_frame_with(
                raw,
                IoBuf {
                    bytes: wire_query,
                    filled,
                },
                meta,
                OpOptions {
                    limit: Some(remaining),
                },
                frame,
            ) {
                Ok(op_id) => {
                    if let Some(sub) = state
                        .active_queries
                        .get_mut(&query_id)
                        .and_then(|q| q.subqueries[family_idx].as_mut())
                    {
                        sub.active_op = Some(op_id);
                    }
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    self.record_error_and_retry(
                        state,
                        query_id,
                        family_idx,
                        DnsError::Io(refused.error),
                    );
                }
            }
        }

        fn on_udp_sent(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            done: UdpSendDone,
        ) {
            let (canceled, timed_out_by_timer, recv_cap) = {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    return;
                };
                let canceled = query.is_canceled();
                let cap = usize::from(query.config.config().edns_udp_payload_size)
                    .max(usize::from(MIN_EDNS_UDP_PAYLOAD_SIZE));
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    return;
                };
                sub.active_op = None;
                (canceled, sub.timed_out_by_timer, cap)
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }

            match done.result {
                Ok(_) => {
                    let mut buf = done.buf.bytes;
                    buf.resize(recv_cap, 0);
                    self.arm_udp_recv(state, query_id, family_idx, buf);
                }
                Err(err) if Cancelled::is(&err) => {
                    if timed_out_by_timer {
                        self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    } else {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::Error(DnsError::Canceled),
                        );
                    }
                }
                Err(err) if LimitPassed::is(&err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                }
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                }
            }
        }

        fn arm_udp_recv(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            buf: Vec<u8>,
        ) {
            let now = state.now();
            let io_arc = state.io.upgrade();
            let (raw, attempt_deadline, canceled) = {
                let Some(query) = state.active_queries.get(&query_id) else {
                    return;
                };
                let Some(sub) = query.subqueries[family_idx].as_ref() else {
                    return;
                };
                let Some(sock) = sub.socket.as_ref() else {
                    return;
                };
                (raw_sock(sock), sub.attempt_deadline, query.is_canceled())
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }
            let remaining = attempt_deadline.saturating_duration_since(now);
            if remaining.is_zero() {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                return;
            }
            let Some(io) = io_arc else {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            };

            let frame =
                DnsIoFrame::<UdpRecvDone>::new(self, query_id, family_idx, IoEventKind::UdpRecv);
            match io.recv_udp_frame_with(
                raw,
                IoBuf {
                    bytes: buf,
                    filled: 0,
                },
                OpOptions {
                    limit: Some(remaining),
                },
                frame,
            ) {
                Ok(op_id) => {
                    if let Some(sub) = state
                        .active_queries
                        .get_mut(&query_id)
                        .and_then(|q| q.subqueries[family_idx].as_mut())
                    {
                        sub.active_op = Some(op_id);
                    }
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    self.record_error_and_retry(
                        state,
                        query_id,
                        family_idx,
                        DnsError::Io(refused.error),
                    );
                }
            }
        }

        fn on_udp_received(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            done: UdpRecvDone,
        ) {
            let (
                canceled,
                timed_out_by_timer,
                expected_server,
                expected_txid,
                host,
                qtype,
                max_cname_hops,
            ) = {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    return;
                };
                let canceled = query.is_canceled();
                let host = query.host.clone();
                let cfg = query.config.config();
                let max_cname_hops = cfg.max_cname_hops;
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    return;
                };
                sub.active_op = None;
                let expected_server = cfg.servers[sub.server_idx];
                (
                    canceled,
                    sub.timed_out_by_timer,
                    expected_server,
                    sub.txid,
                    host,
                    sub.qtype,
                    max_cname_hops,
                )
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }

            let meta = match done.result {
                Ok(meta) => meta,
                Err(err) if Cancelled::is(&err) => {
                    if timed_out_by_timer {
                        self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    } else {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::Error(DnsError::Canceled),
                        );
                    }
                    return;
                }
                Err(err) if LimitPassed::is(&err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    return;
                }
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                    return;
                }
            };

            // Off-path UDP spoofing defense: discard any datagram whose source peer does not
            // match the expected upstream server and re-arm receive until `attempt_deadline`.
            if !peers_match(meta.peer, expected_server) {
                if timed_out_by_timer {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                } else {
                    self.arm_udp_recv(state, query_id, family_idx, done.buf.bytes);
                }
                return;
            }

            let packet_len = meta.bytes_received.min(done.buf.bytes.len());
            let packet = &done.buf.bytes[..packet_len];
            match decode_response(packet, expected_txid, &host, qtype, max_cname_hops) {
                Ok(decoded) if decoded.truncated => {
                    self.start_tcp_fallback(state, query_id, family_idx);
                }
                Ok(decoded) => {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Records(decoded.records),
                    );
                }
                Err(DnsError::NxDomain) => {
                    self.finish_subquery(state, query_id, family_idx, SubQueryOutcome::NxDomain);
                }
                Err(DnsError::TooManyCnameHops) => {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Error(DnsError::TooManyCnameHops),
                    );
                }
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, err);
                }
            }
        }

        fn start_tcp_fallback(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
        ) {
            let now = state.now();
            let io_arc = state.io.upgrade();
            let (server, query_timeout, deadline, canceled) = {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    return;
                };
                let canceled = query.is_canceled();
                let deadline = query.deadline;
                let cfg = query.config.config();
                let query_timeout = cfg.query_timeout;
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    return;
                };
                sub.cancel_timer();
                sub.close_socket(io_arc.as_deref());
                (
                    cfg.servers[sub.server_idx],
                    query_timeout,
                    deadline,
                    canceled,
                )
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }

            let per_attempt = now.checked_add(query_timeout).unwrap_or(now);
            let attempt_deadline = match deadline {
                Some(overall) => overall.min(per_attempt),
                None => per_attempt,
            };
            let remaining = attempt_deadline.saturating_duration_since(now);
            if remaining.is_zero() {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Timeout),
                );
                return;
            }

            let Some(io) = io_arc else {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            };

            let sock = match io.socket_for(server) {
                Ok(sock) => sock,
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                    return;
                }
            };
            let raw = raw_sock(&sock);
            let attempt_gen = state.next_attempt_gen();
            let timer = state.timers.as_ref().and_then(|timers| {
                timers
                    .at(
                        attempt_deadline,
                        AttemptTimerFrame::into_box(self, query_id, family_idx, attempt_gen),
                    )
                    .ok()
            });

            {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    if let Some(t) = timer {
                        t.cancel();
                    }
                    io.forget_socket(raw);
                    return;
                };
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    if let Some(t) = timer {
                        t.cancel();
                    }
                    io.forget_socket(raw);
                    return;
                };
                sub.attempt_gen = attempt_gen;
                sub.attempt_deadline = attempt_deadline;
                sub.timed_out_by_timer = false;
                sub.socket = Some(sock);
                sub.timer = timer;
                sub.tcp_read_buf.clear();
                sub.tcp_expected_len = None;
            }

            let frame = DnsIoFrame::<io::Result<()>>::new(
                self,
                query_id,
                family_idx,
                IoEventKind::TcpConnect,
            );
            match io.connect_frame_with(
                raw,
                server,
                OpOptions {
                    limit: Some(remaining),
                },
                frame,
            ) {
                Ok(op_id) => {
                    if let Some(sub) = state
                        .active_queries
                        .get_mut(&query_id)
                        .and_then(|q| q.subqueries[family_idx].as_mut())
                    {
                        sub.active_op = Some(op_id);
                    }
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    self.record_error_and_retry(
                        state,
                        query_id,
                        family_idx,
                        DnsError::Io(refused.error),
                    );
                }
            }
        }

        fn on_tcp_connected(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            result: io::Result<()>,
        ) {
            let now = state.now();
            let io_arc = state.io.upgrade();
            let (canceled, timed_out_by_timer, attempt_deadline, raw, wire_query) = {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    return;
                };
                let canceled = query.is_canceled();
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    return;
                };
                sub.active_op = None;
                let Some(sock) = sub.socket.as_ref() else {
                    return;
                };
                (
                    canceled,
                    sub.timed_out_by_timer,
                    sub.attempt_deadline,
                    raw_sock(sock),
                    sub.wire_query.clone(),
                )
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }

            match result {
                Ok(()) => {}
                Err(err) if Cancelled::is(&err) => {
                    if timed_out_by_timer {
                        self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    } else {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::Error(DnsError::Canceled),
                        );
                    }
                    return;
                }
                Err(err) if LimitPassed::is(&err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    return;
                }
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                    return;
                }
            }

            let remaining = attempt_deadline.saturating_duration_since(now);
            if remaining.is_zero() {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                return;
            }
            let Some(io) = io_arc else {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            };

            let Ok(wire_len) = u16::try_from(wire_query.len()) else {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::MalformedPacket),
                );
                return;
            };
            let mut framed = Vec::with_capacity(2 + wire_query.len());
            framed.extend_from_slice(&wire_len.to_be_bytes());
            framed.extend_from_slice(&wire_query);
            let filled = framed.len();

            let frame = DnsIoFrame::<IoDone>::new(self, query_id, family_idx, IoEventKind::TcpSend);
            match io.send_frame_with(
                raw,
                IoBuf {
                    bytes: framed,
                    filled,
                },
                OpOptions {
                    limit: Some(remaining),
                },
                frame,
            ) {
                Ok(op_id) => {
                    if let Some(sub) = state
                        .active_queries
                        .get_mut(&query_id)
                        .and_then(|q| q.subqueries[family_idx].as_mut())
                    {
                        sub.active_op = Some(op_id);
                    }
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    self.record_error_and_retry(
                        state,
                        query_id,
                        family_idx,
                        DnsError::Io(refused.error),
                    );
                }
            }
        }

        fn on_tcp_sent(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            done: IoDone,
        ) {
            let (canceled, timed_out_by_timer) = {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    return;
                };
                let canceled = query.is_canceled();
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    return;
                };
                sub.active_op = None;
                (canceled, sub.timed_out_by_timer)
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }

            match done.result {
                Ok(_) => {
                    let mut buf = done.buf.bytes;
                    buf.resize(TCP_READ_CHUNK_BYTES, 0);
                    self.arm_tcp_recv(state, query_id, family_idx, buf);
                }
                Err(err) if Cancelled::is(&err) => {
                    if timed_out_by_timer {
                        self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    } else {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::Error(DnsError::Canceled),
                        );
                    }
                }
                Err(err) if LimitPassed::is(&err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                }
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                }
            }
        }

        fn arm_tcp_recv(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            buf: Vec<u8>,
        ) {
            let now = state.now();
            let io_arc = state.io.upgrade();
            let (raw, attempt_deadline, canceled) = {
                let Some(query) = state.active_queries.get(&query_id) else {
                    return;
                };
                let Some(sub) = query.subqueries[family_idx].as_ref() else {
                    return;
                };
                let Some(sock) = sub.socket.as_ref() else {
                    return;
                };
                (raw_sock(sock), sub.attempt_deadline, query.is_canceled())
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }
            let remaining = attempt_deadline.saturating_duration_since(now);
            if remaining.is_zero() {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                return;
            }
            let Some(io) = io_arc else {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            };

            let frame = DnsIoFrame::<IoDone>::new(self, query_id, family_idx, IoEventKind::TcpRecv);
            match io.recv_frame_with(
                raw,
                IoBuf {
                    bytes: buf,
                    filled: 0,
                },
                OpOptions {
                    limit: Some(remaining),
                },
                frame,
            ) {
                Ok(op_id) => {
                    if let Some(sub) = state
                        .active_queries
                        .get_mut(&query_id)
                        .and_then(|q| q.subqueries[family_idx].as_mut())
                    {
                        sub.active_op = Some(op_id);
                    }
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    self.record_error_and_retry(
                        state,
                        query_id,
                        family_idx,
                        DnsError::Io(refused.error),
                    );
                }
            }
        }

        fn on_tcp_received(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            done: IoDone,
        ) {
            let (canceled, timed_out_by_timer, expected_txid, host, qtype, max_cname_hops) = {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    return;
                };
                let canceled = query.is_canceled();
                let host = query.host.clone();
                let max_cname_hops = query.config.config().max_cname_hops;
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    return;
                };
                sub.active_op = None;
                (
                    canceled,
                    sub.timed_out_by_timer,
                    sub.txid,
                    host,
                    sub.qtype,
                    max_cname_hops,
                )
            };

            if canceled {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Canceled),
                );
                return;
            }

            let n = match done.result {
                Ok(0) => {
                    self.record_error_and_retry(
                        state,
                        query_id,
                        family_idx,
                        DnsError::MalformedPacket,
                    );
                    return;
                }
                Ok(n) => n,
                Err(err) if Cancelled::is(&err) => {
                    if timed_out_by_timer {
                        self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    } else {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::Error(DnsError::Canceled),
                        );
                    }
                    return;
                }
                Err(err) if LimitPassed::is(&err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    return;
                }
                Err(err) => {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                    return;
                }
            };

            enum TcpProgress {
                NeedMore,
                Malformed,
                Complete(Vec<u8>),
            }

            let progress = {
                let Some(sub) = state
                    .active_queries
                    .get_mut(&query_id)
                    .and_then(|q| q.subqueries[family_idx].as_mut())
                else {
                    return;
                };
                let received = n.min(done.buf.bytes.len());
                sub.tcp_read_buf
                    .extend_from_slice(&done.buf.bytes[..received]);

                if sub.tcp_expected_len.is_none() && sub.tcp_read_buf.len() >= 2 {
                    let expected = usize::from(u16::from_be_bytes([
                        sub.tcp_read_buf[0],
                        sub.tcp_read_buf[1],
                    ]));
                    if expected < DNS_HEADER_LEN {
                        TcpProgress::Malformed
                    } else {
                        sub.tcp_expected_len = Some(expected);
                        if sub.tcp_read_buf.len() >= 2 + expected {
                            TcpProgress::Complete(sub.tcp_read_buf[2..2 + expected].to_vec())
                        } else {
                            TcpProgress::NeedMore
                        }
                    }
                } else if let Some(expected) = sub.tcp_expected_len {
                    if sub.tcp_read_buf.len() >= 2 + expected {
                        TcpProgress::Complete(sub.tcp_read_buf[2..2 + expected].to_vec())
                    } else {
                        TcpProgress::NeedMore
                    }
                } else {
                    TcpProgress::NeedMore
                }
            };

            match progress {
                TcpProgress::NeedMore => {
                    if timed_out_by_timer {
                        self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                    } else {
                        self.arm_tcp_recv(state, query_id, family_idx, done.buf.bytes);
                    }
                }
                TcpProgress::Malformed => {
                    self.record_error_and_retry(
                        state,
                        query_id,
                        family_idx,
                        DnsError::MalformedPacket,
                    );
                }
                TcpProgress::Complete(wire_packet) => {
                    match decode_response(&wire_packet, expected_txid, &host, qtype, max_cname_hops)
                    {
                        Ok(decoded) if decoded.truncated => {
                            self.record_error_and_retry(
                                state,
                                query_id,
                                family_idx,
                                DnsError::MalformedPacket,
                            );
                        }
                        Ok(decoded) => {
                            self.finish_subquery(
                                state,
                                query_id,
                                family_idx,
                                SubQueryOutcome::Records(decoded.records),
                            );
                        }
                        Err(DnsError::NxDomain) => {
                            self.finish_subquery(
                                state,
                                query_id,
                                family_idx,
                                SubQueryOutcome::NxDomain,
                            );
                        }
                        Err(DnsError::TooManyCnameHops) => {
                            self.finish_subquery(
                                state,
                                query_id,
                                family_idx,
                                SubQueryOutcome::Error(DnsError::TooManyCnameHops),
                            );
                        }
                        Err(err) => {
                            self.record_error_and_retry(state, query_id, family_idx, err);
                        }
                    }
                }
            }
        }

        fn on_io_abandoned(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
        ) {
            if let Some(sub) = state
                .active_queries
                .get_mut(&query_id)
                .and_then(|q| q.subqueries[family_idx].as_mut())
            {
                sub.active_op = None;
            }
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
        }

        fn record_error_and_retry(
            self: &Arc<Self>,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            err: DnsError,
        ) {
            let now = state.now();
            let io_arc = state.io.upgrade();

            enum NextAction {
                Retry,
                Finish(DnsError),
            }

            let action = {
                let Some(query) = state.active_queries.get_mut(&query_id) else {
                    return;
                };
                let canceled = query.is_canceled();
                let deadline = query.deadline;
                let cfg = query.config.config();
                let max_attempts = cfg.max_attempts_per_server;
                let server_count = cfg.servers.len();
                let Some(sub) = query.subqueries[family_idx].as_mut() else {
                    return;
                };
                sub.cancel_timer();
                sub.close_socket(io_arc.as_deref());
                sub.last_error = Some(err);

                if canceled {
                    NextAction::Finish(DnsError::Canceled)
                } else if deadline.is_some_and(|d| now >= d) {
                    NextAction::Finish(DnsError::Timeout)
                } else {
                    sub.attempt += 1;
                    if sub.attempt < max_attempts {
                        NextAction::Retry
                    } else {
                        sub.attempt = 0;
                        sub.server_idx += 1;
                        if sub.server_idx < server_count {
                            NextAction::Retry
                        } else {
                            let final_err = sub.last_error.take().unwrap_or(DnsError::Timeout);
                            NextAction::Finish(final_err)
                        }
                    }
                }
            };

            match action {
                NextAction::Retry => self.start_udp_attempt(state, query_id, family_idx),
                NextAction::Finish(final_err) => {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Error(final_err),
                    );
                }
            }
        }

        fn finish_subquery(
            &self,
            state: &mut DnsState,
            query_id: u64,
            family_idx: usize,
            outcome: SubQueryOutcome,
        ) {
            let io_arc = state.io.upgrade();
            if let Some(query) = state.active_queries.get_mut(&query_id) {
                if let Some(mut sub) = query.subqueries[family_idx].take() {
                    sub.cancel_timer();
                    sub.close_socket(io_arc.as_deref());
                }
                query.outcomes[family_idx] = Some(outcome);
            }
            self.maybe_finish_query(state, query_id);
        }

        fn maybe_finish_query(&self, state: &mut DnsState, query_id: u64) {
            let ready = state
                .active_queries
                .get(&query_id)
                .is_some_and(|q| !q.has_active_subqueries());
            if !ready {
                return;
            }
            let Some(mut query) = state.active_queries.remove(&query_id) else {
                return;
            };

            let result = if query.is_canceled() {
                Err(DnsError::Canceled)
            } else {
                let pref = query.config.config().family_preference;
                let a_out = query.outcomes[FAMILY_A_IDX].take();
                let aaaa_out = query.outcomes[FAMILY_AAAA_IDX].take();

                let mut raw_ips: Vec<IpAddr> = Vec::new();
                let mut min_ttl_secs: Option<u32> = None;
                let mut saw_nxdomain = false;
                let mut first_error: Option<DnsError> = None;

                let ordered_outcomes = match pref {
                    IpFamilyPreference::DualStackPreferV6 | IpFamilyPreference::V6Only => {
                        [aaaa_out, a_out]
                    }
                    IpFamilyPreference::DualStackPreferV4 | IpFamilyPreference::V4Only => {
                        [a_out, aaaa_out]
                    }
                };

                for outcome in ordered_outcomes.into_iter().flatten() {
                    match outcome {
                        SubQueryOutcome::Records(recs) => {
                            for rec in recs {
                                min_ttl_secs =
                                    Some(min_ttl_secs.map_or(rec.ttl, |m| m.min(rec.ttl)));
                                if !raw_ips.contains(&rec.ip) {
                                    raw_ips.push(rec.ip);
                                }
                            }
                        }
                        SubQueryOutcome::NxDomain => {
                            saw_nxdomain = true;
                        }
                        SubQueryOutcome::Error(err) => {
                            if first_error.is_none() {
                                first_error = Some(err);
                            }
                        }
                    }
                }

                if !raw_ips.is_empty() {
                    let ordered = filter_and_order_ips(&raw_ips, pref);
                    // Only cache when config generation matches and no family failed (prevents
                    // stale-server answers or degraded single-family results from poisoning the
                    // dual-stack cache for max_ttl).
                    if !state.stopping
                        && query.config_gen == state.config_gen
                        && first_error.is_none()
                    {
                        let ttl = Duration::from_secs(u64::from(min_ttl_secs.unwrap_or(0)));
                        let now = state.now();
                        state
                            .cache
                            .insert(&query.host, pref, ordered.clone(), ttl, now);
                    }
                    Ok(ordered
                        .into_iter()
                        .map(|ip| SocketAddr::new(ip, query.port))
                        .collect())
                } else if saw_nxdomain {
                    Err(DnsError::NxDomain)
                } else if let Some(err) = first_error {
                    Err(err)
                } else {
                    Err(DnsError::NoRecords)
                }
            };

            query.deliver(result);
            self.maybe_finish_stop(state);
        }

        fn on_stop(self: &Arc<Self>, state: &mut DnsState, frame: FrameBox) {
            if state.finished {
                let _ = state.sink.offer(frame);
                return;
            }
            state.stops.push(frame);
            if !state.stopping {
                state.stopping = true;
                self.cancel_all_in_flight(state);
            }
            self.maybe_finish_stop(state);
        }

        fn on_released(self: &Arc<Self>, state: &mut DnsState) {
            state.released = true;
            if !state.stopping && !state.finished {
                state.stopping = true;
                self.cancel_all_in_flight(state);
            }
            self.maybe_finish_stop(state);
        }

        fn cancel_all_in_flight(self: &Arc<Self>, state: &mut DnsState) {
            let ids: Vec<u64> = state.active_queries.keys().copied().collect();
            for query_id in ids {
                self.on_cancel_query(state, query_id);
            }
        }

        fn maybe_finish_stop(&self, state: &mut DnsState) {
            if state.stopping && !state.finished && state.active_queries.is_empty() {
                state.finished = true;
                state.cache.clear();
                state.timers = None;
                state.io = Weak::new();
                for stop_frame in take(&mut state.stops) {
                    let _ = state.sink.offer(stop_frame);
                }
            }
            if state.finished && state.released && !state.completed {
                state.completed = true;
                self.station.complete();
            }
        }
    }

    struct ResolverHandleInner {
        actor: Arc<DnsActor>,
    }

    impl Drop for ResolverHandleInner {
        fn drop(&mut self) {
            self.actor.stopped.store(true, Ordering::Release);
            self.actor.station.post(DnsEvent::Released);
        }
    }

    /// Lattice-native, non-blocking, immediately cancellable RFC 1035 / EDNS0 DNS resolver.
    ///
    /// Runs as a single-writer `LatticeSource` (`Station` + `SourceCell`) over `AsyncIo` UDP and
    /// TCP sockets with zero locks and zero `unsafe` code. Cheap to clone; dropping the last
    /// clone triggers graceful cancellation and detaches the source from the lattice.
    #[derive(Clone)]
    pub struct AsyncDnsResolver {
        inner: Arc<ResolverHandleInner>,
    }

    impl AsyncDnsResolver {
        /// Validates `config`, creates the resolver source, and attaches it to `lattice`.
        ///
        /// `io`, `sink.delegate()`, and `timers` must be attached to `lattice` by the caller.
        pub fn start(
            lattice: &Arc<ControlPlaneLattice>,
            io: &Arc<AsyncIo>,
            sink: &Arc<QueueIngestSink>,
            timers: &Arc<Completions>,
            config: DnsResolverConfig,
        ) -> Result<Self, DnsConfigError> {
            let snapshot = DnsConfigSnapshot::new(config)?;
            let cfg = snapshot.config();
            let cache = DnsCache::new(cfg.cache_capacity, cfg.min_ttl, cfg.max_ttl);

            let actor = Arc::new_cyclic(|me: &Weak<DnsActor>| {
                let addr_seed = mix_with_zero_check(me.as_ptr().cast::<()>().addr() as u64);
                DnsActor {
                    stopped: AtomicBool::new(false),
                    next_query_id: AtomicU64::new(1),
                    frame_seed: AtomicU64::new(addr_seed),
                    sink: sink.clone(),
                    state: SourceCell::new(DnsState {
                        io: Arc::downgrade(io),
                        sink: sink.clone(),
                        timers: Some(timers.clone()),
                        config: snapshot,
                        config_gen: 1,
                        cache,
                        active_queries: BTreeMap::new(),
                        txid_seed: mix(addr_seed ^ 0x517C_C1B7_2722_0A95),
                        txid_counter: 0,
                        attempt_gen_counter: 0,
                        stopping: false,
                        finished: false,
                        released: false,
                        completed: false,
                        stops: Vec::new(),
                    }),
                    station: Station::new(me.clone()),
                }
            });

            if lattice.add_upstream(actor.clone()).is_err() {
                return Err(DnsConfigError::LatticeAttachFailed);
            }

            Ok(Self {
                inner: Arc::new(ResolverHandleInner { actor }),
            })
        }

        /// Publishes a new validated immutable [`DnsConfigSnapshot`] via the resolver's
        /// non-refusable `ControlInbox` (`ES-7`).
        ///
        /// Already in-flight queries finish against their pinned previous snapshot; subsequent
        /// lookups observe the new static hosts, upstream servers, and cache settings without
        /// locks.
        pub fn reload_config(&self, snapshot: Arc<DnsConfigSnapshot>) {
            self.inner
                .actor
                .station
                .post(DnsEvent::ReloadConfig(snapshot));
        }

        /// Stops intake, cancels all in-flight DNS operations, closes ephemeral sockets as they
        /// reap, and offers `stopped` to the ingest sink once drained (`ES-6`).
        ///
        /// Idempotent: calling `stop` more than once delivers each `stopped` frame cleanly.
        pub fn stop(&self, stopped: FrameBox) {
            self.inner.actor.stopped.store(true, Ordering::Release);
            self.inner.actor.station.post(DnsEvent::Stop(stopped));
        }

        /// Returns `true` once [`stop`](Self::stop) has been requested.
        #[inline]
        pub fn is_stopped(&self) -> bool {
            self.inner.actor.stopped.load(Ordering::Acquire)
        }
    }

    impl DnsResolver for AsyncDnsResolver {
        fn resolve(
            &self,
            host: &str,
            port: u16,
            cancel: &Arc<AtomicBool>,
            deadline: Option<Instant>,
            then: DnsContinuation,
        ) -> Result<DnsCancelHandle, Refused<DnsContinuation>> {
            let actor = &self.inner.actor;
            if actor.stopped.load(Ordering::Acquire) {
                return Err(Refused::new(RefuseReason::Closed, then));
            }
            if cancel.load(Ordering::Acquire) {
                let _ = actor.sink.offer(then(Err(DnsError::Canceled)));
                return Ok(DnsCancelHandle::completed(cancel.clone()));
            }

            // O(1) synchronous IP literal fast path (IPv4, plain IPv6, bracketed IPv6).
            if let Some(ip) = parse_ip_literal(host) {
                let _ = actor.sink.offer(then(Ok(vec![SocketAddr::new(ip, port)])));
                return Ok(DnsCancelHandle::completed(cancel.clone()));
            }

            // Validate hostname at entry (`ES-11`).
            let normalized = match normalize_host(host) {
                Ok(name) => name,
                Err(err) => {
                    let _ = actor.sink.offer(then(Err(err)));
                    return Ok(DnsCancelHandle::completed(cancel.clone()));
                }
            };

            let query_id = actor.next_query_id.fetch_add(1, Ordering::Relaxed);
            let weak_actor = Arc::downgrade(actor);
            let cancel_handle = DnsCancelHandle::with_hook(
                cancel.clone(),
                Arc::new(move || {
                    if let Some(actor) = weak_actor.upgrade() {
                        actor.station.post(DnsEvent::CancelQuery(query_id));
                    }
                }),
            );

            actor.station.post(DnsEvent::Resolve(PendingResolve {
                query_id,
                host: normalized,
                port,
                cancel: cancel.clone(),
                deadline,
                sink: actor.sink.clone(),
                then: Some(then),
            }));

            Ok(cancel_handle)
        }
    }

    impl fmt::Debug for AsyncDnsResolver {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("AsyncDnsResolver")
                .field("stopped", &self.is_stopped())
                .finish()
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub use async_resolver::AsyncDnsResolver;

#[cfg(test)]
mod tests {
    use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::time::{Duration, Instant};

    use super::{
        DEFAULT_EDNS_UDP_PAYLOAD_SIZE, DEFAULT_MAX_CNAME_HOPS, DnsCache, DnsCancelHandle,
        DnsConfigError, DnsConfigSnapshot, DnsError, DnsIpRecord, DnsResolverConfig,
        IpFamilyPreference, MAX_COMPRESSION_JUMPS, MAX_DNS_LABEL_LEN, MAX_DNS_WIRE_NAME_LEN,
        RecordType, decode_name, decode_response, encode_query, normalize_host, parse_hosts_file,
        parse_ip_literal,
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
    fn push_rr_ptr(
        pkt: &mut Vec<u8>,
        ptr_offset: u16,
        rr_type: RecordType,
        ttl: u32,
        rdata: &[u8],
    ) {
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
        let wire =
            encode_query(0xBEEF, "Example.COM.", RecordType::Aaaa, 1232).expect("valid query");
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
}
