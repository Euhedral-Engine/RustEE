//! Lattice-native, non-blocking, immediately cancellable RFC 1035 / RFC 6891 (EDNS0) DNS
//! resolver.
//!
//! This module provides:
//! - [`codec`]: pure sans-IO RFC 1035 / EDNS0 query encoding and strict response decoding with
//!   strictly monotonic compression-pointer loop defense (`#![forbid(unsafe_code)]`, portable to
//!   all targets and Miri-clean).
//! - [`DnsResolverConfig`], [`DnsConfigSnapshot`], [`ResolvConf`], [`parse_resolv_conf`],
//!   [`parse_hosts_file`], [`expand_search_candidates`], and [`DnsCache`]: explicitly validated
//!   configuration, immutable config snapshots for lock-free live reload (`ES-7`), system
//!   `resolv.conf` / hosts parsing with `search`/`ndots` candidate expansion, and bounded TTL
//!   caching.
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
    /// An entry in `search_domains` failed DNS search-domain validation.
    InvalidSearchDomain(String),
    /// `ndots` exceeded [`MAX_NDOTS`] (`15`).
    InvalidNdots(u8),
    /// Upstream `servers` list was empty when network servers were explicitly required.
    NoServers,
    /// Attaching the resolver source to the `ControlPlaneLattice` failed.
    LatticeAttachFailed,
    /// The configured attempt timer storage could not be reserved.
    TimerCapacity(usize),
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
            Self::InvalidSearchDomain(domain) => {
                write!(f, "invalid search_domains entry: {domain:?}")
            }
            Self::InvalidNdots(ndots) => {
                write!(f, "ndots must be in 0..={MAX_NDOTS}, got {ndots}")
            }
            Self::NoServers => f.write_str("DNS resolver requires at least one upstream server"),
            Self::LatticeAttachFailed => {
                f.write_str("failed to attach DNS resolver source to control-plane lattice")
            }
            Self::TimerCapacity(limit) => write!(f, "cannot reserve {limit} DNS attempt timers"),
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
/// Every timeout, retry count, EDNS buffer size, cache bound, search list, `ndots` threshold,
/// and upstream server list is caller-configured and validated at construction (`ES-5`, `ES-11`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DnsResolverConfig {
    /// Ordered upstream DNS nameserver socket addresses (`ip:port`, typically port `53`).
    pub servers: Vec<SocketAddr>,
    /// Ordered DNS search domains appended to non-FQDN hostnames (normalized on snapshot build).
    pub search_domains: Vec<String>,
    /// Minimum dot count for trying the bare hostname before `search_domains` (`0..=15`, default `1`).
    pub ndots: u8,
    /// Per-attempt UDP/TCP timeout (`> Duration::ZERO`).
    pub query_timeout: Duration,
    /// Attempts per server before falling back to the next server (`>= 1`).
    pub max_attempts_per_server: u32,
    /// Maximum slots reserved by network queries for attempt timers. `None` permits growth.
    pub max_attempt_timers: Option<usize>,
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
            search_domains: Vec::new(),
            ndots: DEFAULT_NDOTS,
            query_timeout: DEFAULT_QUERY_TIMEOUT,
            max_attempts_per_server: DEFAULT_MAX_ATTEMPTS_PER_SERVER,
            max_attempt_timers: None,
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
    /// Builds a configuration from optional `resolv.conf(5)` and hosts file text.
    ///
    /// Keeps all other settings at their [`DnsResolverConfig::default()`] values.
    pub fn from_system_texts(resolv_conf: Option<&str>, hosts: Option<&str>) -> Self {
        let mut cfg = Self::default();
        if let Some(text) = resolv_conf {
            let parsed = parse_resolv_conf(text);
            cfg.servers = parsed.nameservers;
            cfg.search_domains = parsed.search_domains;
            cfg.ndots = parsed.ndots;
        }
        if let Some(text) = hosts {
            cfg.static_hosts = parse_hosts_file(text);
        }
        cfg
    }

    /// Loads system DNS settings at cold startup without panicking.
    ///
    /// On Unix, performs bounded reads of `/etc/resolv.conf` ([`MAX_RESOLV_CONF_BYTES`]) and
    /// `/etc/hosts` ([`MAX_HOSTS_FILE_BYTES`]); missing or unreadable files degrade gracefully to
    /// empty fields. On non-Unix targets, returns [`DnsResolverConfig::default()`].
    pub fn from_system() -> Self {
        #[cfg(unix)]
        {
            let (resolv, hosts) = resolv_conf::read_system_texts();
            Self::from_system_texts(resolv.as_deref(), hosts.as_deref())
        }
        #[cfg(not(unix))]
        {
            Self::default()
        }
    }

    /// Validates all configuration bounds (`ES-5`, `ES-11`).
    ///
    /// Empty `servers` is permitted so static-hosts-only configurations can be built; network
    /// lookups against an empty server list fail cleanly with [`DnsError::NoServers`]. Call
    /// [`validate_with_servers`](Self::validate_with_servers) to require at least one upstream
    /// nameserver upfront.
    pub fn validate(&self) -> Result<(), DnsConfigError> {
        if self.ndots > MAX_NDOTS {
            return Err(DnsConfigError::InvalidNdots(self.ndots));
        }
        for raw_domain in &self.search_domains {
            if normalize_search_domain(raw_domain).is_err() {
                return Err(DnsConfigError::InvalidSearchDomain(raw_domain.clone()));
            }
        }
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
    normalized_search_domains: Vec<String>,
}

impl DnsConfigSnapshot {
    /// Validates `config`, normalizes its `static_hosts` keys and `search_domains` to lowercase
    /// ASCII without leading/trailing dots, and wraps the immutable snapshot in an `Arc`.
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
        let mut normalized_search_domains = Vec::with_capacity(config.search_domains.len());
        for raw_domain in &config.search_domains {
            let normalized = normalize_search_domain(raw_domain)
                .map_err(|_| DnsConfigError::InvalidSearchDomain(raw_domain.clone()))?;
            if !normalized_search_domains.contains(&normalized) {
                normalized_search_domains.push(normalized);
            }
        }
        Ok(Arc::new(Self {
            config,
            normalized_static_hosts,
            normalized_search_domains,
        }))
    }

    /// Returns the validated [`DnsResolverConfig`].
    #[inline]
    pub fn config(&self) -> &DnsResolverConfig {
        &self.config
    }

    /// Returns the normalized, deduplicated search domains for this snapshot.
    #[inline]
    pub fn search_domains(&self) -> &[String] {
        &self.normalized_search_domains
    }

    /// Returns the validated `ndots` threshold for this snapshot (`0..=15`).
    #[inline]
    pub const fn ndots(&self) -> u8 {
        self.config.ndots
    }

    /// Looks up a normalized (lowercase, no trailing dot) hostname in the static hosts table.
    #[inline]
    pub fn lookup_static(&self, normalized_host: &str) -> Option<&[IpAddr]> {
        self.normalized_static_hosts
            .get(normalized_host)
            .map(Vec::as_slice)
    }

    /// Builds the ordered list of candidate hostnames for `raw_host` under this snapshot's
    /// `search_domains`, `ndots`, and `static_hosts` (`files dns` precedence).
    pub fn resolve_candidates(&self, raw_host: &str) -> Result<Vec<String>, DnsError> {
        let is_fqdn = raw_host.ends_with('.');
        let normalized = normalize_host(raw_host)?;
        Ok(self.candidates_for_normalized(normalized, is_fqdn))
    }

    pub(crate) fn candidates_for_normalized(
        &self,
        normalized: String,
        is_fqdn: bool,
    ) -> Vec<String> {
        resolv_conf::expand_normalized_candidates(
            normalized,
            is_fqdn,
            &self.normalized_search_domains,
            self.config.ndots,
            |host| self.normalized_static_hosts.contains_key(host),
        )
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

pub mod resolv_conf;

pub use resolv_conf::{
    DEFAULT_DNS_PORT, DEFAULT_NDOTS, MAX_DNS_NAME_TEXT_LEN, MAX_HOSTS_FILE_BYTES, MAX_NDOTS,
    MAX_RESOLV_CONF_BYTES, ResolvConf, expand_search_candidates, normalize_search_domain,
    parse_resolv_conf, read_bounded_text,
};

#[cfg(any(target_os = "linux", target_os = "android", windows))]
mod async_resolver;

#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub use async_resolver::AsyncDnsResolver;

#[cfg(test)]
#[path = "../tests/unit/dns.rs"]
mod tests;
