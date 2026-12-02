//! RFC 9204 QPACK header compression codec and RFC 9114 section 4.3 HTTP/3 header validation.
//!
//! - Complete 99-entry RFC 9204 Appendix A static table (`0..=98`) with compile-time O(1)
//!   [`KnownHeader`] reverse lookup.
//! - Shared RFC 7541 Huffman codec via [`crate::proto::huffman`] (strict padding/EOS refusal ->
//!   `QPACK_DECOMPRESSION_FAILED`).
//! - Static-only default mode (`max_table_capacity == 0`, `max_blocked_streams == 0`: zero
//!   cross-stream head-of-line blocking and zero dynamic state) plus full optional bounded dynamic
//!   table mode (encoder/decoder instruction streams, blocked streams, strict error codes).
//! - Sensitive headers (`Authorization`, `Proxy-Authorization`, `Cookie`, `Set-Cookie`, and any
//!   `HeaderValue` with `is_sensitive() == true`) ALWAYS encoded with Never-Indexed (`N = 1`).
//! - Strict RFC 9114 section 4.3 request, response, and trailer validation.

use std::collections::{HashMap, VecDeque};
use std::error::Error;
use std::fmt;

use bytes::{BufMut, BytesMut};

use crate::message::{
    Authority, HeaderField, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead,
    ResponseHead, Scheme, Version, is_tchar, is_valid_header_value_byte,
};
use crate::piece::{BufferPool, Piece};
use crate::proto::h1::is_forbidden_trailer_header;
use crate::proto::huffman::{
    HuffmanError, PrefixIntError, decode_prefix_int, encode_prefix_int, huffman_decode,
    huffman_encode, huffman_encoded_len,
};

use super::frame::H3ErrorCode;

/// Per-entry RFC 9204 section 3.2.1 dynamic table overhead in bytes.
pub const QPACK_ENTRY_OVERHEAD: usize = 32;

/// Number of entries in the RFC 9204 Appendix A static table (`0..=98`).
pub const QPACK_STATIC_TABLE_LEN: usize = 99;

/// RFC 9204 Appendix A static table entries indexed `0..=98`.
pub const QPACK_STATIC_TABLE: [(&str, &str); QPACK_STATIC_TABLE_LEN] = [
    (":authority", ""),                                    // 0
    (":path", "/"),                                        // 1
    ("age", "0"),                                          // 2
    ("content-disposition", ""),                           // 3
    ("content-length", "0"),                               // 4
    ("cookie", ""),                                        // 5
    ("date", ""),                                          // 6
    ("etag", ""),                                          // 7
    ("if-modified-since", ""),                             // 8
    ("if-none-match", ""),                                 // 9
    ("last-modified", ""),                                 // 10
    ("link", ""),                                          // 11
    ("location", ""),                                      // 12
    ("referer", ""),                                       // 13
    ("set-cookie", ""),                                    // 14
    (":method", "CONNECT"),                                // 15
    (":method", "DELETE"),                                 // 16
    (":method", "GET"),                                    // 17
    (":method", "HEAD"),                                   // 18
    (":method", "OPTIONS"),                                // 19
    (":method", "POST"),                                   // 20
    (":method", "PUT"),                                    // 21
    (":scheme", "http"),                                   // 22
    (":scheme", "https"),                                  // 23
    (":status", "103"),                                    // 24
    (":status", "200"),                                    // 25
    (":status", "304"),                                    // 26
    (":status", "404"),                                    // 27
    (":status", "503"),                                    // 28
    ("accept", "*/*"),                                     // 29
    ("accept", "application/dns-message"),                 // 30
    ("accept-encoding", "gzip, deflate, br"),              // 31
    ("accept-ranges", "bytes"),                            // 32
    ("access-control-allow-headers", "cache-control"),     // 33
    ("access-control-allow-headers", "content-type"),      // 34
    ("access-control-allow-origin", "*"),                  // 35
    ("cache-control", "max-age=0"),                        // 36
    ("cache-control", "max-age=2592000"),                  // 37
    ("cache-control", "max-age=604800"),                   // 38
    ("cache-control", "no-cache"),                         // 39
    ("cache-control", "no-store"),                         // 40
    ("cache-control", "public, max-age=31536000"),         // 41
    ("content-encoding", "br"),                            // 42
    ("content-encoding", "gzip"),                          // 43
    ("content-type", "application/dns-message"),           // 44
    ("content-type", "application/javascript"),            // 45
    ("content-type", "application/json"),                  // 46
    ("content-type", "application/x-www-form-urlencoded"), // 47
    ("content-type", "image/gif"),                         // 48
    ("content-type", "image/jpeg"),                        // 49
    ("content-type", "image/png"),                         // 50
    ("content-type", "text/css"),                          // 51
    ("content-type", "text/html; charset=utf-8"),          // 52
    ("content-type", "text/plain"),                        // 53
    ("content-type", "text/plain;charset=utf-8"),          // 54
    ("range", "bytes=0-"),                                 // 55
    ("strict-transport-security", "max-age=31536000"),     // 56
    (
        "strict-transport-security",
        "max-age=31536000; includesubdomains",
    ), // 57
    (
        "strict-transport-security",
        "max-age=31536000; includesubdomains; preload",
    ), // 58
    ("vary", "accept-encoding"),                           // 59
    ("vary", "origin"),                                    // 60
    ("x-content-type-options", "nosniff"),                 // 61
    ("x-xss-protection", "1; mode=block"),                 // 62
    (":status", "100"),                                    // 63
    (":status", "204"),                                    // 64
    (":status", "206"),                                    // 65
    (":status", "302"),                                    // 66
    (":status", "400"),                                    // 67
    (":status", "403"),                                    // 68
    (":status", "421"),                                    // 69
    (":status", "425"),                                    // 70
    (":status", "500"),                                    // 71
    ("accept-language", ""),                               // 72
    ("access-control-allow-credentials", "FALSE"),         // 73
    ("access-control-allow-credentials", "TRUE"),          // 74
    ("access-control-allow-headers", "*"),                 // 75
    ("access-control-allow-methods", "get"),               // 76
    ("access-control-allow-methods", "get, post, options"), // 77
    ("access-control-allow-methods", "options"),           // 78
    ("access-control-expose-headers", "content-length"),   // 79
    ("access-control-request-headers", "content-type"),    // 80
    ("access-control-request-method", "get"),              // 81
    ("access-control-request-method", "post"),             // 82
    ("alt-svc", "clear"),                                  // 83
    ("authorization", ""),                                 // 84
    (
        "content-security-policy",
        "script-src 'none'; object-src 'none'; base-uri 'none'",
    ), // 85
    ("early-data", "1"),                                   // 86
    ("expect-ct", ""),                                     // 87
    ("forwarded", ""),                                     // 88
    ("if-range", ""),                                      // 89
    ("origin", ""),                                        // 90
    ("purpose", "prefetch"),                               // 91
    ("server", ""),                                        // 92
    ("timing-allow-origin", "*"),                          // 93
    ("upgrade-insecure-requests", "1"),                    // 94
    ("user-agent", ""),                                    // 95
    ("x-forwarded-for", ""),                               // 96
    ("x-frame-options", "deny"),                           // 97
    ("x-frame-options", "sameorigin"),                     // 98
];

const NO_STATIC_IDX: u8 = u8::MAX;

/// Compile-time O(1) lookup from [`KnownHeader`] discriminant to its primary QPACK static table
/// index (`0..=98`, or `u8::MAX` if absent).
const KNOWN_HEADER_TO_QPACK_INDEX: [u8; KnownHeader::COUNT] = {
    let mut table = [NO_STATIC_IDX; KnownHeader::COUNT];
    table[KnownHeader::Age as usize] = 2;
    table[KnownHeader::ContentDisposition as usize] = 3;
    table[KnownHeader::ContentLength as usize] = 4;
    table[KnownHeader::Cookie as usize] = 5;
    table[KnownHeader::Date as usize] = 6;
    table[KnownHeader::Etag as usize] = 7;
    table[KnownHeader::IfModifiedSince as usize] = 8;
    table[KnownHeader::IfNoneMatch as usize] = 9;
    table[KnownHeader::LastModified as usize] = 10;
    table[KnownHeader::Link as usize] = 11;
    table[KnownHeader::Location as usize] = 12;
    table[KnownHeader::Referer as usize] = 13;
    table[KnownHeader::SetCookie as usize] = 14;
    table[KnownHeader::Accept as usize] = 29;
    table[KnownHeader::AcceptEncoding as usize] = 31;
    table[KnownHeader::AcceptRanges as usize] = 32;
    table[KnownHeader::AccessControlAllowHeaders as usize] = 33;
    table[KnownHeader::AccessControlAllowOrigin as usize] = 35;
    table[KnownHeader::CacheControl as usize] = 36;
    table[KnownHeader::ContentEncoding as usize] = 42;
    table[KnownHeader::ContentType as usize] = 44;
    table[KnownHeader::Range as usize] = 55;
    table[KnownHeader::StrictTransportSecurity as usize] = 56;
    table[KnownHeader::Vary as usize] = 59;
    table[KnownHeader::XContentTypeOptions as usize] = 61;
    table[KnownHeader::AcceptLanguage as usize] = 72;
    table[KnownHeader::AccessControlAllowCredentials as usize] = 73;
    table[KnownHeader::AccessControlAllowMethods as usize] = 76;
    table[KnownHeader::AccessControlExposeHeaders as usize] = 79;
    table[KnownHeader::AccessControlRequestHeaders as usize] = 80;
    table[KnownHeader::AccessControlRequestMethod as usize] = 81;
    table[KnownHeader::AltSvc as usize] = 83;
    table[KnownHeader::Authorization as usize] = 84;
    table[KnownHeader::ContentSecurityPolicy as usize] = 85;
    table[KnownHeader::EarlyData as usize] = 86;
    table[KnownHeader::Forwarded as usize] = 88;
    table[KnownHeader::IfRange as usize] = 89;
    table[KnownHeader::Origin as usize] = 90;
    table[KnownHeader::Purpose as usize] = 91;
    table[KnownHeader::Server as usize] = 92;
    table[KnownHeader::TimingAllowOrigin as usize] = 93;
    table[KnownHeader::UpgradeInsecureRequests as usize] = 94;
    table[KnownHeader::UserAgent as usize] = 95;
    table[KnownHeader::XForwardedFor as usize] = 96;
    table[KnownHeader::XFrameOptions as usize] = 97;
    table
};

/// Returns the `(name, value)` static table entry for 0-based `index` (`0..=98`).
#[inline]
pub const fn static_table_get(index: usize) -> Option<(&'static str, &'static str)> {
    if index >= QPACK_STATIC_TABLE_LEN {
        return None;
    }
    Some(QPACK_STATIC_TABLE[index])
}

/// Returns the primary QPACK static table index for a [`KnownHeader`], if present.
#[inline]
pub const fn static_index_for_known(known: KnownHeader) -> Option<usize> {
    let idx = KNOWN_HEADER_TO_QPACK_INDEX[known as usize];
    if idx == NO_STATIC_IDX {
        None
    } else {
        Some(idx as usize)
    }
}

/// Looks up `(name, value)` in the RFC 9204 static table, returning `(index, exact_value_match)`.
fn lookup_static(name: &[u8], value: &[u8]) -> Option<(usize, bool)> {
    if name.starts_with(b":") {
        return match name {
            b":authority" => Some((0, value.is_empty())),
            b":path" => Some((1, value == b"/")),
            b":method" => match value {
                b"CONNECT" => Some((15, true)),
                b"DELETE" => Some((16, true)),
                b"GET" => Some((17, true)),
                b"HEAD" => Some((18, true)),
                b"OPTIONS" => Some((19, true)),
                b"POST" => Some((20, true)),
                b"PUT" => Some((21, true)),
                _ => Some((17, false)),
            },
            b":scheme" => match value {
                b"http" => Some((22, true)),
                b"https" => Some((23, true)),
                _ => Some((23, false)),
            },
            b":status" => match value {
                b"103" => Some((24, true)),
                b"200" => Some((25, true)),
                b"304" => Some((26, true)),
                b"404" => Some((27, true)),
                b"503" => Some((28, true)),
                b"100" => Some((63, true)),
                b"204" => Some((64, true)),
                b"206" => Some((65, true)),
                b"302" => Some((66, true)),
                b"400" => Some((67, true)),
                b"403" => Some((68, true)),
                b"421" => Some((69, true)),
                b"425" => Some((70, true)),
                b"500" => Some((71, true)),
                _ => Some((25, false)),
            },
            _ => None,
        };
    }

    if let Some(known) = KnownHeader::from_lowercase_bytes(name) {
        let base_idx = static_index_for_known(known)?;
        if QPACK_STATIC_TABLE[base_idx].1.as_bytes() == value {
            return Some((base_idx, true));
        }
        // Check multi-value static groups (small contiguous scans).
        match known {
            KnownHeader::Accept if value == b"application/dns-message" => return Some((30, true)),
            KnownHeader::AccessControlAllowHeaders => {
                if value == b"content-type" {
                    return Some((34, true));
                }
                if value == b"*" {
                    return Some((75, true));
                }
            }
            KnownHeader::CacheControl => {
                if let Some(idx) = find_static_value_in_range(37, 41, value) {
                    return Some((idx, true));
                }
            }
            KnownHeader::ContentEncoding if value == b"gzip" => return Some((43, true)),
            KnownHeader::ContentType => {
                if let Some(idx) = find_static_value_in_range(45, 54, value) {
                    return Some((idx, true));
                }
            }
            KnownHeader::StrictTransportSecurity => {
                if let Some(idx) = find_static_value_in_range(57, 58, value) {
                    return Some((idx, true));
                }
            }
            KnownHeader::Vary if value == b"origin" => return Some((60, true)),
            KnownHeader::AccessControlAllowCredentials if value == b"TRUE" => {
                return Some((74, true));
            }
            KnownHeader::AccessControlAllowMethods => {
                if let Some(idx) = find_static_value_in_range(77, 78, value) {
                    return Some((idx, true));
                }
            }
            KnownHeader::AccessControlRequestMethod if value == b"post" => return Some((82, true)),
            KnownHeader::XFrameOptions if value == b"sameorigin" => return Some((98, true)),
            _ => {}
        }
        return Some((base_idx, false));
    }

    // Two RFC 9204 static names not in KnownHeader: x-xss-protection (62), expect-ct (87).
    match name {
        b"x-xss-protection" => Some((62, value == b"1; mode=block")),
        b"expect-ct" => Some((87, value.is_empty())),
        _ => None,
    }
}

#[inline]
fn find_static_value_in_range(start: usize, end_inclusive: usize, value: &[u8]) -> Option<usize> {
    for (offset, &(_, v)) in QPACK_STATIC_TABLE[start..=end_inclusive].iter().enumerate() {
        if v.as_bytes() == value {
            return Some(start + offset);
        }
    }
    None
}

/// Returns `true` when `name` is sensitive and must always be encoded Never-Indexed (`N = 1`).
#[inline]
pub fn is_sensitive_header_name(name: &[u8]) -> bool {
    matches!(
        KnownHeader::from_lowercase_bytes(name),
        Some(k) if k.is_sensitive_by_default()
    )
}

/// Errors raised by QPACK field-section, encoder-stream, or decoder-stream processing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QpackError {
    /// Malformed field section, invalid Huffman, invalid index, or blocked-stream overflow.
    DecompressionFailed,
    /// Invalid instruction, capacity overflow, or invalid reference on the QPACK encoder stream.
    EncoderStreamError,
    /// Invalid stream acknowledgement or insert-count increment on the QPACK decoder stream.
    DecoderStreamError,
    /// Decoded field section exceeded `max_field_section_size` or `max_header_count`.
    FieldSectionTooLarge,
}

impl QpackError {
    /// Returns the RFC 9204 wire error code associated with this error.
    #[inline]
    pub const fn h3_error_code(self) -> H3ErrorCode {
        match self {
            Self::DecompressionFailed => H3ErrorCode::QpackDecompressionFailed,
            Self::EncoderStreamError => H3ErrorCode::QpackEncoderStreamError,
            Self::DecoderStreamError => H3ErrorCode::QpackDecoderStreamError,
            Self::FieldSectionTooLarge => H3ErrorCode::ExcessiveLoad,
        }
    }
}

impl fmt::Display for QpackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for QpackError {}

/// Raw decoded QPACK header pair before RFC 9114 section 4.3 semantic validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QpackRawHeader {
    pub name: Piece,
    pub value: Piece,
    /// `true` when decoded from a Never-Indexed (`N = 1`) literal field representation.
    pub never_indexed: bool,
}

/// Outcome of [`QpackDecoder::decode_field_section`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QpackDecodeStatus {
    /// All field lines decoded into `out`. When `section_ack_required` is `true`, the caller must
    /// emit the `SectionAcknowledgment` instruction written to `decoder_stream_out`.
    Decoded { required_insert_count: u64 },
    /// Field section requires dynamic table inserts not yet received on the QPACK encoder stream.
    Blocked { required_insert_count: u64 },
}

/// Caller-configurable bounds for [`QpackDecoder`] and [`QpackEncoder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QpackConfig {
    /// Maximum dynamic table capacity in bytes (`0` selects static-only zero-HOL mode).
    pub max_table_capacity: usize,
    /// Maximum concurrently blocked streams permitted (`0` in static-only mode).
    pub max_blocked_streams: usize,
    /// Maximum decoded field section size (including 32 B/field overhead).
    pub max_field_section_size: usize,
    /// Maximum number of header fields per field section.
    pub max_header_count: usize,
}

impl Default for QpackConfig {
    fn default() -> Self {
        Self {
            max_table_capacity: 0,
            max_blocked_streams: 0,
            max_field_section_size: 64 * 1024,
            max_header_count: 128,
        }
    }
}

#[derive(Clone, Debug)]
struct DynamicEntry {
    name: Piece,
    value: Piece,
    ref_count: usize,
}

impl DynamicEntry {
    #[inline]
    fn qpack_size(&self) -> usize {
        self.name.len() + self.value.len() + QPACK_ENTRY_OVERHEAD
    }
}

/// Bounded RFC 9204 FIFO dynamic table indexed by absolute insert count (`0, 1, 2, ...`).
#[derive(Clone, Debug)]
struct QpackDynamicTable {
    entries: VecDeque<DynamicEntry>,
    size_bytes: usize,
    capacity_bytes: usize,
    max_capacity_bytes: usize,
    insert_count: u64,
    dropped_count: u64,
}

impl QpackDynamicTable {
    fn new(max_capacity_bytes: usize) -> Self {
        Self {
            entries: VecDeque::new(),
            size_bytes: 0,
            capacity_bytes: 0,
            max_capacity_bytes,
            insert_count: 0,
            dropped_count: 0,
        }
    }

    #[inline]
    fn max_entries(&self) -> u64 {
        (self.max_capacity_bytes / QPACK_ENTRY_OVERHEAD) as u64
    }

    #[inline]
    fn insert_count(&self) -> u64 {
        self.insert_count
    }

    #[inline]
    fn size_bytes(&self) -> usize {
        self.size_bytes
    }

    #[inline]
    fn capacity_bytes(&self) -> usize {
        self.capacity_bytes
    }

    fn can_evict_for_capacity(&self, new_cap: usize) -> bool {
        let mut rem = self.size_bytes;
        for entry in &self.entries {
            if rem <= new_cap {
                break;
            }
            if entry.ref_count > 0 {
                return false;
            }
            rem -= entry.qpack_size();
        }
        true
    }

    fn can_insert_without_evicting_referenced(&self, entry_size: usize) -> bool {
        if entry_size > self.capacity_bytes {
            return false;
        }
        let mut rem = self.size_bytes;
        for entry in &self.entries {
            if rem + entry_size <= self.capacity_bytes {
                break;
            }
            if entry.ref_count > 0 {
                return false;
            }
            rem -= entry.qpack_size();
        }
        true
    }

    fn inc_ref(&mut self, abs_index: u64) {
        if abs_index >= self.dropped_count && abs_index < self.insert_count {
            let offset = (abs_index - self.dropped_count) as usize;
            if let Some(entry) = self.entries.get_mut(offset) {
                entry.ref_count = entry.ref_count.saturating_add(1);
            }
        }
    }

    fn dec_ref(&mut self, abs_index: u64) {
        if abs_index >= self.dropped_count && abs_index < self.insert_count {
            let offset = (abs_index - self.dropped_count) as usize;
            if let Some(entry) = self.entries.get_mut(offset) {
                entry.ref_count = entry.ref_count.saturating_sub(1);
            }
        }
    }

    fn set_capacity(&mut self, new_cap: usize) -> Result<(), QpackError> {
        if new_cap > self.max_capacity_bytes {
            return Err(QpackError::EncoderStreamError);
        }
        self.capacity_bytes = new_cap;
        while self.size_bytes > self.capacity_bytes {
            let Some(evicted) = self.entries.pop_front() else {
                break;
            };
            self.size_bytes -= evicted.qpack_size();
            self.dropped_count += 1;
        }
        Ok(())
    }

    fn insert(&mut self, name: Piece, value: Piece) -> Result<u64, QpackError> {
        let entry_size = name.len() + value.len() + QPACK_ENTRY_OVERHEAD;
        // RFC 9204 s3.2.2: entry larger than active table capacity is an encoder stream error.
        if entry_size > self.capacity_bytes {
            return Err(QpackError::EncoderStreamError);
        }
        while self.size_bytes + entry_size > self.capacity_bytes {
            let Some(evicted) = self.entries.pop_front() else {
                break;
            };
            self.size_bytes -= evicted.qpack_size();
            self.dropped_count += 1;
        }
        let abs_idx = self.insert_count;
        self.entries.push_back(DynamicEntry {
            name,
            value,
            ref_count: 0,
        });
        self.size_bytes += entry_size;
        self.insert_count += 1;
        Ok(abs_idx)
    }

    fn get_absolute(&self, abs_index: u64) -> Option<&DynamicEntry> {
        if abs_index < self.dropped_count || abs_index >= self.insert_count {
            return None;
        }
        let offset = (abs_index - self.dropped_count) as usize;
        self.entries.get(offset)
    }

    fn get_relative_from_insert_count(&self, rel: u64) -> Option<&DynamicEntry> {
        let abs = self.insert_count.checked_sub(1)?.checked_sub(rel)?;
        self.get_absolute(abs)
    }

    fn find_exact_below(&self, name: &[u8], value: &[u8], max_abs_exclusive: u64) -> Option<u64> {
        // Search newest entries first so references stay valid longest.
        for (rev_offset, entry) in self.entries.iter().rev().enumerate() {
            let abs = self.insert_count - 1 - (rev_offset as u64);
            if abs >= max_abs_exclusive {
                continue;
            }
            if entry.name.as_slice() == name && entry.value.as_slice() == value {
                return Some(abs);
            }
        }
        None
    }
}

const QPACK_SCRATCH_CHUNK_SIZE: usize = 4096;

#[inline]
fn carve_bytes(scratch: &mut BytesMut, bytes: &[u8]) -> Piece {
    if bytes.is_empty() {
        return Piece::default();
    }
    let needed = bytes.len();
    if scratch.is_empty() && scratch.capacity() < QPACK_SCRATCH_CHUNK_SIZE {
        let _ = scratch.try_reclaim(QPACK_SCRATCH_CHUNK_SIZE);
    }
    if scratch.capacity() < needed {
        let _ = scratch.try_reclaim(needed);
        if scratch.capacity() < needed {
            let target = needed.max(QPACK_SCRATCH_CHUNK_SIZE);
            *scratch = BytesMut::with_capacity(target);
        }
    }
    scratch.put_slice(bytes);
    BufferPool::carve_piece(scratch, needed)
}

/// Stateful RFC 9204 QPACK decoder supporting both static-only (`capacity = 0`) and bounded dynamic
/// table modes.
#[derive(Debug)]
pub struct QpackDecoder {
    config: QpackConfig,
    table: QpackDynamicTable,
    known_received_count: u64,
    encoder_stream_buf: Vec<u8>,
    huff_scratch: Vec<u8>,
    string_scratch: BytesMut,
}

impl QpackDecoder {
    /// Creates a new decoder from `config`.
    pub fn new(config: QpackConfig) -> Self {
        Self {
            table: QpackDynamicTable::new(config.max_table_capacity),
            config,
            known_received_count: 0,
            encoder_stream_buf: Vec::new(),
            huff_scratch: Vec::new(),
            string_scratch: BytesMut::with_capacity(QPACK_SCRATCH_CHUNK_SIZE),
        }
    }

    /// Returns the total dynamic table insertions processed so far.
    #[inline]
    pub fn insert_count(&self) -> u64 {
        self.table.insert_count()
    }

    /// Returns the active dynamic table capacity set by the peer encoder stream.
    #[inline]
    pub fn active_capacity(&self) -> usize {
        self.table.capacity_bytes()
    }

    /// Returns the current dynamic table occupancy in bytes.
    #[inline]
    pub fn dynamic_table_size(&self) -> usize {
        self.table.size_bytes()
    }

    /// Processes incremental bytes received on the peer's QPACK encoder unidirectional stream
    /// (`0x02`), updating the dynamic table and emitting optional `InsertCountIncrement`
    /// instructions into `decoder_stream_out`.
    pub fn feed_encoder_stream(
        &mut self,
        bytes: &[u8],
        decoder_stream_out: &mut Vec<u8>,
    ) -> Result<(), QpackError> {
        if bytes.is_empty() {
            return Ok(());
        }
        // Bound buffered partial instruction bytes: even worst-case 30-bit Huffman encoding for a
        // maximum-size entry cannot exceed `4 * max_table_capacity + 64`.
        let max_buf = self
            .config
            .max_table_capacity
            .saturating_mul(4)
            .saturating_add(64);
        let step = max_buf.max(64);

        for chunk in bytes.chunks(step) {
            self.encoder_stream_buf.extend_from_slice(chunk);
            if let Err(err) = self.process_encoder_stream_buf() {
                self.encoder_stream_buf.clear();
                return Err(err);
            }
            if self.encoder_stream_buf.len() > max_buf {
                self.encoder_stream_buf.clear();
                return Err(QpackError::EncoderStreamError);
            }
        }

        let ic = self.table.insert_count();
        if ic > self.known_received_count {
            let delta = ic - self.known_received_count;
            self.known_received_count = ic;
            // Emit Insert Count Increment (00 + 6-bit prefix) on decoder stream.
            encode_prefix_int(0x00, 6, delta, decoder_stream_out);
        }
        Ok(())
    }

    fn process_encoder_stream_buf(&mut self) -> Result<(), QpackError> {
        let mut consumed = 0usize;

        while consumed < self.encoder_stream_buf.len() {
            let slice = &self.encoder_stream_buf[consumed..];
            let b = slice[0];
            if (b & 0x80) != 0 {
                // Insert With Name Reference: 1 T NameIdx(6) + Value
                let Some(max_entry_payload) = self
                    .table
                    .capacity_bytes()
                    .checked_sub(QPACK_ENTRY_OVERHEAD)
                else {
                    return Err(QpackError::EncoderStreamError);
                };
                let is_static = (b & 0x40) != 0;
                let (idx_u64, mut pos) = match decode_prefix_int(slice, 6) {
                    Ok(v) => v,
                    Err(PrefixIntError::Truncated) => break,
                    Err(PrefixIntError::Overflow) => return Err(QpackError::EncoderStreamError),
                };
                let name = if is_static {
                    let idx =
                        usize::try_from(idx_u64).map_err(|_| QpackError::EncoderStreamError)?;
                    let (n, _) = static_table_get(idx).ok_or(QpackError::EncoderStreamError)?;
                    Piece::from_static(n.as_bytes())
                } else {
                    self.table
                        .get_relative_from_insert_count(idx_u64)
                        .ok_or(QpackError::EncoderStreamError)?
                        .name
                        .clone()
                };
                let Some(max_val_len) = max_entry_payload.checked_sub(name.len()) else {
                    return Err(QpackError::EncoderStreamError);
                };
                let value = match decode_qpack_string(
                    slice,
                    &mut pos,
                    7,
                    0x80,
                    max_val_len,
                    &mut self.huff_scratch,
                    &mut self.string_scratch,
                ) {
                    Ok(Some(v)) => v,
                    Ok(None) => break,
                    Err(_) => return Err(QpackError::EncoderStreamError),
                };
                self.table.insert(name, value)?;
                consumed += pos;
            } else if (b & 0xc0) == 0x40 {
                // Insert With Literal Name: 0 1 H NameLen(5) + Name + H ValueLen(7) + Value
                let Some(max_entry_payload) = self
                    .table
                    .capacity_bytes()
                    .checked_sub(QPACK_ENTRY_OVERHEAD)
                else {
                    return Err(QpackError::EncoderStreamError);
                };
                let mut pos = 0usize;
                let name = match decode_qpack_string(
                    slice,
                    &mut pos,
                    5,
                    0x20,
                    max_entry_payload,
                    &mut self.huff_scratch,
                    &mut self.string_scratch,
                ) {
                    Ok(Some(v)) => v,
                    Ok(None) => break,
                    Err(_) => return Err(QpackError::EncoderStreamError),
                };
                let Some(max_val_len) = max_entry_payload.checked_sub(name.len()) else {
                    return Err(QpackError::EncoderStreamError);
                };
                let value = match decode_qpack_string(
                    slice,
                    &mut pos,
                    7,
                    0x80,
                    max_val_len,
                    &mut self.huff_scratch,
                    &mut self.string_scratch,
                ) {
                    Ok(Some(v)) => v,
                    Ok(None) => break,
                    Err(_) => return Err(QpackError::EncoderStreamError),
                };
                self.table.insert(name, value)?;
                consumed += pos;
            } else if (b & 0xe0) == 0x20 {
                // Set Dynamic Table Capacity: 0 0 1 Capacity(5)
                let (cap_u64, pos) = match decode_prefix_int(slice, 5) {
                    Ok(v) => v,
                    Err(PrefixIntError::Truncated) => break,
                    Err(PrefixIntError::Overflow) => return Err(QpackError::EncoderStreamError),
                };
                let cap = usize::try_from(cap_u64).map_err(|_| QpackError::EncoderStreamError)?;
                self.table.set_capacity(cap)?;
                consumed += pos;
            } else {
                // Duplicate: 0 0 0 Index(5)
                let (rel, pos) = match decode_prefix_int(slice, 5) {
                    Ok(v) => v,
                    Err(PrefixIntError::Truncated) => break,
                    Err(PrefixIntError::Overflow) => return Err(QpackError::EncoderStreamError),
                };
                let entry = self
                    .table
                    .get_relative_from_insert_count(rel)
                    .ok_or(QpackError::EncoderStreamError)?
                    .clone();
                self.table.insert(entry.name, entry.value)?;
                consumed += pos;
            }
        }

        if consumed > 0 {
            self.encoder_stream_buf.drain(0..consumed);
        }
        Ok(())
    }

    /// Encodes a `StreamCancellation` (`01` + 6-bit prefix) instruction for `stream_id` into
    /// `decoder_stream_out`.
    #[inline]
    pub fn encode_stream_cancellation(stream_id: u64, decoder_stream_out: &mut Vec<u8>) {
        encode_prefix_int(0x40, 6, stream_id, decoder_stream_out);
    }

    /// Decodes a QPACK encoded field section for `stream_id` into `out`.
    ///
    /// If `Required Insert Count > self.insert_count()`:
    /// - returns `Err(QpackError::DecompressionFailed)` if `current_blocked_streams >= max_blocked_streams`;
    /// - otherwise returns `Ok(QpackDecodeStatus::Blocked { required_insert_count })` without
    ///   mutating `out` or `decoder_stream_out`.
    ///
    /// When decoding succeeds with `required_insert_count > 0`, appends a `SectionAcknowledgment`
    /// (`1` + 7-bit prefix `stream_id`) instruction to `decoder_stream_out`.
    pub fn decode_field_section(
        &mut self,
        stream_id: u64,
        block: &[u8],
        current_blocked_streams: usize,
        out: &mut Vec<QpackRawHeader>,
        decoder_stream_out: &mut Vec<u8>,
    ) -> Result<QpackDecodeStatus, QpackError> {
        let mut pos = 0usize;
        let (encoded_ric, used) =
            decode_prefix_int(block, 8).map_err(|_| QpackError::DecompressionFailed)?;
        pos += used;

        let req_insert_count = self.decode_required_insert_count(encoded_ric)?;

        let Some(&sign_byte) = block.get(pos) else {
            return Err(QpackError::DecompressionFailed);
        };
        let sign = (sign_byte & 0x80) != 0;
        let (delta_base, used) =
            decode_prefix_int(&block[pos..], 7).map_err(|_| QpackError::DecompressionFailed)?;
        pos += used;

        let base = if !sign {
            req_insert_count
                .checked_add(delta_base)
                .ok_or(QpackError::DecompressionFailed)?
        } else {
            if req_insert_count <= delta_base {
                return Err(QpackError::DecompressionFailed);
            }
            req_insert_count - delta_base - 1
        };

        if req_insert_count > self.table.insert_count() {
            if current_blocked_streams >= self.config.max_blocked_streams {
                return Err(QpackError::DecompressionFailed);
            }
            return Ok(QpackDecodeStatus::Blocked {
                required_insert_count: req_insert_count,
            });
        }

        let mut field_section_bytes = 0usize;
        let mut header_count = 0usize;

        while pos < block.len() {
            let b = block[pos];
            let (name, value, never_indexed) = if (b & 0x80) != 0 {
                // Indexed Field Line: 1 T Index(6)
                let is_static = (b & 0x40) != 0;
                let (idx, used) = decode_prefix_int(&block[pos..], 6)
                    .map_err(|_| QpackError::DecompressionFailed)?;
                pos += used;
                let (n, v) = if is_static {
                    let i = usize::try_from(idx).map_err(|_| QpackError::DecompressionFailed)?;
                    let (ns, vs) = static_table_get(i).ok_or(QpackError::DecompressionFailed)?;
                    (
                        Piece::from_static(ns.as_bytes()),
                        Piece::from_static(vs.as_bytes()),
                    )
                } else {
                    let abs = base
                        .checked_sub(1)
                        .and_then(|x| x.checked_sub(idx))
                        .ok_or(QpackError::DecompressionFailed)?;
                    if abs >= req_insert_count {
                        return Err(QpackError::DecompressionFailed);
                    }
                    let entry = self
                        .table
                        .get_absolute(abs)
                        .ok_or(QpackError::DecompressionFailed)?;
                    (entry.name.clone(), entry.value.clone())
                };
                (n, v, false)
            } else if (b & 0xc0) == 0x40 {
                // Literal Field Line With Name Reference: 0 1 N T NameIdx(4) + Value
                let never_indexed = (b & 0x20) != 0;
                let is_static = (b & 0x10) != 0;
                let (idx, used) = decode_prefix_int(&block[pos..], 4)
                    .map_err(|_| QpackError::DecompressionFailed)?;
                pos += used;
                let name = if is_static {
                    let i = usize::try_from(idx).map_err(|_| QpackError::DecompressionFailed)?;
                    let (ns, _) = static_table_get(i).ok_or(QpackError::DecompressionFailed)?;
                    Piece::from_static(ns.as_bytes())
                } else {
                    let abs = base
                        .checked_sub(1)
                        .and_then(|x| x.checked_sub(idx))
                        .ok_or(QpackError::DecompressionFailed)?;
                    if abs >= req_insert_count {
                        return Err(QpackError::DecompressionFailed);
                    }
                    self.table
                        .get_absolute(abs)
                        .ok_or(QpackError::DecompressionFailed)?
                        .name
                        .clone()
                };
                let value = decode_qpack_string(
                    block,
                    &mut pos,
                    7,
                    0x80,
                    self.config.max_field_section_size,
                    &mut self.huff_scratch,
                    &mut self.string_scratch,
                )?
                .ok_or(QpackError::DecompressionFailed)?;
                (name, value, never_indexed)
            } else if (b & 0xe0) == 0x20 {
                // Literal Field Line With Literal Name: 0 0 1 N H NameLen(3) + Name + Value
                let never_indexed = (b & 0x10) != 0;
                let name = decode_qpack_string(
                    block,
                    &mut pos,
                    3,
                    0x08,
                    self.config.max_field_section_size,
                    &mut self.huff_scratch,
                    &mut self.string_scratch,
                )?
                .ok_or(QpackError::DecompressionFailed)?;
                let value = decode_qpack_string(
                    block,
                    &mut pos,
                    7,
                    0x80,
                    self.config.max_field_section_size,
                    &mut self.huff_scratch,
                    &mut self.string_scratch,
                )?
                .ok_or(QpackError::DecompressionFailed)?;
                (name, value, never_indexed)
            } else if (b & 0xf0) == 0x10 {
                // Indexed Field Line With Post-Base Index: 0 0 0 1 Index(4)
                let (idx, used) = decode_prefix_int(&block[pos..], 4)
                    .map_err(|_| QpackError::DecompressionFailed)?;
                pos += used;
                let abs = base
                    .checked_add(idx)
                    .ok_or(QpackError::DecompressionFailed)?;
                if abs >= req_insert_count {
                    return Err(QpackError::DecompressionFailed);
                }
                let entry = self
                    .table
                    .get_absolute(abs)
                    .ok_or(QpackError::DecompressionFailed)?;
                (entry.name.clone(), entry.value.clone(), false)
            } else {
                // Literal Field Line With Post-Base Name Reference: 0 0 0 0 N NameIdx(3) + Value
                let never_indexed = (b & 0x08) != 0;
                let (idx, used) = decode_prefix_int(&block[pos..], 3)
                    .map_err(|_| QpackError::DecompressionFailed)?;
                pos += used;
                let abs = base
                    .checked_add(idx)
                    .ok_or(QpackError::DecompressionFailed)?;
                if abs >= req_insert_count {
                    return Err(QpackError::DecompressionFailed);
                }
                let name = self
                    .table
                    .get_absolute(abs)
                    .ok_or(QpackError::DecompressionFailed)?
                    .name
                    .clone();
                let value = decode_qpack_string(
                    block,
                    &mut pos,
                    7,
                    0x80,
                    self.config.max_field_section_size,
                    &mut self.huff_scratch,
                    &mut self.string_scratch,
                )?
                .ok_or(QpackError::DecompressionFailed)?;
                (name, value, never_indexed)
            };

            header_count += 1;
            if header_count > self.config.max_header_count {
                return Err(QpackError::FieldSectionTooLarge);
            }
            field_section_bytes = field_section_bytes
                .saturating_add(name.len())
                .saturating_add(value.len())
                .saturating_add(QPACK_ENTRY_OVERHEAD);
            if field_section_bytes > self.config.max_field_section_size {
                return Err(QpackError::FieldSectionTooLarge);
            }
            out.push(QpackRawHeader {
                name,
                value,
                never_indexed,
            });
        }

        if req_insert_count > 0 {
            self.known_received_count = self.known_received_count.max(req_insert_count);
            // Section Acknowledgment: 1 + 7-bit stream_id.
            encode_prefix_int(0x80, 7, stream_id, decoder_stream_out);
        }
        Ok(QpackDecodeStatus::Decoded {
            required_insert_count: req_insert_count,
        })
    }

    fn decode_required_insert_count(&self, encoded: u64) -> Result<u64, QpackError> {
        if encoded == 0 {
            return Ok(0);
        }
        let max_entries = self.table.max_entries();
        if max_entries == 0 {
            return Err(QpackError::DecompressionFailed);
        }
        let full_range = max_entries
            .checked_mul(2)
            .ok_or(QpackError::DecompressionFailed)?;
        if encoded > full_range {
            return Err(QpackError::DecompressionFailed);
        }
        let max_value = self
            .table
            .insert_count()
            .checked_add(max_entries)
            .ok_or(QpackError::DecompressionFailed)?;
        let max_wrapped = (max_value / full_range) * full_range;
        let mut req = max_wrapped + encoded - 1;
        if req > max_value {
            if req <= full_range {
                return Err(QpackError::DecompressionFailed);
            }
            req -= full_range;
        }
        if req == 0 {
            return Err(QpackError::DecompressionFailed);
        }
        Ok(req)
    }
}

#[allow(clippy::too_many_arguments)]
fn decode_qpack_string(
    block: &[u8],
    pos: &mut usize,
    prefix_bits: u8,
    huff_bit_mask: u8,
    max_len: usize,
    huff_scratch: &mut Vec<u8>,
    string_scratch: &mut BytesMut,
) -> Result<Option<Piece>, QpackError> {
    let Some(&first) = block.get(*pos) else {
        return Ok(None);
    };
    let is_huffman = (first & huff_bit_mask) != 0;
    let (len_u64, used) = match decode_prefix_int(&block[*pos..], prefix_bits) {
        Ok(v) => v,
        Err(PrefixIntError::Truncated) => return Ok(None),
        Err(PrefixIntError::Overflow) => return Err(QpackError::DecompressionFailed),
    };
    let len = usize::try_from(len_u64).map_err(|_| QpackError::DecompressionFailed)?;
    // Reject oversized length prefixes BEFORE waiting for the remaining wire bytes so a peer
    // cannot force unbounded buffering on the QPACK encoder stream.
    let max_wire_len = if !is_huffman {
        max_len
    } else if max_len == 0 {
        0
    } else {
        max_len.saturating_mul(4)
    };
    if len > max_wire_len {
        return Err(QpackError::FieldSectionTooLarge);
    }
    let start = *pos + used;
    let end = start
        .checked_add(len)
        .ok_or(QpackError::DecompressionFailed)?;
    if end > block.len() {
        return Ok(None);
    }
    *pos = end;
    let slice = &block[start..end];
    if !is_huffman {
        if slice.len() > max_len {
            return Err(QpackError::FieldSectionTooLarge);
        }
        return Ok(Some(carve_bytes(string_scratch, slice)));
    }
    huff_scratch.clear();
    huffman_decode(slice, huff_scratch, max_len).map_err(|e| match e {
        HuffmanError::InvalidEncoding => QpackError::DecompressionFailed,
        HuffmanError::OutputTooLarge => QpackError::FieldSectionTooLarge,
    })?;
    Ok(Some(carve_bytes(string_scratch, huff_scratch)))
}

#[derive(Clone, Debug)]
struct StreamSectionRefs {
    required_insert_count: u64,
    referenced_entries: Vec<u64>,
}

/// Stateful RFC 9204 QPACK encoder.
///
/// Defaults to static-only zero-HOL mode (`max_table_capacity = 0`). When configured with
/// `peer_max_table_capacity > 0` (capped by local `max_table_capacity`), inserts non-sensitive
/// headers into the dynamic table, tracks unacknowledged per-stream references (never evicting
/// referenced entries), and respects `peer_max_blocked_streams`.
#[derive(Debug)]
pub struct QpackEncoder {
    local_max_table_capacity: usize,
    peer_max_table_capacity: usize,
    peer_max_blocked_streams: usize,
    table: QpackDynamicTable,
    known_received_count: u64,
    stream_refs: HashMap<u64, VecDeque<StreamSectionRefs>>,
    decoder_stream_buf: Vec<u8>,
    scratch: Vec<u8>,
    lines_scratch: Vec<u8>,
    out_scratch: BytesMut,
    use_huffman: bool,
}

impl QpackEncoder {
    /// Creates a new QPACK encoder capped at `local_max_table_capacity`.
    pub fn new(local_max_table_capacity: usize) -> Self {
        Self {
            local_max_table_capacity,
            peer_max_table_capacity: 0,
            peer_max_blocked_streams: 0,
            table: QpackDynamicTable::new(local_max_table_capacity),
            known_received_count: 0,
            stream_refs: HashMap::new(),
            decoder_stream_buf: Vec::new(),
            scratch: Vec::with_capacity(512),
            lines_scratch: Vec::with_capacity(256),
            out_scratch: BytesMut::with_capacity(QPACK_SCRATCH_CHUNK_SIZE),
            use_huffman: true,
        }
    }

    /// Enables or disables Huffman string encoding (enabled by default).
    #[inline]
    pub fn set_huffman(&mut self, enabled: bool) {
        self.use_huffman = enabled;
    }

    /// Configures peer `SETTINGS_QPACK_MAX_TABLE_CAPACITY` and `SETTINGS_QPACK_BLOCKED_STREAMS`.
    ///
    /// Retains the unclamped `peer_capacity` for RFC 9204 section 4.5.1.1 `Encoded Required Insert
    /// Count` computation, clamps active table capacity to `local_max_table_capacity`, and emits
    /// `SetDynamicTableCapacity` into `encoder_stream_out` when active capacity changes.
    pub fn set_peer_settings(
        &mut self,
        peer_capacity: usize,
        peer_blocked_streams: usize,
        encoder_stream_out: &mut Vec<u8>,
    ) {
        self.peer_max_table_capacity = peer_capacity;
        self.peer_max_blocked_streams = peer_blocked_streams;
        let target = peer_capacity.min(self.local_max_table_capacity);
        if target == self.table.capacity_bytes() {
            return;
        }
        if target < self.table.capacity_bytes() && !self.table.can_evict_for_capacity(target) {
            return;
        }
        let _ = self.table.set_capacity(target);
        encode_prefix_int(0x20, 5, target as u64, encoder_stream_out);
    }

    /// Configures active dynamic table capacity from the peer's `SETTINGS_QPACK_MAX_TABLE_CAPACITY`
    /// while preserving the current `peer_max_blocked_streams` budget.
    pub fn set_peer_table_capacity(
        &mut self,
        peer_capacity: usize,
        encoder_stream_out: &mut Vec<u8>,
    ) {
        self.set_peer_settings(
            peer_capacity,
            self.peer_max_blocked_streams,
            encoder_stream_out,
        );
    }

    /// Returns the total dynamic entries inserted by this encoder.
    #[inline]
    pub fn insert_count(&self) -> u64 {
        self.table.insert_count()
    }

    /// Returns the peer's acknowledged insert count (`Known Received Count`).
    #[inline]
    pub fn known_received_count(&self) -> u64 {
        self.known_received_count
    }

    /// Processes incremental bytes received on the peer's QPACK decoder unidirectional stream
    /// (`0x03`).
    pub fn feed_decoder_stream(&mut self, bytes: &[u8]) -> Result<(), QpackError> {
        if bytes.is_empty() {
            return Ok(());
        }
        self.decoder_stream_buf.extend_from_slice(bytes);
        let mut consumed = 0usize;

        while consumed < self.decoder_stream_buf.len() {
            let slice = &self.decoder_stream_buf[consumed..];
            let b = slice[0];
            if (b & 0x80) != 0 {
                // Section Acknowledgment: 1 StreamId(7)
                let (sid, pos) = match decode_prefix_int(slice, 7) {
                    Ok(v) => v,
                    Err(PrefixIntError::Truncated) => break,
                    Err(PrefixIntError::Overflow) => {
                        self.decoder_stream_buf.clear();
                        return Err(QpackError::DecoderStreamError);
                    }
                };
                let Some(queue) = self.stream_refs.get_mut(&sid) else {
                    self.decoder_stream_buf.clear();
                    return Err(QpackError::DecoderStreamError);
                };
                let Some(section) = queue.pop_front() else {
                    self.decoder_stream_buf.clear();
                    return Err(QpackError::DecoderStreamError);
                };
                if queue.is_empty() {
                    self.stream_refs.remove(&sid);
                }
                self.known_received_count =
                    self.known_received_count.max(section.required_insert_count);
                for abs_idx in section.referenced_entries {
                    self.table.dec_ref(abs_idx);
                }
                consumed += pos;
            } else if (b & 0xc0) == 0x40 {
                // Stream Cancellation: 0 1 StreamId(6)
                let (sid, pos) = match decode_prefix_int(slice, 6) {
                    Ok(v) => v,
                    Err(PrefixIntError::Truncated) => break,
                    Err(PrefixIntError::Overflow) => {
                        self.decoder_stream_buf.clear();
                        return Err(QpackError::DecoderStreamError);
                    }
                };
                if let Some(queue) = self.stream_refs.remove(&sid) {
                    for section in queue {
                        for abs_idx in section.referenced_entries {
                            self.table.dec_ref(abs_idx);
                        }
                    }
                }
                consumed += pos;
            } else {
                // Insert Count Increment: 0 0 Increment(6)
                let (inc, pos) = match decode_prefix_int(slice, 6) {
                    Ok(v) => v,
                    Err(PrefixIntError::Truncated) => break,
                    Err(PrefixIntError::Overflow) => {
                        self.decoder_stream_buf.clear();
                        return Err(QpackError::DecoderStreamError);
                    }
                };
                if inc == 0 {
                    self.decoder_stream_buf.clear();
                    return Err(QpackError::DecoderStreamError);
                }
                let next = self
                    .known_received_count
                    .checked_add(inc)
                    .ok_or(QpackError::DecoderStreamError)?;
                if next > self.table.insert_count() {
                    self.decoder_stream_buf.clear();
                    return Err(QpackError::DecoderStreamError);
                }
                self.known_received_count = next;
                consumed += pos;
            }
        }

        if consumed > 0 {
            self.decoder_stream_buf.drain(0..consumed);
        }
        if self.decoder_stream_buf.len() > 16 {
            self.decoder_stream_buf.clear();
            return Err(QpackError::DecoderStreamError);
        }
        Ok(())
    }

    /// Encodes a [`RequestHead`] for `stream_id` into a QPACK field section [`Piece`], optionally
    /// emitting dynamic table insertion instructions into `encoder_stream_out`.
    pub fn encode_request(
        &mut self,
        stream_id: u64,
        head: &RequestHead,
        encoder_stream_out: &mut Vec<u8>,
    ) -> Piece {
        const INLINE_CAP: usize = 32;
        let max_fields = head.headers.len() + 4;
        if max_fields <= INLINE_CAP {
            let mut stack: [(&[u8], &[u8], bool); INLINE_CAP] = [(b"", b"", false); INLINE_CAP];
            let mut len = 0usize;
            stack[len] = (b":method", head.method.as_str().as_bytes(), false);
            len += 1;
            if head.method.as_str() != "CONNECT" {
                let scheme = head.scheme.unwrap_or(Scheme::Https).as_str().as_bytes();
                stack[len] = (b":scheme", scheme, false);
                len += 1;
                let path = if head.target.is_empty() {
                    b"/".as_slice()
                } else {
                    head.target.as_slice()
                };
                stack[len] = (b":path", path, false);
                len += 1;
            }
            if let Some(auth) = &head.authority {
                stack[len] = (b":authority", auth.as_str().as_bytes(), false);
                len += 1;
            }
            for field in head.headers.iter() {
                let sensitive = field.value.is_sensitive()
                    || matches!(field.name, HeaderName::Known(k) if k.is_sensitive_by_default());
                stack[len] = (field.name.as_bytes(), field.value.as_bytes(), sensitive);
                len += 1;
            }
            return self.encode_raw_impl(stream_id, &stack[..len], encoder_stream_out);
        }

        let mut fields: Vec<(&[u8], &[u8], bool)> = Vec::with_capacity(max_fields);
        fields.push((b":method", head.method.as_str().as_bytes(), false));
        if head.method.as_str() != "CONNECT" {
            let scheme = head.scheme.unwrap_or(Scheme::Https).as_str().as_bytes();
            fields.push((b":scheme", scheme, false));
            let path = if head.target.is_empty() {
                b"/".as_slice()
            } else {
                head.target.as_slice()
            };
            fields.push((b":path", path, false));
        }
        if let Some(auth) = &head.authority {
            fields.push((b":authority", auth.as_str().as_bytes(), false));
        }
        for field in head.headers.iter() {
            let sensitive = field.value.is_sensitive()
                || matches!(field.name, HeaderName::Known(k) if k.is_sensitive_by_default());
            fields.push((field.name.as_bytes(), field.value.as_bytes(), sensitive));
        }
        self.encode_raw_impl(stream_id, &fields, encoder_stream_out)
    }

    /// Encodes a [`ResponseHead`] for `stream_id` into a QPACK field section [`Piece`].
    pub fn encode_response(
        &mut self,
        stream_id: u64,
        head: &ResponseHead,
        encoder_stream_out: &mut Vec<u8>,
    ) -> Piece {
        const INLINE_CAP: usize = 32;
        let status_buf = [
            b'0' + ((head.status / 100) % 10) as u8,
            b'0' + ((head.status / 10) % 10) as u8,
            b'0' + (head.status % 10) as u8,
        ];
        let max_fields = head.headers.len() + 1;
        if max_fields <= INLINE_CAP {
            let mut stack: [(&[u8], &[u8], bool); INLINE_CAP] = [(b"", b"", false); INLINE_CAP];
            stack[0] = (b":status", &status_buf, false);
            let mut len = 1usize;
            for field in head.headers.iter() {
                let sensitive = field.value.is_sensitive()
                    || matches!(field.name, HeaderName::Known(k) if k.is_sensitive_by_default());
                stack[len] = (field.name.as_bytes(), field.value.as_bytes(), sensitive);
                len += 1;
            }
            return self.encode_raw_impl(stream_id, &stack[..len], encoder_stream_out);
        }
        let mut fields: Vec<(&[u8], &[u8], bool)> = Vec::with_capacity(max_fields);
        fields.push((b":status", &status_buf, false));
        for field in head.headers.iter() {
            let sensitive = field.value.is_sensitive()
                || matches!(field.name, HeaderName::Known(k) if k.is_sensitive_by_default());
            fields.push((field.name.as_bytes(), field.value.as_bytes(), sensitive));
        }
        self.encode_raw_impl(stream_id, &fields, encoder_stream_out)
    }

    /// Encodes trailer [`HeaderList`] fields (no pseudo-headers) for `stream_id` into a QPACK field
    /// section.
    pub fn encode_trailers(
        &mut self,
        stream_id: u64,
        trailers: &HeaderList,
        encoder_stream_out: &mut Vec<u8>,
    ) -> Piece {
        const INLINE_CAP: usize = 32;
        if trailers.len() <= INLINE_CAP {
            let mut stack: [(&[u8], &[u8], bool); INLINE_CAP] = [(b"", b"", false); INLINE_CAP];
            let mut len = 0usize;
            for field in trailers.iter() {
                let sensitive = field.value.is_sensitive()
                    || matches!(field.name, HeaderName::Known(k) if k.is_sensitive_by_default());
                stack[len] = (field.name.as_bytes(), field.value.as_bytes(), sensitive);
                len += 1;
            }
            return self.encode_raw_impl(stream_id, &stack[..len], encoder_stream_out);
        }
        let mut fields: Vec<(&[u8], &[u8], bool)> = Vec::with_capacity(trailers.len());
        for field in trailers.iter() {
            let sensitive = field.value.is_sensitive()
                || matches!(field.name, HeaderName::Known(k) if k.is_sensitive_by_default());
            fields.push((field.name.as_bytes(), field.value.as_bytes(), sensitive));
        }
        self.encode_raw_impl(stream_id, &fields, encoder_stream_out)
    }

    /// Encodes an arbitrary sequence of `(name, value, sensitive)` pairs for `stream_id` into a
    /// QPACK field section [`Piece`].
    pub fn encode_raw<'a>(
        &mut self,
        stream_id: u64,
        fields: impl IntoIterator<Item = (&'a [u8], &'a [u8], bool)>,
        encoder_stream_out: &mut Vec<u8>,
    ) -> Piece {
        let items: Vec<(&[u8], &[u8], bool)> = fields.into_iter().collect();
        self.encode_raw_impl(stream_id, &items, encoder_stream_out)
    }

    fn encode_raw_impl(
        &mut self,
        stream_id: u64,
        items: &[(&[u8], &[u8], bool)],
        encoder_stream_out: &mut Vec<u8>,
    ) -> Piece {
        let peer_max_entries = (self.peer_max_table_capacity / QPACK_ENTRY_OVERHEAD) as u64;
        let dynamic_enabled =
            self.table.capacity_bytes() >= QPACK_ENTRY_OVERHEAD && peer_max_entries > 0;

        // Phase 1: insert non-sensitive cacheable fields into dynamic table without evicting any
        // entry currently referenced by an unacknowledged stream (RFC 9204 s2.1.1).
        if dynamic_enabled {
            for &(name, value, caller_sensitive) in items {
                let sensitive = caller_sensitive || is_sensitive_header_name(name);
                if sensitive {
                    continue;
                }
                if matches!(lookup_static(name, value), Some((_, true))) {
                    continue;
                }
                if self
                    .table
                    .find_exact_below(name, value, self.table.insert_count())
                    .is_some()
                {
                    continue;
                }
                let entry_size = name.len() + value.len() + QPACK_ENTRY_OVERHEAD;
                if self
                    .table
                    .can_insert_without_evicting_referenced(entry_size)
                {
                    let static_hit = lookup_static(name, value);
                    if let Some((sidx, _)) = static_hit {
                        // Insert With Name Reference (static: 1 1 NameIdx(6))
                        encode_prefix_int(0xc0, 6, sidx as u64, encoder_stream_out);
                        self.encode_string_with_mask(value, 0x00, 7, 0x80, encoder_stream_out);
                    } else {
                        // Insert With Literal Name (0 1 H NameLen(5))
                        self.encode_string_with_mask(name, 0x40, 5, 0x20, encoder_stream_out);
                        self.encode_string_with_mask(value, 0x00, 7, 0x80, encoder_stream_out);
                    }
                    let _ = self
                        .table
                        .insert(Piece::from(name.to_vec()), Piece::from(value.to_vec()));
                }
            }
        }

        // Determine whether this stream is allowed to reference entries above `known_received_count`
        // (potentially blocking at the peer decoder) without exceeding `peer_max_blocked_streams`
        // (RFC 9204 s2.1.2).
        let mut blocked_stream_count = 0usize;
        let mut this_stream_already_blocked = false;
        for (&sid, sections) in &self.stream_refs {
            let is_blocked = sections
                .iter()
                .any(|sec| sec.required_insert_count > self.known_received_count);
            if is_blocked {
                blocked_stream_count += 1;
                if sid == stream_id {
                    this_stream_already_blocked = true;
                }
            }
        }
        let allow_blocking =
            this_stream_already_blocked || blocked_stream_count < self.peer_max_blocked_streams;

        // Phase 2: encode field lines using `base = self.table.insert_count()`.
        let base = self.table.insert_count();
        let max_ref_abs_exclusive = if allow_blocking {
            base
        } else {
            self.known_received_count.min(base)
        };
        let mut required_insert_count: u64 = 0;
        let mut referenced_entries: Vec<u64> = Vec::new();
        let mut lines = std::mem::take(&mut self.lines_scratch);
        lines.clear();

        for &(name, value, caller_sensitive) in items {
            let sensitive = caller_sensitive || is_sensitive_header_name(name);
            let static_hit = lookup_static(name, value);

            if sensitive {
                // Sensitive headers ALWAYS use Never-Indexed (N = 1).
                if let Some((sidx, _)) = static_hit {
                    // Literal Field Line With Name Reference: 0 1 N=1 T=1 NameIdx(4) -> 0x70
                    encode_prefix_int(0x70, 4, sidx as u64, &mut lines);
                } else {
                    // Literal Field Line With Literal Name: 0 0 1 N=1 H NameLen(3) -> 0x30
                    self.encode_string_with_mask(name, 0x30, 3, 0x08, &mut lines);
                }
                self.encode_string_with_mask(value, 0x00, 7, 0x80, &mut lines);
                continue;
            }

            if let Some((sidx, true)) = static_hit {
                // Indexed Field Line (static: 1 1 Index(6) -> 0xc0)
                encode_prefix_int(0xc0, 6, sidx as u64, &mut lines);
                continue;
            }

            if dynamic_enabled
                && let Some(abs_idx) =
                    self.table
                        .find_exact_below(name, value, max_ref_abs_exclusive)
            {
                let rel = base - 1 - abs_idx;
                required_insert_count = required_insert_count.max(abs_idx + 1);
                referenced_entries.push(abs_idx);
                // Indexed Field Line (dynamic: 1 0 Index(6) -> 0x80)
                encode_prefix_int(0x80, 6, rel, &mut lines);
                continue;
            }

            if let Some((sidx, _)) = static_hit {
                // Literal Field Line With Name Reference (N=0, T=1 -> 0x50)
                encode_prefix_int(0x50, 4, sidx as u64, &mut lines);
                self.encode_string_with_mask(value, 0x00, 7, 0x80, &mut lines);
            } else {
                // Literal Field Line With Literal Name (N=0 -> 0x20)
                self.encode_string_with_mask(name, 0x20, 3, 0x08, &mut lines);
                self.encode_string_with_mask(value, 0x00, 7, 0x80, &mut lines);
            }
        }

        // Phase 3: track unacknowledged per-stream dynamic references and write Field Section
        // Prefix using the peer's unclamped `SETTINGS_QPACK_MAX_TABLE_CAPACITY` (RFC 9204 s4.5.1.1).
        self.scratch.clear();
        if required_insert_count == 0 {
            self.scratch.push(0x00);
            self.scratch.push(0x00);
        } else {
            for &abs_idx in &referenced_entries {
                self.table.inc_ref(abs_idx);
            }
            self.stream_refs
                .entry(stream_id)
                .or_default()
                .push_back(StreamSectionRefs {
                    required_insert_count,
                    referenced_entries,
                });
            let encoded_ric = (required_insert_count % (2 * peer_max_entries)) + 1;
            encode_prefix_int(0x00, 8, encoded_ric, &mut self.scratch);
            // base >= required_insert_count => Sign = 0, DeltaBase = base - required_insert_count.
            let delta_base = base - required_insert_count;
            encode_prefix_int(0x00, 7, delta_base, &mut self.scratch);
        }
        self.scratch.extend_from_slice(&lines);
        self.lines_scratch = lines;

        carve_bytes(&mut self.out_scratch, &self.scratch)
    }

    fn encode_string_with_mask(
        &self,
        bytes: &[u8],
        base_mask: u8,
        prefix_bits: u8,
        huff_mask: u8,
        dst: &mut Vec<u8>,
    ) {
        let use_huff = self.use_huffman && huffman_encoded_len(bytes) < bytes.len();
        if use_huff {
            let hlen = huffman_encoded_len(bytes);
            encode_prefix_int(base_mask | huff_mask, prefix_bits, hlen as u64, dst);
            huffman_encode(bytes, dst);
        } else {
            encode_prefix_int(base_mask, prefix_bits, bytes.len() as u64, dst);
            dst.extend_from_slice(bytes);
        }
    }
}

// ============================================================================
// RFC 9114 Section 4.3 HTTP/3 Header & Pseudo-Header Validation
// ============================================================================

/// Validated HTTP/3 request head plus optional parsed `content-length`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedH3RequestHead {
    pub head: RequestHead,
    pub content_length: Option<u64>,
}

/// Validated HTTP/3 response head plus optional parsed `content-length`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedH3ResponseHead {
    pub head: ResponseHead,
    pub content_length: Option<u64>,
}

/// RFC 9114 section 4.3 header validation error (maps to `H3_MESSAGE_ERROR`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H3HeaderValidationError {
    InvalidHeaderName,
    UppercaseHeaderName,
    InvalidHeaderValue,
    PseudoHeaderAfterRegular,
    UnknownPseudoHeader,
    DuplicatePseudoHeader,
    MissingPseudoHeader,
    InvalidMethod,
    InvalidScheme,
    InvalidPath,
    InvalidAuthority,
    InvalidStatus,
    SwitchingProtocolsForbidden,
    ConnectionSpecificHeader,
    InvalidContentLength,
    ForbiddenTrailerHeader,
}

impl H3HeaderValidationError {
    /// Returns the RFC 9114 wire error code (`H3_MESSAGE_ERROR`).
    #[inline]
    pub const fn h3_error_code(self) -> H3ErrorCode {
        H3ErrorCode::MessageError
    }
}

impl fmt::Display for H3HeaderValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for H3HeaderValidationError {}

fn validate_raw_value(value: &[u8]) -> Result<(), H3HeaderValidationError> {
    if let (Some(&first), Some(&last)) = (value.first(), value.last())
        && (first == b' ' || first == b'\t' || last == b' ' || last == b'\t')
    {
        return Err(H3HeaderValidationError::InvalidHeaderValue);
    }
    if !value.iter().all(|&b| is_valid_header_value_byte(b)) {
        return Err(H3HeaderValidationError::InvalidHeaderValue);
    }
    Ok(())
}

fn validate_regular_name(name: &Piece) -> Result<HeaderName, H3HeaderValidationError> {
    let bytes = name.as_slice();
    if bytes.is_empty() {
        return Err(H3HeaderValidationError::InvalidHeaderName);
    }
    for &b in bytes {
        if b.is_ascii_uppercase() {
            return Err(H3HeaderValidationError::UppercaseHeaderName);
        }
        if !is_tchar(b) {
            return Err(H3HeaderValidationError::InvalidHeaderName);
        }
    }
    if let Some(known) = KnownHeader::from_lowercase_bytes(bytes) {
        return Ok(HeaderName::Known(known));
    }
    HeaderName::from_piece(name.clone()).map_err(|_| H3HeaderValidationError::InvalidHeaderName)
}

fn check_connection_specific(
    name: &HeaderName,
    value: &[u8],
    allow_te_trailers: bool,
) -> Result<(), H3HeaderValidationError> {
    let HeaderName::Known(known) = name else {
        return Ok(());
    };
    match known {
        KnownHeader::Connection
        | KnownHeader::KeepAlive
        | KnownHeader::ProxyConnection
        | KnownHeader::TransferEncoding
        | KnownHeader::Upgrade => Err(H3HeaderValidationError::ConnectionSpecificHeader),
        KnownHeader::Te => {
            if allow_te_trailers && value == b"trailers" {
                Ok(())
            } else {
                Err(H3HeaderValidationError::ConnectionSpecificHeader)
            }
        }
        _ => Ok(()),
    }
}

fn record_content_length(
    slot: &mut Option<u64>,
    value: &[u8],
) -> Result<(), H3HeaderValidationError> {
    if value.is_empty() || !value.iter().all(u8::is_ascii_digit) {
        return Err(H3HeaderValidationError::InvalidContentLength);
    }
    let s =
        std::str::from_utf8(value).map_err(|_| H3HeaderValidationError::InvalidContentLength)?;
    let parsed = s
        .parse::<u64>()
        .map_err(|_| H3HeaderValidationError::InvalidContentLength)?;
    match *slot {
        None => {
            *slot = Some(parsed);
            Ok(())
        }
        Some(prev) if prev == parsed => Ok(()),
        Some(_) => Err(H3HeaderValidationError::InvalidContentLength),
    }
}

/// Validates decoded HTTP/3 request headers per RFC 9114 section 4.3.1.
pub fn validate_request_headers(
    raw: &[QpackRawHeader],
) -> Result<ValidatedH3RequestHead, H3HeaderValidationError> {
    let mut seen_regular = false;
    let mut method_raw: Option<Piece> = None;
    let mut scheme_raw: Option<Piece> = None;
    let mut authority_raw: Option<Piece> = None;
    let mut path_raw: Option<Piece> = None;
    let mut headers = HeaderList::with_capacity(raw.len());
    let mut content_length: Option<u64> = None;
    let mut host_header: Option<Authority> = None;

    for field in raw {
        let name_bytes = field.name.as_slice();
        if name_bytes.is_empty() {
            return Err(H3HeaderValidationError::InvalidHeaderName);
        }
        if name_bytes.iter().any(u8::is_ascii_uppercase) {
            return Err(H3HeaderValidationError::UppercaseHeaderName);
        }
        validate_raw_value(field.value.as_slice())?;

        if name_bytes[0] == b':' {
            if seen_regular {
                return Err(H3HeaderValidationError::PseudoHeaderAfterRegular);
            }
            match name_bytes {
                b":method" => {
                    if method_raw.is_some() {
                        return Err(H3HeaderValidationError::DuplicatePseudoHeader);
                    }
                    method_raw = Some(field.value.clone());
                }
                b":scheme" => {
                    if scheme_raw.is_some() {
                        return Err(H3HeaderValidationError::DuplicatePseudoHeader);
                    }
                    scheme_raw = Some(field.value.clone());
                }
                b":authority" => {
                    if authority_raw.is_some() {
                        return Err(H3HeaderValidationError::DuplicatePseudoHeader);
                    }
                    authority_raw = Some(field.value.clone());
                }
                b":path" => {
                    if path_raw.is_some() {
                        return Err(H3HeaderValidationError::DuplicatePseudoHeader);
                    }
                    path_raw = Some(field.value.clone());
                }
                _ => return Err(H3HeaderValidationError::UnknownPseudoHeader),
            }
            continue;
        }

        seen_regular = true;
        let name = validate_regular_name(&field.name)?;
        check_connection_specific(&name, field.value.as_slice(), true)?;
        if name == HeaderName::Known(KnownHeader::ContentLength) {
            record_content_length(&mut content_length, field.value.as_slice())?;
        } else if name == HeaderName::Known(KnownHeader::Host) {
            if host_header.is_some() {
                return Err(H3HeaderValidationError::InvalidAuthority);
            }
            let parsed_host = Authority::parse(field.value.clone())
                .map_err(|_| H3HeaderValidationError::InvalidAuthority)?;
            host_header = Some(parsed_host);
        }
        let mut hv = HeaderValue::from_piece(field.value.clone())
            .map_err(|_| H3HeaderValidationError::InvalidHeaderValue)?;
        if field.never_indexed
            || matches!(name, HeaderName::Known(k) if k.is_sensitive_by_default())
        {
            hv.set_sensitive(true);
        }
        headers.push_field(HeaderField { name, value: hv });
    }

    let method_piece = method_raw.ok_or(H3HeaderValidationError::MissingPseudoHeader)?;
    let method_bytes = method_piece.as_slice();
    if method_bytes.is_empty() || !method_bytes.iter().all(|&b| is_tchar(b)) {
        return Err(H3HeaderValidationError::InvalidMethod);
    }
    let method_str =
        std::str::from_utf8(method_bytes).map_err(|_| H3HeaderValidationError::InvalidMethod)?;
    let method = Method::from_token(method_str);

    let has_pseudo_authority = authority_raw.is_some();
    let authority = match authority_raw {
        Some(raw_auth) => {
            let parsed = Authority::parse(raw_auth)
                .map_err(|_| H3HeaderValidationError::InvalidAuthority)?;
            if let Some(ref host) = host_header
                && !parsed.as_str().eq_ignore_ascii_case(host.as_str())
            {
                return Err(H3HeaderValidationError::InvalidAuthority);
            }
            Some(parsed)
        }
        None => host_header,
    };

    let (scheme, target) = if method.as_str() == "CONNECT" {
        if scheme_raw.is_some() || path_raw.is_some() {
            return Err(H3HeaderValidationError::InvalidPath);
        }
        if !has_pseudo_authority {
            return Err(H3HeaderValidationError::MissingPseudoHeader);
        }
        let auth = authority
            .as_ref()
            .ok_or(H3HeaderValidationError::MissingPseudoHeader)?;
        if auth.port().is_none() {
            return Err(H3HeaderValidationError::InvalidAuthority);
        }
        (None, Piece::default())
    } else {
        let scheme_piece = scheme_raw.ok_or(H3HeaderValidationError::MissingPseudoHeader)?;
        let scheme = Scheme::from_bytes_ignore_ascii_case(scheme_piece.as_slice())
            .ok_or(H3HeaderValidationError::InvalidScheme)?;
        let path_piece = path_raw.ok_or(H3HeaderValidationError::MissingPseudoHeader)?;
        let path_bytes = path_piece.as_slice();
        if path_bytes.is_empty()
            || !path_bytes
                .iter()
                .all(|&b| (0x21..=0x7e).contains(&b) && b != b'#')
        {
            return Err(H3HeaderValidationError::InvalidPath);
        }
        if path_bytes == b"*" {
            if method.as_str() != "OPTIONS" {
                return Err(H3HeaderValidationError::InvalidPath);
            }
        } else if path_bytes[0] != b'/' {
            return Err(H3HeaderValidationError::InvalidPath);
        }
        (Some(scheme), path_piece)
    };

    let mut head = RequestHead::new(method, target).with_version(Version::Http3);
    head.scheme = scheme;
    head.authority = authority;
    head.headers = headers;
    Ok(ValidatedH3RequestHead {
        head,
        content_length,
    })
}

/// Validates decoded HTTP/3 response headers per RFC 9114 section 4.3.2.
pub fn validate_response_headers(
    raw: &[QpackRawHeader],
) -> Result<ValidatedH3ResponseHead, H3HeaderValidationError> {
    let mut seen_regular = false;
    let mut status_raw: Option<Piece> = None;
    let mut headers = HeaderList::with_capacity(raw.len());
    let mut content_length: Option<u64> = None;

    for field in raw {
        let name_bytes = field.name.as_slice();
        if name_bytes.is_empty() {
            return Err(H3HeaderValidationError::InvalidHeaderName);
        }
        if name_bytes.iter().any(u8::is_ascii_uppercase) {
            return Err(H3HeaderValidationError::UppercaseHeaderName);
        }
        validate_raw_value(field.value.as_slice())?;

        if name_bytes[0] == b':' {
            if seen_regular {
                return Err(H3HeaderValidationError::PseudoHeaderAfterRegular);
            }
            if name_bytes != b":status" {
                return Err(H3HeaderValidationError::UnknownPseudoHeader);
            }
            if status_raw.is_some() {
                return Err(H3HeaderValidationError::DuplicatePseudoHeader);
            }
            status_raw = Some(field.value.clone());
            continue;
        }

        seen_regular = true;
        let name = validate_regular_name(&field.name)?;
        check_connection_specific(&name, field.value.as_slice(), false)?;
        if name == HeaderName::Known(KnownHeader::ContentLength) {
            record_content_length(&mut content_length, field.value.as_slice())?;
        }
        let mut hv = HeaderValue::from_piece(field.value.clone())
            .map_err(|_| H3HeaderValidationError::InvalidHeaderValue)?;
        if field.never_indexed
            || matches!(name, HeaderName::Known(k) if k.is_sensitive_by_default())
        {
            hv.set_sensitive(true);
        }
        headers.push_field(HeaderField { name, value: hv });
    }

    let status_piece = status_raw.ok_or(H3HeaderValidationError::MissingPseudoHeader)?;
    let sb = status_piece.as_slice();
    if sb.len() != 3 || !sb.iter().all(u8::is_ascii_digit) {
        return Err(H3HeaderValidationError::InvalidStatus);
    }
    let status =
        u16::from(sb[0] - b'0') * 100 + u16::from(sb[1] - b'0') * 10 + u16::from(sb[2] - b'0');
    if !(100..=599).contains(&status) {
        return Err(H3HeaderValidationError::InvalidStatus);
    }
    if status == 101 {
        return Err(H3HeaderValidationError::SwitchingProtocolsForbidden);
    }

    let mut head = ResponseHead::new(status).with_version(Version::Http3);
    head.headers = headers;
    Ok(ValidatedH3ResponseHead {
        head,
        content_length,
    })
}

/// Validates decoded HTTP/3 trailer fields per RFC 9114 section 4.3 and RFC 9110 section 6.5.1.
pub fn validate_trailers(raw: &[QpackRawHeader]) -> Result<HeaderList, H3HeaderValidationError> {
    let mut trailers = HeaderList::with_capacity(raw.len());
    for field in raw {
        let name_bytes = field.name.as_slice();
        if name_bytes.is_empty() {
            return Err(H3HeaderValidationError::InvalidHeaderName);
        }
        if name_bytes[0] == b':' {
            return Err(H3HeaderValidationError::ForbiddenTrailerHeader);
        }
        if name_bytes.iter().any(u8::is_ascii_uppercase) {
            return Err(H3HeaderValidationError::UppercaseHeaderName);
        }
        validate_raw_value(field.value.as_slice())?;
        let name = validate_regular_name(&field.name)?;
        if is_forbidden_trailer_header(&name)
            || matches!(name, HeaderName::Known(KnownHeader::ProxyConnection))
        {
            return Err(H3HeaderValidationError::ForbiddenTrailerHeader);
        }
        let mut hv = HeaderValue::from_piece(field.value.clone())
            .map_err(|_| H3HeaderValidationError::InvalidHeaderValue)?;
        if field.never_indexed {
            hv.set_sensitive(true);
        }
        trailers.push_field(HeaderField { name, value: hv });
    }
    Ok(trailers)
}

#[cfg(test)]
mod tests {
    use crate::message::{
        Authority, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead,
        ResponseHead, Scheme, Version,
    };
    use crate::piece::Piece;

    use super::{
        H3HeaderValidationError, QPACK_STATIC_TABLE, QPACK_STATIC_TABLE_LEN, QpackConfig,
        QpackDecodeStatus, QpackDecoder, QpackEncoder, QpackError, QpackRawHeader,
        static_index_for_known, static_table_get, validate_request_headers,
        validate_response_headers, validate_trailers,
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
}
