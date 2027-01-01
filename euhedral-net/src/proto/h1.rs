//! Strict, zero-copy, sans-IO HTTP/1.1 parser, chunked decoder, vectored encoder, and connection
//! state machines.
//!
//! All parsers in this module operate on immutable [`Piece`] slices, emit zero-copy body slices
//! without flattening payloads, and enforce byte-exact split invariance: feeding any valid or
//! malformed byte stream in one contiguous slice, byte-by-byte, or in arbitrary chunk sizes
//! produces identical events or the identical [`H1ParseError`] at the exact same wire byte offset.

use std::error::Error;
use std::fmt;
use std::mem::take;

use bytes::{BufMut, BytesMut};

use crate::error::ErrorReply;
use crate::message::{
    Authority, ConnectionMode, HeaderField, HeaderList, HeaderName, HeaderValue, KnownHeader,
    Method, RequestHead, ResponseHead, Scheme, TargetForm, Version, WriteError, is_tchar,
    is_valid_header_value_byte, reason_phrase, status_has_no_body, target_form, valid_host_value,
};
use crate::piece::{BufferPool, Piece, PieceChain};
use crate::proto::TlsCloseKind;

/// Policy governing HTTP/1.1 chunked trailing header sections after `0\r\n`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TrailerPolicy {
    /// Refuse any non-empty trailer line after `0\r\n` with [`H1ParseError::TrailersRefused`].
    #[default]
    Refuse,
    /// Parse and strictly validate trailer syntax and forbidden-header rules within budgets, then
    /// discard the parsed trailers.
    Ignore {
        max_bytes: usize,
        max_headers: usize,
    },
    /// Parse, strictly validate, and deliver trailers to the caller.
    Accept {
        max_bytes: usize,
        max_headers: usize,
    },
}

/// Validation error returned when constructing an HTTP/1.1 parser with invalid [`H1Limits`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H1LimitsError {
    /// `max_chunk_hex_digits` must be in `1..=16`.
    InvalidChunkHexDigits(u8),
    /// `max_start_line_bytes` must be positive.
    ZeroStartLineLimit,
    /// `max_header_bytes` must be positive.
    ZeroHeaderBytesLimit,
    /// `max_headers` must be positive.
    ZeroHeaderCountLimit,
}

impl fmt::Display for H1LimitsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidChunkHexDigits(v) => {
                write!(f, "max_chunk_hex_digits must be in 1..=16, got {v}")
            }
            Self::ZeroStartLineLimit => f.write_str("max_start_line_bytes must be > 0, got 0"),
            Self::ZeroHeaderBytesLimit => f.write_str("max_header_bytes must be > 0, got 0"),
            Self::ZeroHeaderCountLimit => f.write_str("max_headers must be > 0, got 0"),
        }
    }
}

impl Error for H1LimitsError {}

/// Caller-configurable bounds and strictness knobs for HTTP/1.1 parsing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H1Limits {
    /// Maximum leading `\r\n` lines skipped before a request line (RFC 9112 section 2.2).
    pub max_leading_empty_lines: usize,
    /// Maximum byte length of a request or status line including its `\r\n`.
    pub max_start_line_bytes: usize,
    /// Maximum total bytes of all header lines including their `\r\n` and the final empty `\r\n`.
    pub max_header_bytes: usize,
    /// Maximum number of header fields per head.
    pub max_headers: usize,
    /// Maximum cumulative decoded body bytes per message (`Content-Length`, chunked, or
    /// read-to-close). `u64::MAX` means no cap.
    pub max_body_bytes: u64,
    /// Whether `Transfer-Encoding: chunked` requests are accepted (`false` answers `411`).
    pub allow_chunked_requests: bool,
    /// Maximum ASCII hex digits allowed in a chunk-size line including leading zeros (`1..=16`).
    pub max_chunk_hex_digits: u8,
    /// Maximum byte budget for RFC 9112 `chunk-ext` metadata (`0` refuses any `;` extension).
    pub max_chunk_ext_bytes: usize,
    /// Handling policy for trailing headers after `0\r\n`.
    pub trailer_policy: TrailerPolicy,
    /// Maximum non-final `1xx` responses accepted before a final client response.
    pub max_interim_responses: usize,
}

impl Default for H1Limits {
    fn default() -> Self {
        Self {
            max_leading_empty_lines: 4,
            max_start_line_bytes: 8 * 1024,
            max_header_bytes: 16 * 1024,
            max_headers: 100,
            max_body_bytes: 1024 * 1024,
            allow_chunked_requests: true,
            max_chunk_hex_digits: 16,
            max_chunk_ext_bytes: 0,
            trailer_policy: TrailerPolicy::Refuse,
            max_interim_responses: 4,
        }
    }
}

impl H1Limits {
    /// Validates all fields of this limits configuration at entry.
    pub fn validate(&self) -> Result<(), H1LimitsError> {
        if !(1..=16).contains(&self.max_chunk_hex_digits) {
            return Err(H1LimitsError::InvalidChunkHexDigits(
                self.max_chunk_hex_digits,
            ));
        }
        if self.max_start_line_bytes == 0 {
            return Err(H1LimitsError::ZeroStartLineLimit);
        }
        if self.max_header_bytes == 0 {
            return Err(H1LimitsError::ZeroHeaderBytesLimit);
        }
        if self.max_headers == 0 {
            return Err(H1LimitsError::ZeroHeaderCountLimit);
        }
        Ok(())
    }
}

/// Strict HTTP/1.1 parse error with explicit server status mapping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H1ParseError {
    /// Malformed request line or too many leading empty lines (`400`).
    BadRequestLine,
    /// Malformed status line (`client-only`).
    BadStatusLine,
    /// Method is not a valid RFC 9110 token (`400`).
    BadMethod,
    /// Request target is invalid for its method or contains forbidden bytes (`400`).
    BadTarget,
    /// Version token is not `HTTP/d.d` (`400`).
    BadVersion,
    /// Well-formed HTTP version other than `1.0` or `1.1` (`505`).
    UnsupportedVersion,
    /// Bare `\n` or interior `\r` not followed by `\n` (`400`).
    BadLineEnding,
    /// Header line missing `:` or header name (`400`).
    BadHeaderLine,
    /// Header line beginning with `SP` or `HTAB` (`400`).
    ObsoleteFolding,
    /// Whitespace between header name and `:` (`400`).
    SpaceBeforeColon,
    /// Header name contains non-`tchar` byte (`400`).
    BadHeaderName,
    /// Header value contains CTL or non-ASCII byte above `0x7e` (`400`).
    BadHeaderValue,
    /// Missing `Host` on HTTP/1.1, duplicate `Host`, or invalid host/port (`400`).
    BadHost,
    /// Non-digit, empty, or overflowing `Content-Length` (`400`).
    BadContentLength,
    /// Multiple `Content-Length` values that disagree (`400`).
    ConflictingContentLength,
    /// Both `Transfer-Encoding` and `Content-Length` present in one message (`400`).
    TransferEncodingWithContentLength,
    /// Chunked request refused because `H1Limits::allow_chunked_requests` is `false` (`411`).
    LengthRequired,
    /// Invalid, unsupported, duplicated, or HTTP/1.0 `Transfer-Encoding` (`400`).
    BadTransferEncoding,
    /// Request line exceeded `max_start_line_bytes` (`414`).
    RequestLineTooLong,
    /// Status line exceeded `max_start_line_bytes` (`client-only`).
    StatusLineTooLong,
    /// Header section exceeded `max_header_bytes` (`431`).
    HeadersTooLarge,
    /// Header count exceeded `max_headers` (`431`).
    TooManyHeaders,
    /// Declared or cumulative decoded body exceeded `max_body_bytes` (`413`).
    BodyTooLarge,
    /// Invalid hex chunk size, BWS, sign, excess digits, or overflow (`400`).
    BadChunkSize,
    /// Chunk extension refused (`max_chunk_ext_bytes == 0`), malformed, or over budget (`400`).
    ChunkExtensionRefused,
    /// Missing or invalid `\r\n` following chunk data (`400`).
    BadChunkFraming,
    /// Non-empty trailer line refused under `TrailerPolicy::Refuse` (`400`).
    TrailersRefused,
    /// Forbidden RFC 9110 section 6.5.1 header in trailer section (`400`).
    ForbiddenTrailerHeader,
    /// Trailer section exceeded configured byte or header count budget (`431`).
    TrailersTooLarge,
    /// Client received more than `max_interim_responses` `1xx` heads (`client-only`).
    TooManyInterimResponses,
    /// Client received unsolicited `101 Switching Protocols` (`client-only`).
    UnexpectedSwitchingProtocols,
    /// Read-to-close TLS response ended on raw TCP EOF without `close_notify` (`client-only`).
    TlsTruncated,
    /// Transport closed before message framing finished (`client-only`).
    UnexpectedEof,
}

impl H1ParseError {
    /// Returns the HTTP status code a server answers for this error, or `None` for client-only
    /// response errors.
    #[inline]
    pub const fn status(self) -> Option<u16> {
        Some(match self {
            Self::BadRequestLine
            | Self::BadMethod
            | Self::BadTarget
            | Self::BadVersion
            | Self::BadLineEnding
            | Self::BadHeaderLine
            | Self::ObsoleteFolding
            | Self::SpaceBeforeColon
            | Self::BadHeaderName
            | Self::BadHeaderValue
            | Self::BadHost
            | Self::BadContentLength
            | Self::ConflictingContentLength
            | Self::TransferEncodingWithContentLength
            | Self::BadTransferEncoding
            | Self::BadChunkSize
            | Self::ChunkExtensionRefused
            | Self::BadChunkFraming
            | Self::TrailersRefused
            | Self::ForbiddenTrailerHeader => 400,
            Self::LengthRequired => 411,
            Self::BodyTooLarge => 413,
            Self::RequestLineTooLong => 414,
            Self::HeadersTooLarge | Self::TooManyHeaders | Self::TrailersTooLarge => 431,
            Self::UnsupportedVersion => 505,
            Self::BadStatusLine
            | Self::StatusLineTooLong
            | Self::TooManyInterimResponses
            | Self::UnexpectedSwitchingProtocols
            | Self::TlsTruncated
            | Self::UnexpectedEof => return None,
        })
    }
}

impl fmt::Display for H1ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.status() {
            Some(status) => write!(f, "{self:?} (status {status})"),
            None => write!(f, "{self:?}"),
        }
    }
}

impl Error for H1ParseError {}

/// Returns `true` when `name` is forbidden in HTTP/1.1 chunked trailers per RFC 9110 section 6.5.1.
#[inline]
pub fn is_forbidden_trailer_header(name: &HeaderName) -> bool {
    match name {
        HeaderName::Known(k) => matches!(
            k,
            KnownHeader::TransferEncoding
                | KnownHeader::ContentLength
                | KnownHeader::Host
                | KnownHeader::Connection
                | KnownHeader::KeepAlive
                | KnownHeader::Te
                | KnownHeader::Trailer
                | KnownHeader::Upgrade
                | KnownHeader::Authorization
                | KnownHeader::ProxyAuthorization
                | KnownHeader::Cookie
                | KnownHeader::SetCookie
                | KnownHeader::Expect
                | KnownHeader::Range
                | KnownHeader::ContentRange
                | KnownHeader::CacheControl
                | KnownHeader::MaxForwards
        ),
        HeaderName::Custom(custom) => custom.as_bytes().starts_with(b":"),
    }
}

#[inline]
const fn is_ows(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

fn trim_ows(mut s: &[u8]) -> &[u8] {
    while let [first, rest @ ..] = s
        && is_ows(*first)
    {
        s = rest;
    }
    while let [rest @ .., last] = s
        && is_ows(*last)
    {
        s = rest;
    }
    s
}

#[inline]
const fn hex_digit(b: u8) -> Option<u64> {
    match b {
        b'0'..=b'9' => Some((b - b'0') as u64),
        b'a'..=b'f' => Some((b - b'a' + 10) as u64),
        b'A'..=b'F' => Some((b - b'A' + 10) as u64),
        _ => None,
    }
}

const H1_SCRATCH_CHUNK_SIZE: usize = 4096;

#[inline]
fn carve_bytes(scratch: &mut BytesMut, bytes: &[u8]) -> Piece {
    if bytes.is_empty() {
        return Piece::default();
    }
    let needed = bytes.len();
    if scratch.is_empty() && scratch.capacity() < H1_SCRATCH_CHUNK_SIZE {
        let _ = scratch.try_reclaim(H1_SCRATCH_CHUNK_SIZE);
    }
    if scratch.capacity() < needed {
        let _ = scratch.try_reclaim(needed);
        if scratch.capacity() < needed {
            let target = needed.max(H1_SCRATCH_CHUNK_SIZE);
            *scratch = BytesMut::with_capacity(target);
        }
    }
    scratch.put_slice(bytes);
    BufferPool::carve_piece(scratch, needed)
}

#[inline]
fn prepare_encode_scratch(scratch: &mut BytesMut) {
    if scratch.is_empty() && scratch.capacity() < H1_SCRATCH_CHUNK_SIZE {
        let _ = scratch.try_reclaim(H1_SCRATCH_CHUNK_SIZE);
    }
}

#[inline]
fn finish_encode_scratch(scratch: &mut BytesMut, start_len: usize) -> Piece {
    if start_len == 0 {
        let written = scratch.len();
        BufferPool::carve_piece(scratch, written)
    } else {
        Piece::from_bytes(scratch.split_off(start_len).freeze())
    }
}

fn parse_header_field(
    content: &[u8],
    value_scratch: Option<&mut BytesMut>,
) -> Result<HeaderField, H1ParseError> {
    if content.first().copied().is_some_and(is_ows) {
        return Err(H1ParseError::ObsoleteFolding);
    }
    let Some(colon) = content.iter().position(|&b| b == b':') else {
        return Err(H1ParseError::BadHeaderLine);
    };
    let (raw_name, rest) = content.split_at(colon);
    if raw_name.is_empty() {
        return Err(H1ParseError::BadHeaderLine);
    }
    if raw_name.last().copied().is_some_and(is_ows) {
        return Err(H1ParseError::SpaceBeforeColon);
    }
    let name = HeaderName::from_bytes(raw_name).map_err(|_| H1ParseError::BadHeaderName)?;
    let raw_val = trim_ows(rest.get(1..).unwrap_or_default());
    let mut value = match value_scratch {
        Some(scratch) => {
            if !raw_val.iter().all(|&b| is_valid_header_value_byte(b)) {
                return Err(H1ParseError::BadHeaderValue);
            }
            HeaderValue::from_piece(carve_bytes(scratch, raw_val))
                .map_err(|_| H1ParseError::BadHeaderValue)?
        }
        None => HeaderValue::from_bytes(raw_val).map_err(|_| H1ParseError::BadHeaderValue)?,
    };
    if let HeaderName::Known(k) = &name
        && k.is_sensitive_by_default()
    {
        value.set_sensitive(true);
    }
    Ok(HeaderField { name, value })
}

fn parse_version(token: &[u8]) -> Result<Version, H1ParseError> {
    match token {
        b"HTTP/1.1" => Ok(Version::Http11),
        b"HTTP/1.0" => Ok(Version::Http10),
        [b'H', b'T', b'T', b'P', b'/', major, b'.', minor]
            if major.is_ascii_digit() && minor.is_ascii_digit() =>
        {
            Err(H1ParseError::UnsupportedVersion)
        }
        _ => Err(H1ParseError::BadVersion),
    }
}

fn header_list_has_token(headers: &HeaderList, name: KnownHeader, token: &str) -> bool {
    headers.get_all_known(name).any(|val| {
        val.as_str()
            .split(',')
            .any(|part| part.trim().eq_ignore_ascii_case(token))
    })
}

fn parse_content_length_headers(headers: &HeaderList) -> Result<Option<u64>, H1ParseError> {
    let mut seen: Option<u64> = None;
    for val in headers.get_all_known(KnownHeader::ContentLength) {
        let s = val.as_str();
        if s.is_empty() {
            return Err(H1ParseError::BadContentLength);
        }
        for raw_part in s.split(',') {
            let part = raw_part.trim();
            if part.is_empty() || !part.bytes().all(|b| b.is_ascii_digit()) {
                return Err(H1ParseError::BadContentLength);
            }
            let parsed = part
                .parse::<u64>()
                .map_err(|_| H1ParseError::BadContentLength)?;
            match seen {
                None => seen = Some(parsed),
                Some(prev) if prev == parsed => {}
                Some(_) => return Err(H1ParseError::ConflictingContentLength),
            }
        }
    }
    Ok(seen)
}

/// Validates `Transfer-Encoding` header lines strictly: HTTP/1.1 only, exact single `"chunked"`
/// coding with no duplicate `chunked`, unknown codings, or empty comma elements.
fn validate_transfer_encoding(
    version: Version,
    headers: &HeaderList,
) -> Result<bool, H1ParseError> {
    let mut has_te = false;
    let mut coding_count = 0usize;
    for val in headers.get_all_known(KnownHeader::TransferEncoding) {
        has_te = true;
        if version == Version::Http10 {
            return Err(H1ParseError::BadTransferEncoding);
        }
        let s = val.as_str();
        if s.is_empty() {
            return Err(H1ParseError::BadTransferEncoding);
        }
        for raw_part in s.split(',') {
            let part = raw_part.trim();
            if part.is_empty() || !part.eq_ignore_ascii_case("chunked") {
                return Err(H1ParseError::BadTransferEncoding);
            }
            coding_count += 1;
            if coding_count > 1 {
                return Err(H1ParseError::BadTransferEncoding);
            }
        }
    }
    Ok(has_te)
}

// ============================================================================
// Shared zero-copy ChunkedDecoder
// ============================================================================

/// Progress returned by [`ChunkedDecoder::feed`].
#[derive(Debug, PartialEq, Eq)]
pub enum ChunkedProgress {
    /// All bytes of the provided piece were consumed; more bytes are required.
    NeedMore,
    /// A zero-copy decoded body slice; call `feed` again with the unconsumed remainder.
    Piece(Piece),
    /// The terminating `0\r\n` chunk and trailer section completed cleanly.
    Complete { trailers: Option<HeaderList> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ChunkExtState {
    NameStart,
    Name,
    ValStart,
    ValToken,
    Quoted,
    QuotedEscape,
    AfterQuoted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ChunkedState {
    ChunkSizeStart,
    ChunkSizeHex {
        size: u64,
        digits: u8,
    },
    ChunkExt {
        size: u64,
        ext_bytes: usize,
        ext_state: ChunkExtState,
    },
    ChunkSizeLf {
        size: u64,
    },
    ChunkData {
        remaining: u64,
    },
    ChunkDataCr,
    ChunkDataLf,
    TrailerLine {
        saw_cr: bool,
    },
    Complete,
    Failed(H1ParseError),
}

/// Zero-copy, split-invariant HTTP/1.1 chunked transfer-coding decoder shared by both
/// [`H1RequestParser`] and [`H1ResponseParser`].
#[derive(Debug)]
pub struct ChunkedDecoder {
    max_body_bytes: u64,
    max_chunk_hex_digits: u8,
    max_chunk_ext_bytes: usize,
    trailer_policy: TrailerPolicy,
    state: ChunkedState,
    decoded_bytes: u64,
    consumed_wire_bytes: u64,
    trailer_line: Vec<u8>,
    trailer_bytes: usize,
    trailer_count: usize,
    trailers: HeaderList,
}

impl ChunkedDecoder {
    /// Constructs a new [`ChunkedDecoder`] validated against `limits`.
    pub fn new(limits: H1Limits) -> Result<Self, H1LimitsError> {
        limits.validate()?;
        Ok(Self::from_validated(limits))
    }

    fn from_validated(limits: H1Limits) -> Self {
        Self {
            max_body_bytes: limits.max_body_bytes,
            max_chunk_hex_digits: limits.max_chunk_hex_digits,
            max_chunk_ext_bytes: limits.max_chunk_ext_bytes,
            trailer_policy: limits.trailer_policy,
            state: ChunkedState::ChunkSizeStart,
            decoded_bytes: 0,
            consumed_wire_bytes: 0,
            trailer_line: Vec::new(),
            trailer_bytes: 0,
            trailer_count: 0,
            trailers: HeaderList::new(),
        }
    }

    /// Resets the decoder for reuse on the next chunked message while preserving buffer capacities.
    pub fn reset(&mut self) {
        self.state = ChunkedState::ChunkSizeStart;
        self.decoded_bytes = 0;
        self.consumed_wire_bytes = 0;
        self.trailer_line.clear();
        self.trailer_bytes = 0;
        self.trailer_count = 0;
        self.trailers.clear();
    }

    /// Returns total decoded payload bytes accepted so far.
    #[inline]
    pub const fn decoded_bytes(&self) -> u64 {
        self.decoded_bytes
    }

    /// Returns total wire bytes consumed by this decoder up to the current position or error point.
    #[inline]
    pub const fn consumed_wire_bytes(&self) -> u64 {
        self.consumed_wire_bytes
    }

    /// Returns `true` when the decoder has reached [`ChunkedProgress::Complete`].
    #[inline]
    pub const fn is_complete(&self) -> bool {
        matches!(self.state, ChunkedState::Complete)
    }

    #[cold]
    #[inline(never)]
    fn fail(&mut self, err: H1ParseError) -> H1ParseError {
        self.state = ChunkedState::Failed(err);
        err
    }

    /// Feeds bytes from `piece` into the chunked state machine, returning `(bytes_used, progress)`.
    ///
    /// Never consumes bytes past the final `\r\n` of the chunked body. In `ChunkData`, slices
    /// directly out of `piece` with zero byte copy.
    pub fn feed(&mut self, piece: &Piece) -> Result<(usize, ChunkedProgress), H1ParseError> {
        if let ChunkedState::Failed(err) = self.state {
            return Err(err);
        }
        if matches!(self.state, ChunkedState::Complete) {
            return Ok((0, ChunkedProgress::Complete { trailers: None }));
        }

        let bytes = piece.as_slice();
        let mut pos = 0usize;

        while pos < bytes.len() {
            match self.state {
                ChunkedState::ChunkSizeStart => {
                    let b = bytes[pos];
                    if let Some(d) = hex_digit(b) {
                        self.state = ChunkedState::ChunkSizeHex { size: d, digits: 1 };
                        pos += 1;
                        self.consumed_wire_bytes += 1;
                    } else if b == b'\n' {
                        return Err(self.fail(H1ParseError::BadLineEnding));
                    } else {
                        return Err(self.fail(H1ParseError::BadChunkSize));
                    }
                }
                ChunkedState::ChunkSizeHex { size, digits } => {
                    let b = bytes[pos];
                    if let Some(d) = hex_digit(b) {
                        let next_digits = digits + 1;
                        if next_digits > self.max_chunk_hex_digits {
                            return Err(self.fail(H1ParseError::BadChunkSize));
                        }
                        let Some(next_size) = size.checked_mul(16).and_then(|v| v.checked_add(d))
                        else {
                            return Err(self.fail(H1ParseError::BadChunkSize));
                        };
                        self.state = ChunkedState::ChunkSizeHex {
                            size: next_size,
                            digits: next_digits,
                        };
                        pos += 1;
                        self.consumed_wire_bytes += 1;
                    } else if b == b';' {
                        if self.max_chunk_ext_bytes == 0 {
                            return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                        }
                        self.state = ChunkedState::ChunkExt {
                            size,
                            ext_bytes: 1,
                            ext_state: ChunkExtState::NameStart,
                        };
                        pos += 1;
                        self.consumed_wire_bytes += 1;
                    } else if b == b'\r' {
                        self.state = ChunkedState::ChunkSizeLf { size };
                        pos += 1;
                        self.consumed_wire_bytes += 1;
                    } else if b == b'\n' {
                        return Err(self.fail(H1ParseError::BadLineEnding));
                    } else {
                        return Err(self.fail(H1ParseError::BadChunkSize));
                    }
                }
                ChunkedState::ChunkExt {
                    size,
                    ext_bytes,
                    ext_state,
                } => {
                    let b = bytes[pos];
                    if b == b'\n' {
                        return Err(self.fail(H1ParseError::BadLineEnding));
                    }
                    if b == b'\r' {
                        match ext_state {
                            ChunkExtState::Name
                            | ChunkExtState::ValToken
                            | ChunkExtState::AfterQuoted => {
                                self.state = ChunkedState::ChunkSizeLf { size };
                                pos += 1;
                                self.consumed_wire_bytes += 1;
                                continue;
                            }
                            _ => return Err(self.fail(H1ParseError::ChunkExtensionRefused)),
                        }
                    }
                    let next_ext_bytes = ext_bytes + 1;
                    if next_ext_bytes > self.max_chunk_ext_bytes {
                        return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                    }
                    let next_ext_state = match ext_state {
                        ChunkExtState::NameStart => {
                            if is_tchar(b) {
                                ChunkExtState::Name
                            } else {
                                return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                            }
                        }
                        ChunkExtState::Name => {
                            if is_tchar(b) {
                                ChunkExtState::Name
                            } else if b == b'=' {
                                ChunkExtState::ValStart
                            } else if b == b';' {
                                ChunkExtState::NameStart
                            } else {
                                return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                            }
                        }
                        ChunkExtState::ValStart => {
                            if b == b'"' {
                                ChunkExtState::Quoted
                            } else if is_tchar(b) {
                                ChunkExtState::ValToken
                            } else {
                                return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                            }
                        }
                        ChunkExtState::ValToken => {
                            if is_tchar(b) {
                                ChunkExtState::ValToken
                            } else if b == b';' {
                                ChunkExtState::NameStart
                            } else {
                                return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                            }
                        }
                        ChunkExtState::Quoted => {
                            if b == b'"' {
                                ChunkExtState::AfterQuoted
                            } else if b == b'\\' {
                                ChunkExtState::QuotedEscape
                            } else if is_valid_header_value_byte(b) {
                                ChunkExtState::Quoted
                            } else {
                                return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                            }
                        }
                        ChunkExtState::QuotedEscape => {
                            if is_valid_header_value_byte(b) {
                                ChunkExtState::Quoted
                            } else {
                                return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                            }
                        }
                        ChunkExtState::AfterQuoted => {
                            if b == b';' {
                                ChunkExtState::NameStart
                            } else {
                                return Err(self.fail(H1ParseError::ChunkExtensionRefused));
                            }
                        }
                    };
                    self.state = ChunkedState::ChunkExt {
                        size,
                        ext_bytes: next_ext_bytes,
                        ext_state: next_ext_state,
                    };
                    pos += 1;
                    self.consumed_wire_bytes += 1;
                }
                ChunkedState::ChunkSizeLf { size } => {
                    let b = bytes[pos];
                    if b != b'\n' {
                        return Err(self.fail(H1ParseError::BadLineEnding));
                    }
                    pos += 1;
                    self.consumed_wire_bytes += 1;
                    if size == 0 {
                        self.state = ChunkedState::TrailerLine { saw_cr: false };
                    } else {
                        let Some(next_total) = self.decoded_bytes.checked_add(size) else {
                            return Err(self.fail(H1ParseError::BodyTooLarge));
                        };
                        if next_total > self.max_body_bytes {
                            return Err(self.fail(H1ParseError::BodyTooLarge));
                        }
                        self.decoded_bytes = next_total;
                        self.state = ChunkedState::ChunkData { remaining: size };
                    }
                }
                ChunkedState::ChunkData { remaining } => {
                    let avail = bytes.len() - pos;
                    let take_len = usize::try_from(remaining).unwrap_or(usize::MAX).min(avail);
                    let slice = piece.slice(pos..pos + take_len);
                    pos += take_len;
                    self.consumed_wire_bytes += take_len as u64;
                    let left = remaining - take_len as u64;
                    self.state = if left == 0 {
                        ChunkedState::ChunkDataCr
                    } else {
                        ChunkedState::ChunkData { remaining: left }
                    };
                    return Ok((pos, ChunkedProgress::Piece(slice)));
                }
                ChunkedState::ChunkDataCr => {
                    let b = bytes[pos];
                    if b != b'\r' {
                        return Err(self.fail(H1ParseError::BadChunkFraming));
                    }
                    self.state = ChunkedState::ChunkDataLf;
                    pos += 1;
                    self.consumed_wire_bytes += 1;
                }
                ChunkedState::ChunkDataLf => {
                    let b = bytes[pos];
                    if b != b'\n' {
                        return Err(self.fail(H1ParseError::BadChunkFraming));
                    }
                    self.state = ChunkedState::ChunkSizeStart;
                    pos += 1;
                    self.consumed_wire_bytes += 1;
                }
                ChunkedState::TrailerLine { saw_cr } => {
                    let b = bytes[pos];
                    if !saw_cr {
                        if b == b'\r' {
                            if !self.trailer_line.is_empty()
                                && let Some(max_bytes) = self.trailer_max_bytes()
                            {
                                let next_bytes = self.trailer_bytes.saturating_add(1);
                                if next_bytes > max_bytes {
                                    return Err(self.fail(H1ParseError::TrailersTooLarge));
                                }
                                self.trailer_bytes = next_bytes;
                            }
                            self.state = ChunkedState::TrailerLine { saw_cr: true };
                            pos += 1;
                            self.consumed_wire_bytes += 1;
                        } else if b == b'\n' {
                            return Err(self.fail(H1ParseError::BadLineEnding));
                        } else {
                            let Some(max_bytes) = self.trailer_max_bytes() else {
                                return Err(self.fail(H1ParseError::TrailersRefused));
                            };
                            let next_bytes = self.trailer_bytes.saturating_add(1);
                            if next_bytes > max_bytes {
                                return Err(self.fail(H1ParseError::TrailersTooLarge));
                            }
                            self.trailer_bytes = next_bytes;
                            self.trailer_line.push(b);
                            pos += 1;
                            self.consumed_wire_bytes += 1;
                        }
                    } else {
                        if b != b'\n' {
                            return Err(self.fail(H1ParseError::BadLineEnding));
                        }
                        if self.trailer_line.is_empty() {
                            pos += 1;
                            self.consumed_wire_bytes += 1;
                            self.state = ChunkedState::Complete;
                            let trailers = match self.trailer_policy {
                                TrailerPolicy::Accept { .. } if !self.trailers.is_empty() => {
                                    Some(take(&mut self.trailers))
                                }
                                _ => None,
                            };
                            return Ok((pos, ChunkedProgress::Complete { trailers }));
                        }
                        if let Some(max_bytes) = self.trailer_max_bytes() {
                            let next_bytes = self.trailer_bytes.saturating_add(1);
                            if next_bytes > max_bytes {
                                return Err(self.fail(H1ParseError::TrailersTooLarge));
                            }
                            self.trailer_bytes = next_bytes;
                        }
                        let max_headers = self.trailer_max_headers().unwrap_or(0);
                        self.trailer_count += 1;
                        if self.trailer_count > max_headers {
                            return Err(self.fail(H1ParseError::TrailersTooLarge));
                        }
                        let field = match parse_header_field(&self.trailer_line, None) {
                            Ok(f) => f,
                            Err(err) => return Err(self.fail(err)),
                        };
                        if is_forbidden_trailer_header(&field.name) {
                            return Err(self.fail(H1ParseError::ForbiddenTrailerHeader));
                        }
                        if matches!(self.trailer_policy, TrailerPolicy::Accept { .. }) {
                            self.trailers.push_field(field);
                        }
                        self.trailer_line.clear();
                        self.state = ChunkedState::TrailerLine { saw_cr: false };
                        pos += 1;
                        self.consumed_wire_bytes += 1;
                    }
                }
                ChunkedState::Complete => {
                    return Ok((pos, ChunkedProgress::Complete { trailers: None }));
                }
                ChunkedState::Failed(err) => return Err(err),
            }
        }

        Ok((pos, ChunkedProgress::NeedMore))
    }

    #[inline]
    const fn trailer_max_bytes(&self) -> Option<usize> {
        match self.trailer_policy {
            TrailerPolicy::Refuse => None,
            TrailerPolicy::Ignore { max_bytes, .. } | TrailerPolicy::Accept { max_bytes, .. } => {
                Some(max_bytes)
            }
        }
    }

    #[inline]
    const fn trailer_max_headers(&self) -> Option<usize> {
        match self.trailer_policy {
            TrailerPolicy::Refuse => None,
            TrailerPolicy::Ignore { max_headers, .. }
            | TrailerPolicy::Accept { max_headers, .. } => Some(max_headers),
        }
    }
}

// ============================================================================
// Shared strict byte-exact HeadLineReader
// ============================================================================

#[derive(Debug)]
struct HeadLineReader {
    limits: H1Limits,
    skip_leading: bool,
    start_too_long: H1ParseError,
    bad_start: H1ParseError,
    line: Vec<u8>,
    saw_cr: bool,
    start_line: Vec<u8>,
    has_start_line: bool,
    headers: HeaderList,
    recycled_headers: Option<HeaderList>,
    value_scratch: BytesMut,
    start_line_bytes: usize,
    header_bytes: usize,
    leading_empty: usize,
}

impl HeadLineReader {
    fn new(
        limits: H1Limits,
        skip_leading: bool,
        start_too_long: H1ParseError,
        bad_start: H1ParseError,
    ) -> Self {
        Self {
            limits,
            skip_leading,
            start_too_long,
            bad_start,
            line: Vec::with_capacity(256),
            saw_cr: false,
            start_line: Vec::with_capacity(256),
            has_start_line: false,
            headers: HeaderList::new(),
            recycled_headers: None,
            value_scratch: BytesMut::with_capacity(H1_SCRATCH_CHUNK_SIZE),
            start_line_bytes: 0,
            header_bytes: 0,
            leading_empty: 0,
        }
    }

    #[inline]
    fn recycle_headers(&mut self, mut headers: HeaderList) {
        headers.clear();
        if headers.capacity() > 0 {
            if self.headers.capacity() == 0 && self.headers.is_empty() {
                self.headers = headers;
            } else {
                self.recycled_headers = Some(headers);
            }
        }
    }

    fn has_buffered_bytes(&self) -> bool {
        !self.line.is_empty()
            || self.saw_cr
            || self.has_start_line
            || !self.headers.is_empty()
            || self.leading_empty > 0
    }

    /// Consumes input byte-by-byte up to the empty `\r\n` terminating headers, updating
    /// `consumed_wire_bytes` on each accepted byte so errors report the exact failing offset
    /// regardless of buffer split points.
    fn feed(
        &mut self,
        input: &[u8],
        consumed_wire_bytes: &mut u64,
    ) -> Result<(usize, bool), H1ParseError> {
        let mut pos = 0usize;
        while pos < input.len() {
            let b = input[pos];
            let reading_start = !self.has_start_line;

            if reading_start {
                let next_len = self.start_line_bytes.saturating_add(1);
                if next_len > self.limits.max_start_line_bytes {
                    return Err(self.start_too_long);
                }
                if !self.saw_cr {
                    if b == b'\r' {
                        self.saw_cr = true;
                        self.start_line_bytes = next_len;
                        pos += 1;
                        *consumed_wire_bytes += 1;
                    } else if b == b'\n' {
                        return Err(H1ParseError::BadLineEnding);
                    } else {
                        self.line.push(b);
                        self.start_line_bytes = next_len;
                        pos += 1;
                        *consumed_wire_bytes += 1;
                    }
                } else {
                    if b != b'\n' {
                        return Err(H1ParseError::BadLineEnding);
                    }
                    self.saw_cr = false;
                    pos += 1;
                    *consumed_wire_bytes += 1;
                    if self.line.is_empty() {
                        if self.skip_leading {
                            self.leading_empty += 1;
                            if self.leading_empty > self.limits.max_leading_empty_lines {
                                return Err(self.bad_start);
                            }
                            self.start_line_bytes = 0;
                            continue;
                        }
                        return Err(self.bad_start);
                    }
                    self.start_line.clear();
                    std::mem::swap(&mut self.start_line, &mut self.line);
                    self.has_start_line = true;
                    self.start_line_bytes = 0;
                }
            } else {
                let next_bytes = self.header_bytes.saturating_add(1);
                if next_bytes > self.limits.max_header_bytes {
                    return Err(H1ParseError::HeadersTooLarge);
                }
                if !self.saw_cr {
                    if b == b'\r' {
                        self.saw_cr = true;
                        self.header_bytes = next_bytes;
                        pos += 1;
                        *consumed_wire_bytes += 1;
                    } else if b == b'\n' {
                        return Err(H1ParseError::BadLineEnding);
                    } else {
                        self.line.push(b);
                        self.header_bytes = next_bytes;
                        pos += 1;
                        *consumed_wire_bytes += 1;
                    }
                } else {
                    if b != b'\n' {
                        return Err(H1ParseError::BadLineEnding);
                    }
                    self.saw_cr = false;
                    self.header_bytes = next_bytes;
                    pos += 1;
                    *consumed_wire_bytes += 1;
                    if self.line.is_empty() {
                        return Ok((pos, true));
                    }
                    if self.headers.len() >= self.limits.max_headers {
                        return Err(H1ParseError::TooManyHeaders);
                    }
                    let field = parse_header_field(&self.line, Some(&mut self.value_scratch))?;
                    self.headers.push_field(field);
                    self.line.clear();
                }
            }
        }
        Ok((pos, false))
    }

    fn take_headers(&mut self) -> HeaderList {
        let replacement = self.recycled_headers.take().unwrap_or_default();
        std::mem::replace(&mut self.headers, replacement)
    }

    fn finish_and_reset(&mut self) {
        self.line.clear();
        self.saw_cr = false;
        self.start_line.clear();
        self.has_start_line = false;
        self.headers.clear();
        self.start_line_bytes = 0;
        self.header_bytes = 0;
        self.leading_empty = 0;
    }
}

// ============================================================================
// H1RequestParser
// ============================================================================

/// How an incoming HTTP/1.1 request body is framed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequestBodyFraming {
    /// No request body (`Content-Length: 0` or neither CL nor TE).
    None,
    /// Fixed byte length from `Content-Length`.
    Fixed(u64),
    /// `Transfer-Encoding: chunked`.
    Chunked,
}

/// Event emitted by [`H1RequestParser::feed`].
#[derive(Debug, PartialEq, Eq)]
pub enum H1RequestEvent {
    /// All supplied bytes were consumed and more input is needed.
    NeedMore,
    /// Request line and headers parsed and validated.
    ///
    /// When `end_stream` is `true` (`framing == RequestBodyFraming::None`), the request is already
    /// complete and the parser is ready for the next pipelined request.
    Head {
        head: RequestHead,
        framing: RequestBodyFraming,
        expect_continue: bool,
        keep_alive: bool,
        end_stream: bool,
    },
    /// Zero-copy body slice. When `end_stream` is `true` (fixed-length body reached 0 remaining),
    /// the request is complete and the parser is ready for the next request.
    BodyPiece { piece: Piece, end_stream: bool },
    /// Chunked request completed cleanly (carrying validated trailers when `TrailerPolicy::Accept`).
    Complete { trailers: Option<HeaderList> },
}

#[derive(Debug)]
enum RequestState {
    Head,
    FixedBody { remaining: u64 },
    ChunkedBody,
    Failed(H1ParseError),
}

/// Strict, zero-copy, split-invariant HTTP/1.1 request parser.
#[derive(Debug)]
pub struct H1RequestParser {
    limits: H1Limits,
    head_reader: HeadLineReader,
    chunked: ChunkedDecoder,
    state: RequestState,
    consumed_wire_bytes: u64,
}

impl H1RequestParser {
    /// Creates a new request parser after validating `limits`.
    pub fn new(limits: H1Limits) -> Result<Self, H1LimitsError> {
        limits.validate()?;
        Ok(Self {
            limits,
            head_reader: HeadLineReader::new(
                limits,
                true,
                H1ParseError::RequestLineTooLong,
                H1ParseError::BadRequestLine,
            ),
            chunked: ChunkedDecoder::from_validated(limits),
            state: RequestState::Head,
            consumed_wire_bytes: 0,
        })
    }

    /// Returns total wire bytes consumed by this parser up to the current position or error point.
    #[inline]
    pub const fn consumed_wire_bytes(&self) -> u64 {
        self.consumed_wire_bytes
    }

    /// Returns `true` when the parser is cleanly between requests with zero partial bytes buffered.
    #[inline]
    pub fn is_idle(&self) -> bool {
        matches!(self.state, RequestState::Head) && !self.head_reader.has_buffered_bytes()
    }

    /// Returns a cleared [`HeaderList`] back to the parser so the next parsed request reuses its
    /// backing `Vec` capacity with zero allocation.
    #[inline]
    pub fn recycle_headers(&mut self, headers: HeaderList) {
        self.head_reader.recycle_headers(headers);
    }

    #[cold]
    #[inline(never)]
    fn fail(&mut self, err: H1ParseError) -> H1ParseError {
        self.state = RequestState::Failed(err);
        err
    }

    /// Feeds bytes from `piece`, returning `(bytes_used, event)`.
    pub fn feed(&mut self, piece: &Piece) -> Result<(usize, H1RequestEvent), H1ParseError> {
        match self.state {
            RequestState::Failed(err) => Err(err),
            RequestState::Head => {
                let (used, done) = match self
                    .head_reader
                    .feed(piece.as_slice(), &mut self.consumed_wire_bytes)
                {
                    Ok(res) => res,
                    Err(err) => return Err(self.fail(err)),
                };
                if !done {
                    return Ok((used, H1RequestEvent::NeedMore));
                }
                let headers = self.head_reader.take_headers();
                let res = self.finish_head(headers);
                self.head_reader.finish_and_reset();
                match res {
                    Ok(event) => Ok((used, event)),
                    Err(err) => Err(self.fail(err)),
                }
            }
            RequestState::FixedBody { remaining } => {
                if piece.is_empty() {
                    return Ok((0, H1RequestEvent::NeedMore));
                }
                let take_len = usize::try_from(remaining)
                    .unwrap_or(usize::MAX)
                    .min(piece.len());
                let slice = piece.slice(..take_len);
                self.consumed_wire_bytes += take_len as u64;
                let left = remaining - take_len as u64;
                let end_stream = left == 0;
                self.state = if end_stream {
                    RequestState::Head
                } else {
                    RequestState::FixedBody { remaining: left }
                };
                Ok((
                    take_len,
                    H1RequestEvent::BodyPiece {
                        piece: slice,
                        end_stream,
                    },
                ))
            }
            RequestState::ChunkedBody => {
                let before = self.chunked.consumed_wire_bytes();
                let res = self.chunked.feed(piece);
                self.consumed_wire_bytes += self.chunked.consumed_wire_bytes() - before;
                match res {
                    Ok((used, ChunkedProgress::NeedMore)) => Ok((used, H1RequestEvent::NeedMore)),
                    Ok((used, ChunkedProgress::Piece(slice))) => Ok((
                        used,
                        H1RequestEvent::BodyPiece {
                            piece: slice,
                            end_stream: false,
                        },
                    )),
                    Ok((used, ChunkedProgress::Complete { trailers })) => {
                        self.chunked.reset();
                        self.state = RequestState::Head;
                        Ok((used, H1RequestEvent::Complete { trailers }))
                    }
                    Err(err) => Err(self.fail(err)),
                }
            }
        }
    }

    fn finish_head(&mut self, headers: HeaderList) -> Result<H1RequestEvent, H1ParseError> {
        let start = self.head_reader.start_line.as_slice();
        let Some(sp1) = start.iter().position(|&b| b == b' ') else {
            return Err(H1ParseError::BadRequestLine);
        };
        let method_bytes = &start[..sp1];
        let rest = &start[sp1 + 1..];
        let Some(sp2) = rest.iter().position(|&b| b == b' ') else {
            return Err(H1ParseError::BadRequestLine);
        };
        let target_bytes = &rest[..sp2];
        let version_bytes = &rest[sp2 + 1..];
        if method_bytes.is_empty()
            || target_bytes.is_empty()
            || version_bytes.is_empty()
            || version_bytes.contains(&b' ')
        {
            return Err(H1ParseError::BadRequestLine);
        }

        if !method_bytes.iter().all(|&b| is_tchar(b)) {
            return Err(H1ParseError::BadMethod);
        }
        let method_str = std::str::from_utf8(method_bytes).map_err(|_| H1ParseError::BadMethod)?;
        let method = Method::from_token(method_str);

        let version = parse_version(version_bytes)?;

        let target_str = std::str::from_utf8(target_bytes).map_err(|_| H1ParseError::BadTarget)?;
        let Some(form) = target_form(&method, target_str) else {
            return Err(H1ParseError::BadTarget);
        };

        // Validate Host header count and syntax.
        let mut host_val: Option<&HeaderValue> = None;
        for val in headers.get_all_known(KnownHeader::Host) {
            if host_val.is_some() {
                return Err(H1ParseError::BadHost);
            }
            host_val = Some(val);
        }
        let host_authority = match host_val {
            None if version == Version::Http11 => return Err(H1ParseError::BadHost),
            None => None,
            Some(v) if v.is_empty() => None,
            Some(v) => {
                Some(Authority::parse(v.as_piece().clone()).map_err(|_| H1ParseError::BadHost)?)
            }
        };

        // RFC 9112 section 3.2.2: target authority wins over Host header for routing.
        let (scheme, target_authority) = match form {
            TargetForm::Authority => {
                let auth_piece = carve_bytes(&mut self.head_reader.value_scratch, target_bytes);
                let auth = Authority::parse(auth_piece).map_err(|_| H1ParseError::BadTarget)?;
                (None, Some(auth))
            }
            TargetForm::Absolute => {
                let (scheme_str, after_scheme) = target_str
                    .split_once("://")
                    .ok_or(H1ParseError::BadTarget)?;
                let scheme = Scheme::from_bytes_ignore_ascii_case(scheme_str.as_bytes());
                let auth_str = after_scheme.split(['/', '?']).next().unwrap_or_default();
                let auth_piece =
                    carve_bytes(&mut self.head_reader.value_scratch, auth_str.as_bytes());
                let auth = Authority::parse(auth_piece).map_err(|_| H1ParseError::BadTarget)?;
                (scheme, Some(auth))
            }
            TargetForm::Origin | TargetForm::Asterisk => (None, None),
        };
        let authority = target_authority.or(host_authority);

        // Request-smuggling defense: Transfer-Encoding and Content-Length are mutually exclusive.
        let has_te = validate_transfer_encoding(version, &headers)?;
        let content_length = parse_content_length_headers(&headers)?;
        if has_te && content_length.is_some() {
            return Err(H1ParseError::TransferEncodingWithContentLength);
        }

        let framing = if has_te {
            if !self.limits.allow_chunked_requests {
                return Err(H1ParseError::LengthRequired);
            }
            self.chunked.reset();
            self.state = RequestState::ChunkedBody;
            RequestBodyFraming::Chunked
        } else if let Some(len) = content_length {
            if len > self.limits.max_body_bytes {
                return Err(H1ParseError::BodyTooLarge);
            }
            if len == 0 {
                self.state = RequestState::Head;
                RequestBodyFraming::None
            } else {
                self.state = RequestState::FixedBody { remaining: len };
                RequestBodyFraming::Fixed(len)
            }
        } else {
            self.state = RequestState::Head;
            RequestBodyFraming::None
        };

        let expect_continue = version == Version::Http11
            && framing != RequestBodyFraming::None
            && header_list_has_token(&headers, KnownHeader::Expect, "100-continue");

        let keep_alive = if header_list_has_token(&headers, KnownHeader::Connection, "close") {
            false
        } else {
            match version {
                Version::Http11 | Version::Http2 | Version::Http3 => true,
                Version::Http10 => {
                    header_list_has_token(&headers, KnownHeader::Connection, "keep-alive")
                }
            }
        };

        let target = carve_bytes(&mut self.head_reader.value_scratch, target_bytes);
        let head = RequestHead {
            method,
            scheme,
            authority,
            target,
            version,
            headers,
            early_data: false,
        };
        let end_stream = framing == RequestBodyFraming::None;
        Ok(H1RequestEvent::Head {
            head,
            framing,
            expect_continue,
            keep_alive,
            end_stream,
        })
    }
}

// ============================================================================
// H1ResponseParser
// ============================================================================

/// How an incoming HTTP/1.1 response body is framed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResponseBodyFraming {
    /// No body (`HEAD` response, `1xx`, `204`, `304`, or `Content-Length: 0`).
    None,
    /// Fixed byte length from `Content-Length`.
    Fixed(u64),
    /// `Transfer-Encoding: chunked`.
    Chunked,
    /// Body ends when the transport stream reaches clean EOF (`Connection: close` / HTTP/1.0).
    ReadToClose,
}

/// Event emitted by [`H1ResponseParser::feed`] or [`H1ResponseParser::eof`].
#[derive(Debug, PartialEq, Eq)]
pub enum H1ResponseEvent {
    /// All supplied bytes were consumed and more input is needed.
    NeedMore,
    /// Non-final `1xx` informational response head (excluding `101`, which is refused).
    InterimHead(ResponseHead),
    /// Final response head (`200..=599`).
    Head {
        head: ResponseHead,
        framing: ResponseBodyFraming,
        keep_alive: bool,
        end_stream: bool,
    },
    /// Zero-copy response body slice.
    BodyPiece { piece: Piece, end_stream: bool },
    /// Response completed cleanly (chunked terminator with optional trailers, or read-to-close EOF).
    Complete { trailers: Option<HeaderList> },
}

#[derive(Debug)]
enum ResponseState {
    Head,
    FixedBody { remaining: u64 },
    ChunkedBody,
    ReadToClose { received: u64 },
    Failed(H1ParseError),
}

/// Strict, zero-copy, split-invariant HTTP/1.1 response parser supporting bounded `1xx` interim
/// responses, fixed-length, chunked, and authenticated read-to-close bodies.
#[derive(Debug)]
pub struct H1ResponseParser {
    limits: H1Limits,
    head_reader: HeadLineReader,
    chunked: ChunkedDecoder,
    state: ResponseState,
    response_to_head: bool,
    interim_count: usize,
    consumed_wire_bytes: u64,
}

impl H1ResponseParser {
    /// Creates a new response parser after validating `limits`.
    pub fn new(limits: H1Limits) -> Result<Self, H1LimitsError> {
        limits.validate()?;
        Ok(Self {
            limits,
            head_reader: HeadLineReader::new(
                limits,
                false,
                H1ParseError::StatusLineTooLong,
                H1ParseError::BadStatusLine,
            ),
            chunked: ChunkedDecoder::from_validated(limits),
            state: ResponseState::Head,
            response_to_head: false,
            interim_count: 0,
            consumed_wire_bytes: 0,
        })
    }

    /// Configures whether the next response answers a `HEAD` request (no body read on the wire).
    #[inline]
    pub fn set_response_to_head(&mut self, is_head: bool) {
        self.response_to_head = is_head;
    }

    /// Returns total wire bytes consumed by this parser up to the current position or error point.
    #[inline]
    pub const fn consumed_wire_bytes(&self) -> u64 {
        self.consumed_wire_bytes
    }

    /// Returns `true` when the parser is cleanly between responses with zero buffered bytes.
    #[inline]
    pub fn is_idle(&self) -> bool {
        matches!(self.state, ResponseState::Head) && !self.head_reader.has_buffered_bytes()
    }

    /// Returns a cleared [`HeaderList`] back to the parser so the next parsed response reuses its
    /// backing `Vec` capacity with zero allocation.
    #[inline]
    pub fn recycle_headers(&mut self, headers: HeaderList) {
        self.head_reader.recycle_headers(headers);
    }

    #[cold]
    #[inline(never)]
    fn fail(&mut self, err: H1ParseError) -> H1ParseError {
        self.state = ResponseState::Failed(err);
        err
    }

    /// Feeds bytes from `piece`, returning `(bytes_used, event)`.
    pub fn feed(&mut self, piece: &Piece) -> Result<(usize, H1ResponseEvent), H1ParseError> {
        match self.state {
            ResponseState::Failed(err) => Err(err),
            ResponseState::Head => {
                let (used, done) = match self
                    .head_reader
                    .feed(piece.as_slice(), &mut self.consumed_wire_bytes)
                {
                    Ok(res) => res,
                    Err(err) => return Err(self.fail(err)),
                };
                if !done {
                    return Ok((used, H1ResponseEvent::NeedMore));
                }
                let headers = self.head_reader.take_headers();
                let res = self.finish_head(headers);
                self.head_reader.finish_and_reset();
                match res {
                    Ok(event) => Ok((used, event)),
                    Err(err) => Err(self.fail(err)),
                }
            }
            ResponseState::FixedBody { remaining } => {
                if piece.is_empty() {
                    return Ok((0, H1ResponseEvent::NeedMore));
                }
                let take_len = usize::try_from(remaining)
                    .unwrap_or(usize::MAX)
                    .min(piece.len());
                let slice = piece.slice(..take_len);
                self.consumed_wire_bytes += take_len as u64;
                let left = remaining - take_len as u64;
                let end_stream = left == 0;
                self.state = if end_stream {
                    self.interim_count = 0;
                    ResponseState::Head
                } else {
                    ResponseState::FixedBody { remaining: left }
                };
                Ok((
                    take_len,
                    H1ResponseEvent::BodyPiece {
                        piece: slice,
                        end_stream,
                    },
                ))
            }
            ResponseState::ChunkedBody => {
                let before = self.chunked.consumed_wire_bytes();
                let res = self.chunked.feed(piece);
                self.consumed_wire_bytes += self.chunked.consumed_wire_bytes() - before;
                match res {
                    Ok((used, ChunkedProgress::NeedMore)) => Ok((used, H1ResponseEvent::NeedMore)),
                    Ok((used, ChunkedProgress::Piece(slice))) => Ok((
                        used,
                        H1ResponseEvent::BodyPiece {
                            piece: slice,
                            end_stream: false,
                        },
                    )),
                    Ok((used, ChunkedProgress::Complete { trailers })) => {
                        self.chunked.reset();
                        self.interim_count = 0;
                        self.state = ResponseState::Head;
                        Ok((used, H1ResponseEvent::Complete { trailers }))
                    }
                    Err(err) => Err(self.fail(err)),
                }
            }
            ResponseState::ReadToClose { received } => {
                if piece.is_empty() {
                    return Ok((0, H1ResponseEvent::NeedMore));
                }
                if received >= self.limits.max_body_bytes {
                    return Err(self.fail(H1ParseError::BodyTooLarge));
                }
                let allowed = self.limits.max_body_bytes - received;
                let take_len = usize::try_from(allowed)
                    .unwrap_or(usize::MAX)
                    .min(piece.len());
                let slice = piece.slice(..take_len);
                self.consumed_wire_bytes += take_len as u64;
                self.state = ResponseState::ReadToClose {
                    received: received + take_len as u64,
                };
                Ok((
                    take_len,
                    H1ResponseEvent::BodyPiece {
                        piece: slice,
                        end_stream: false,
                    },
                ))
            }
        }
    }

    /// Signals transport EOF to the response parser.
    ///
    /// For `ReadToClose` responses, [`TlsCloseKind::Plain`] and [`TlsCloseKind::CloseNotify`]
    /// complete cleanly, whereas [`TlsCloseKind::RawEof`] fails with
    /// [`H1ParseError::TlsTruncated`] to prevent TLS truncation attacks. Any incomplete fixed,
    /// chunked, or header state fails with [`H1ParseError::UnexpectedEof`].
    pub fn eof(&mut self, close_kind: TlsCloseKind) -> Result<H1ResponseEvent, H1ParseError> {
        match self.state {
            ResponseState::Failed(err) => Err(err),
            ResponseState::ReadToClose { .. } => match close_kind {
                TlsCloseKind::Plain | TlsCloseKind::CloseNotify => {
                    self.interim_count = 0;
                    self.state = ResponseState::Head;
                    Ok(H1ResponseEvent::Complete { trailers: None })
                }
                TlsCloseKind::RawEof => Err(self.fail(H1ParseError::TlsTruncated)),
            },
            ResponseState::FixedBody { .. } | ResponseState::ChunkedBody => {
                Err(self.fail(H1ParseError::UnexpectedEof))
            }
            ResponseState::Head => {
                if self.head_reader.has_buffered_bytes() || self.interim_count > 0 {
                    Err(self.fail(H1ParseError::UnexpectedEof))
                } else {
                    Ok(H1ResponseEvent::NeedMore)
                }
            }
        }
    }

    fn finish_head(&mut self, headers: HeaderList) -> Result<H1ResponseEvent, H1ParseError> {
        let start = self.head_reader.start_line.as_slice();
        // Status line: `HTTP/1.x SP 3DIGIT SP reason`
        let Some(sp1) = start.iter().position(|&b| b == b' ') else {
            return Err(H1ParseError::BadStatusLine);
        };
        let version = parse_version(&start[..sp1])?;
        let rest = &start[sp1 + 1..];
        if rest.len() < 4 || rest[3] != b' ' {
            return Err(H1ParseError::BadStatusLine);
        }
        let status_bytes = &rest[..3];
        if !status_bytes.iter().all(|b| b.is_ascii_digit()) {
            return Err(H1ParseError::BadStatusLine);
        }
        let status = u16::from(status_bytes[0] - b'0') * 100
            + u16::from(status_bytes[1] - b'0') * 10
            + u16::from(status_bytes[2] - b'0');
        if !(100..=599).contains(&status) {
            return Err(H1ParseError::BadStatusLine);
        }
        let reason_bytes = &rest[4..];
        if !reason_bytes.iter().all(|&b| is_valid_header_value_byte(b)) {
            return Err(H1ParseError::BadStatusLine);
        }

        // Handle 1xx informational responses.
        if (100..200).contains(&status) {
            if status == 101 {
                return Err(H1ParseError::UnexpectedSwitchingProtocols);
            }
            self.interim_count += 1;
            if self.interim_count > self.limits.max_interim_responses {
                return Err(H1ParseError::TooManyInterimResponses);
            }
            self.state = ResponseState::Head;
            return Ok(H1ResponseEvent::InterimHead(ResponseHead {
                close_connection: false,
                status,
                version,
                headers,
            }));
        }

        let has_te = validate_transfer_encoding(version, &headers)?;
        let content_length = parse_content_length_headers(&headers)?;
        if has_te && content_length.is_some() {
            return Err(H1ParseError::TransferEncodingWithContentLength);
        }

        let mut keep_alive = if header_list_has_token(&headers, KnownHeader::Connection, "close") {
            false
        } else {
            match version {
                Version::Http11 | Version::Http2 | Version::Http3 => true,
                Version::Http10 => {
                    header_list_has_token(&headers, KnownHeader::Connection, "keep-alive")
                }
            }
        };

        let response_to_head = take(&mut self.response_to_head);
        let framing = if response_to_head || status_has_no_body(status) {
            self.interim_count = 0;
            self.state = ResponseState::Head;
            ResponseBodyFraming::None
        } else if has_te {
            self.chunked.reset();
            self.state = ResponseState::ChunkedBody;
            ResponseBodyFraming::Chunked
        } else if let Some(len) = content_length {
            if len > self.limits.max_body_bytes {
                return Err(H1ParseError::BodyTooLarge);
            }
            if len == 0 {
                self.interim_count = 0;
                self.state = ResponseState::Head;
                ResponseBodyFraming::None
            } else {
                self.state = ResponseState::FixedBody { remaining: len };
                ResponseBodyFraming::Fixed(len)
            }
        } else {
            keep_alive = false;
            self.state = ResponseState::ReadToClose { received: 0 };
            ResponseBodyFraming::ReadToClose
        };

        let end_stream = framing == ResponseBodyFraming::None;
        Ok(H1ResponseEvent::Head {
            head: ResponseHead {
                close_connection: false,
                status,
                version,
                headers,
            },
            framing,
            keep_alive,
            end_stream,
        })
    }
}

// ============================================================================
// Zero-copy vectored HTTP/1.1 encoder
// ============================================================================

fn is_reserved_framing_header(name: &HeaderName) -> bool {
    matches!(
        name,
        HeaderName::Known(
            KnownHeader::ContentLength | KnownHeader::TransferEncoding | KnownHeader::Connection
        )
    )
}

fn validate_outgoing_headers(headers: &HeaderList) -> Result<(), WriteError> {
    for field in headers.iter() {
        if is_reserved_framing_header(&field.name) {
            return Err(WriteError::ReservedHeader);
        }
        let val = field.value.as_bytes();
        if val.first().copied().is_some_and(is_ows) || val.last().copied().is_some_and(is_ows) {
            return Err(WriteError::BadHeaderValue);
        }
    }
    Ok(())
}

fn validate_request_head(head: &RequestHead) -> Result<Option<&str>, WriteError> {
    let method_str = head.method.as_str();
    if method_str.is_empty() || !method_str.bytes().all(is_tchar) {
        return Err(WriteError::BadMethod);
    }
    let target_str =
        std::str::from_utf8(head.target.as_slice()).map_err(|_| WriteError::BadTarget)?;
    if target_form(&head.method, target_str).is_none() {
        return Err(WriteError::BadTarget);
    }
    validate_outgoing_headers(&head.headers)?;

    let mut host_header: Option<&str> = None;
    for val in head.headers.get_all_known(KnownHeader::Host) {
        if host_header.is_some() {
            return Err(WriteError::BadHost);
        }
        if !valid_host_value(val.as_str()) {
            return Err(WriteError::BadHost);
        }
        host_header = Some(val.as_str());
    }

    match (host_header, head.authority.as_ref()) {
        (Some(_), _) => Ok(None),
        (None, Some(auth)) => Ok(Some(auth.as_str())),
        (None, None) => Err(WriteError::BadHost),
    }
}

fn push_decimal_bytes(scratch: &mut BytesMut, mut value: u64) {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    loop {
        at -= 1;
        digits[at] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    scratch.put_slice(&digits[at..]);
}

fn push_hex_bytes(scratch: &mut BytesMut, mut value: usize) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut digits = [0u8; 16];
    let mut at = digits.len();
    loop {
        at -= 1;
        digits[at] = HEX[value & 0x0f];
        value >>= 4;
        if value == 0 {
            break;
        }
    }
    scratch.put_slice(&digits[at..]);
}

fn write_header_block(
    scratch: &mut BytesMut,
    headers: &HeaderList,
    extra_host: Option<&str>,
    content_length: Option<u64>,
    chunked: bool,
    connection: ConnectionMode,
) {
    if let Some(host) = extra_host {
        scratch.put_slice(b"host: ");
        scratch.put_slice(host.as_bytes());
        scratch.put_slice(b"\r\n");
    }
    for field in headers.iter() {
        scratch.put_slice(field.name.as_bytes());
        scratch.put_slice(b": ");
        scratch.put_slice(field.value.as_bytes());
        scratch.put_slice(b"\r\n");
    }
    if let Some(len) = content_length {
        scratch.put_slice(b"content-length: ");
        push_decimal_bytes(scratch, len);
        scratch.put_slice(b"\r\n");
    }
    if chunked {
        scratch.put_slice(b"transfer-encoding: chunked\r\n");
    }
    match connection {
        ConnectionMode::Close => scratch.put_slice(b"connection: close\r\n"),
        ConnectionMode::KeepAlive => scratch.put_slice(b"connection: keep-alive\r\n"),
        ConnectionMode::Unspecified => {}
    }
    scratch.put_slice(b"\r\n");
}

/// Encodes a fixed-length HTTP/1.1 request head into `scratch` and appends `body` pieces into
/// `out` with zero payload byte copies.
///
/// On error, leaves `scratch` and `out` untouched.
pub fn encode_request_fixed(
    head: &RequestHead,
    body: PieceChain,
    connection: ConnectionMode,
    scratch: &mut BytesMut,
    out: &mut PieceChain,
) -> Result<(), WriteError> {
    let extra_host = validate_request_head(head)?;
    prepare_encode_scratch(scratch);
    let start_len = scratch.len();

    scratch.put_slice(head.method.as_str().as_bytes());
    scratch.put_u8(b' ');
    scratch.put_slice(head.target.as_slice());
    scratch.put_slice(b" HTTP/1.1\r\n");
    let length = (!body.is_empty()).then_some(body.len_bytes() as u64);
    write_header_block(
        scratch,
        &head.headers,
        extra_host,
        length,
        false,
        connection,
    );

    let head_piece = finish_encode_scratch(scratch, start_len);
    out.push(head_piece);
    out.push_chain(body);
    Ok(())
}

/// Encodes a chunked HTTP/1.1 request head (`Transfer-Encoding: chunked`) into `scratch` and
/// pushes the frozen head [`Piece`] onto `out`.
pub fn encode_request_chunked_head(
    head: &RequestHead,
    connection: ConnectionMode,
    scratch: &mut BytesMut,
    out: &mut PieceChain,
) -> Result<(), WriteError> {
    let extra_host = validate_request_head(head)?;
    prepare_encode_scratch(scratch);
    let start_len = scratch.len();

    scratch.put_slice(head.method.as_str().as_bytes());
    scratch.put_u8(b' ');
    scratch.put_slice(head.target.as_slice());
    scratch.put_slice(b" HTTP/1.1\r\n");
    write_header_block(scratch, &head.headers, extra_host, None, true, connection);

    out.push(finish_encode_scratch(scratch, start_len));
    Ok(())
}

/// Encodes a fixed-length HTTP/1.1 response head into `scratch` and appends `body` pieces into
/// `out` with zero payload byte copies.
///
/// For `HEAD` requests (`is_head_request == true`), records `Content-Length` (when the status
/// allows a body) and suppresses the body bytes automatically.
pub fn encode_response_fixed(
    head: &ResponseHead,
    body: PieceChain,
    is_head_request: bool,
    connection: ConnectionMode,
    scratch: &mut BytesMut,
    out: &mut PieceChain,
) -> Result<(), WriteError> {
    if !(100..=599).contains(&head.status) {
        return Err(WriteError::BadStatus);
    }
    validate_outgoing_headers(&head.headers)?;
    let no_body_status = status_has_no_body(head.status);
    if no_body_status && !body.is_empty() {
        return Err(WriteError::BodyNotAllowed);
    }

    let mode = if head.status < 200 {
        ConnectionMode::Unspecified
    } else {
        connection
    };
    prepare_encode_scratch(scratch);
    let start_len = scratch.len();
    scratch.put_slice(b"HTTP/1.1 ");
    push_decimal_bytes(scratch, u64::from(head.status));
    scratch.put_u8(b' ');
    scratch.put_slice(reason_phrase(head.status).as_bytes());
    scratch.put_slice(b"\r\n");

    let length = (!no_body_status).then_some(body.len_bytes() as u64);
    write_header_block(scratch, &head.headers, None, length, false, mode);

    out.push(finish_encode_scratch(scratch, start_len));
    if !is_head_request && !no_body_status {
        out.push_chain(body);
    }
    Ok(())
}

/// Encodes a chunked HTTP/1.1 response head (`Transfer-Encoding: chunked`) into `scratch` and
/// pushes the frozen head [`Piece`] onto `out`.
pub fn encode_response_chunked_head(
    head: &ResponseHead,
    connection: ConnectionMode,
    scratch: &mut BytesMut,
    out: &mut PieceChain,
) -> Result<(), WriteError> {
    if !(100..=599).contains(&head.status) {
        return Err(WriteError::BadStatus);
    }
    if status_has_no_body(head.status) {
        return Err(WriteError::BodyNotAllowed);
    }
    validate_outgoing_headers(&head.headers)?;

    prepare_encode_scratch(scratch);
    let start_len = scratch.len();
    scratch.put_slice(b"HTTP/1.1 ");
    push_decimal_bytes(scratch, u64::from(head.status));
    scratch.put_u8(b' ');
    scratch.put_slice(reason_phrase(head.status).as_bytes());
    scratch.put_slice(b"\r\n");
    write_header_block(scratch, &head.headers, None, None, true, connection);

    out.push(finish_encode_scratch(scratch, start_len));
    Ok(())
}

/// Frames every non-empty segment in `pieces` as an HTTP/1.1 chunk (`<hex>\r\n<payload>\r\n`) into
/// `out` without copying any payload bytes.
pub fn encode_chunk(pieces: PieceChain, scratch: &mut BytesMut, out: &mut PieceChain) {
    if pieces.is_empty() {
        return;
    }
    static CRLF: Piece = Piece::from_static(b"\r\n");
    for piece in pieces.iter() {
        if piece.is_empty() {
            continue;
        }
        prepare_encode_scratch(scratch);
        let start_len = scratch.len();
        push_hex_bytes(scratch, piece.len());
        scratch.put_slice(b"\r\n");
        out.push(finish_encode_scratch(scratch, start_len));
        out.push(piece.clone());
        out.push(CRLF.clone());
    }
}

/// Encodes the terminating `0\r\n`, optional validated trailers, and final `\r\n` into `out`.
///
/// Rejects any forbidden RFC 9110 section 6.5.1 trailer header before writing anything.
pub fn encode_final_chunk_and_trailers(
    trailers: Option<&HeaderList>,
    scratch: &mut BytesMut,
    out: &mut PieceChain,
) -> Result<(), H1ParseError> {
    let Some(list) = trailers.filter(|l| !l.is_empty()) else {
        out.push(Piece::from_static(b"0\r\n\r\n"));
        return Ok(());
    };
    for field in list.iter() {
        if is_forbidden_trailer_header(&field.name) {
            return Err(H1ParseError::ForbiddenTrailerHeader);
        }
    }
    prepare_encode_scratch(scratch);
    let start_len = scratch.len();
    scratch.put_slice(b"0\r\n");
    for field in list.iter() {
        scratch.put_slice(field.name.as_bytes());
        scratch.put_slice(b": ");
        scratch.put_slice(field.value.as_bytes());
        scratch.put_slice(b"\r\n");
    }
    scratch.put_slice(b"\r\n");
    out.push(finish_encode_scratch(scratch, start_len));
    Ok(())
}

/// Appends an interim `HTTP/1.1 100 Continue\r\n\r\n` response piece with zero allocation.
#[inline]
pub fn encode_continue(out: &mut PieceChain) {
    out.push(Piece::from_static(b"HTTP/1.1 100 Continue\r\n\r\n"));
}

// ============================================================================
// Sans-IO H1ServerConn and H1ClientConn state machines
// ============================================================================

/// Error returned by [`H1ServerConn`] or [`H1ClientConn`] when an operation violates HTTP/1.1
/// connection state or wire-encoding rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H1ConnError {
    /// Underlying HTTP/1.1 header/framing encoder refused the message.
    Write(WriteError),
    /// Chunked transfer coding is forbidden on HTTP/1.0 responses (RFC 9112 section 6.1).
    ChunkedNotAllowedOnHttp10,
    /// Cannot start a new client request while a prior request/response exchange is in flight.
    RequestAlreadyInFlight,
    /// Connection was tainted by a parse error or EOF and cannot be reused.
    ConnectionTainted,
    /// Connection negotiated `Connection: close` and cannot carry another request.
    ConnectionClosed,
}

impl From<WriteError> for H1ConnError {
    #[inline]
    fn from(err: WriteError) -> Self {
        Self::Write(err)
    }
}

impl fmt::Display for H1ConnError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Write(err) => write!(f, "HTTP/1.1 write error: {err}"),
            Self::ChunkedNotAllowedOnHttp10 => {
                f.write_str("chunked transfer coding is not allowed on HTTP/1.0")
            }
            Self::RequestAlreadyInFlight => {
                f.write_str("cannot start a new request while one is already in flight")
            }
            Self::ConnectionTainted => {
                f.write_str("cannot start a request on a tainted HTTP/1.1 connection")
            }
            Self::ConnectionClosed => {
                f.write_str("cannot start a request on a closed HTTP/1.1 connection")
            }
        }
    }
}

impl Error for H1ConnError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Write(err) => Some(err),
            _ => None,
        }
    }
}

/// Pure sans-IO HTTP/1.1 server connection state machine tracking keep-alive, `100 Continue`,
/// `HEAD` body suppression, and vectored response framing.
#[derive(Debug)]
pub struct H1ServerConn {
    parser: H1RequestParser,
    keep_alive: bool,
    closing: bool,
    active_request: bool,
    current_is_head: bool,
    current_version: Version,
    head_scratch: BytesMut,
}

impl H1ServerConn {
    /// Creates a new server HTTP/1.1 connection state machine with validated `limits`.
    pub fn new(limits: H1Limits) -> Result<Self, H1LimitsError> {
        Ok(Self {
            parser: H1RequestParser::new(limits)?,
            keep_alive: true,
            closing: false,
            active_request: false,
            current_is_head: false,
            current_version: Version::Http11,
            head_scratch: BytesMut::with_capacity(H1_SCRATCH_CHUNK_SIZE),
        })
    }

    /// Returns a cleared [`HeaderList`] back to the underlying request parser for zero-allocation
    /// steady-state reuse.
    #[inline]
    pub fn recycle_headers(&mut self, headers: HeaderList) {
        self.parser.recycle_headers(headers);
    }

    /// Marks the connection to close after any in-flight response finishes.
    #[inline]
    pub fn mark_closing(&mut self) {
        self.closing = true;
        self.keep_alive = false;
    }

    /// Returns `true` when the connection may stay open for another request after the current
    /// exchange finishes.
    #[inline]
    pub const fn should_keep_alive(&self) -> bool {
        self.keep_alive && !self.closing
    }

    /// Returns `true` when no request is active and zero partial bytes are buffered.
    #[inline]
    pub fn is_idle(&self) -> bool {
        !self.active_request && self.parser.is_idle()
    }

    /// Returns `true` when zero partial request header or body bytes are buffered in the parser.
    #[inline]
    pub(crate) fn parser_is_idle(&self) -> bool {
        self.parser.is_idle()
    }

    /// Feeds incoming bytes into the request parser, updating connection persistence state.
    pub fn feed(&mut self, piece: &Piece) -> Result<(usize, H1RequestEvent), H1ParseError> {
        let res = self.parser.feed(piece);
        match &res {
            Ok((
                _,
                H1RequestEvent::Head {
                    head, keep_alive, ..
                },
            )) => {
                self.active_request = true;
                self.current_is_head = head.method == Method::Head;
                self.current_version = head.version;
                self.keep_alive = *keep_alive && !self.closing;
            }
            Err(_) => {
                self.mark_closing();
            }
            _ => {}
        }
        res
    }

    /// Appends `100 Continue` to `out`.
    #[inline]
    pub fn encode_continue(&self, out: &mut PieceChain) {
        encode_continue(out);
    }

    fn connection_mode(&self, force_close: bool) -> ConnectionMode {
        if force_close || !self.should_keep_alive() {
            ConnectionMode::Close
        } else if self.current_version == Version::Http10 {
            ConnectionMode::KeepAlive
        } else {
            ConnectionMode::Unspecified
        }
    }

    /// Encodes a fixed-length response. Interim `1xx` responses keep the active request open;
    /// final (`200..=599`) responses finish the active request.
    pub fn encode_response(
        &mut self,
        head: &ResponseHead,
        body: PieceChain,
        out: &mut PieceChain,
    ) -> Result<(), WriteError> {
        if head.close_connection && head.status >= 200 {
            self.mark_closing();
        }
        let mode = self.connection_mode(false);
        encode_response_fixed(
            head,
            body,
            self.current_is_head,
            mode,
            &mut self.head_scratch,
            out,
        )?;
        if head.status >= 200 {
            self.active_request = false;
            self.current_is_head = false;
        }
        Ok(())
    }

    /// Encodes a fixed-length response using explicit per-request `HEAD`, HTTP version, and
    /// keep-alive metadata so pipelined responses preserve each request's framing rules.
    pub(crate) fn encode_pipelined_response(
        &mut self,
        head: &ResponseHead,
        body: PieceChain,
        is_head_request: bool,
        request_version: Version,
        keep_alive: bool,
        out: &mut PieceChain,
    ) -> Result<(), WriteError> {
        if !keep_alive {
            self.mark_closing();
        }
        let mode = if !keep_alive {
            ConnectionMode::Close
        } else if request_version == Version::Http10 {
            ConnectionMode::KeepAlive
        } else {
            ConnectionMode::Unspecified
        };
        encode_response_fixed(
            head,
            body,
            is_head_request,
            mode,
            &mut self.head_scratch,
            out,
        )?;
        if head.status >= 200 {
            self.active_request = false;
        }
        Ok(())
    }

    /// Encodes a chunked response head (`Transfer-Encoding: chunked`) for a streaming response.
    ///
    /// Refuses HTTP/1.0 requests with [`H1ConnError::ChunkedNotAllowedOnHttp10`].
    pub fn encode_chunked_response_head(
        &mut self,
        head: &ResponseHead,
        out: &mut PieceChain,
    ) -> Result<(), H1ConnError> {
        if self.current_version == Version::Http10 {
            return Err(H1ConnError::ChunkedNotAllowedOnHttp10);
        }
        if head.close_connection {
            self.mark_closing();
        }
        let mode = self.connection_mode(false);
        encode_response_chunked_head(head, mode, &mut self.head_scratch, out)?;
        Ok(())
    }

    /// Encodes response body chunks (suppressed automatically when answering `HEAD`).
    pub fn encode_response_chunk(&mut self, pieces: PieceChain, out: &mut PieceChain) {
        if self.current_is_head {
            return;
        }
        encode_chunk(pieces, &mut self.head_scratch, out);
    }

    /// Encodes final chunk + optional validated trailers and finishes the active request.
    pub fn encode_response_trailers(
        &mut self,
        trailers: Option<&HeaderList>,
        out: &mut PieceChain,
    ) -> Result<(), H1ParseError> {
        if !self.current_is_head {
            encode_final_chunk_and_trailers(trailers, &mut self.head_scratch, out)?;
        }
        self.active_request = false;
        self.current_is_head = false;
        Ok(())
    }

    /// Encodes a validated [`ErrorReply`] (automatically suppressing body bytes on `HEAD` and
    /// forcing `Connection: close` when `force_close` is set).
    pub fn encode_error_reply(
        &mut self,
        reply: &ErrorReply,
        force_close: bool,
        out: &mut PieceChain,
    ) -> Result<(), WriteError> {
        if force_close {
            self.mark_closing();
        }
        let head = ResponseHead {
            close_connection: false,
            status: reply.status,
            version: Version::Http11,
            headers: reply.headers.clone(),
        };
        let mode = self.connection_mode(force_close);
        encode_response_fixed(
            &head,
            reply.body.clone(),
            self.current_is_head,
            mode,
            &mut self.head_scratch,
            out,
        )?;
        self.active_request = false;
        self.current_is_head = false;
        Ok(())
    }
}

/// Pure sans-IO HTTP/1.1 client connection state machine enforcing strict single-request-at-a-time
/// framing and clean-idle pooling eligibility.
#[derive(Debug)]
pub struct H1ClientConn {
    parser: H1ResponseParser,
    request_in_flight: bool,
    request_body_done: bool,
    response_complete: bool,
    response_keep_alive: bool,
    tainted: bool,
    head_scratch: BytesMut,
}

impl H1ClientConn {
    /// Creates a new client HTTP/1.1 connection state machine with validated `limits`.
    pub fn new(limits: H1Limits) -> Result<Self, H1LimitsError> {
        Ok(Self {
            parser: H1ResponseParser::new(limits)?,
            request_in_flight: false,
            request_body_done: true,
            response_complete: true,
            response_keep_alive: true,
            tainted: false,
            head_scratch: BytesMut::with_capacity(H1_SCRATCH_CHUNK_SIZE),
        })
    }

    /// Returns a cleared [`HeaderList`] back to the underlying response parser for zero-allocation
    /// steady-state reuse.
    #[inline]
    pub fn recycle_headers(&mut self, headers: HeaderList) {
        self.parser.recycle_headers(headers);
    }

    /// Marks this connection tainted so it can never be returned to an idle pool.
    #[inline]
    pub fn mark_tainted(&mut self) {
        self.tainted = true;
        self.response_keep_alive = false;
    }

    fn guard_can_start_request(&self) -> Result<(), H1ConnError> {
        if self.tainted {
            return Err(H1ConnError::ConnectionTainted);
        }
        if self.request_in_flight || !self.request_body_done || !self.response_complete {
            return Err(H1ConnError::RequestAlreadyInFlight);
        }
        if !self.response_keep_alive {
            return Err(H1ConnError::ConnectionClosed);
        }
        Ok(())
    }

    /// Starts a fixed-length request on this connection, encoding head + body into `out`.
    pub fn start_request_fixed(
        &mut self,
        head: &RequestHead,
        body: PieceChain,
        connection: ConnectionMode,
        out: &mut PieceChain,
    ) -> Result<(), H1ConnError> {
        self.guard_can_start_request()?;
        encode_request_fixed(head, body, connection, &mut self.head_scratch, out)?;
        self.parser
            .set_response_to_head(head.method == Method::Head);
        self.request_in_flight = true;
        self.request_body_done = true;
        self.response_complete = false;
        self.response_keep_alive = connection != ConnectionMode::Close;
        Ok(())
    }

    /// Starts a chunked streaming request on this connection, encoding its head into `out`.
    pub fn start_request_chunked(
        &mut self,
        head: &RequestHead,
        connection: ConnectionMode,
        out: &mut PieceChain,
    ) -> Result<(), H1ConnError> {
        self.guard_can_start_request()?;
        encode_request_chunked_head(head, connection, &mut self.head_scratch, out)?;
        self.parser
            .set_response_to_head(head.method == Method::Head);
        self.request_in_flight = true;
        self.request_body_done = false;
        self.response_complete = false;
        self.response_keep_alive = connection != ConnectionMode::Close;
        Ok(())
    }

    /// Encodes a body chunk for an active chunked request.
    #[inline]
    pub fn encode_request_chunk(&mut self, pieces: PieceChain, out: &mut PieceChain) {
        encode_chunk(pieces, &mut self.head_scratch, out);
    }

    /// Finishes an active chunked request with optional validated trailers.
    pub fn finish_request_chunked(
        &mut self,
        trailers: Option<&HeaderList>,
        out: &mut PieceChain,
    ) -> Result<(), H1ParseError> {
        encode_final_chunk_and_trailers(trailers, &mut self.head_scratch, out)?;
        self.request_body_done = true;
        Ok(())
    }

    /// Feeds incoming response bytes into the response parser.
    pub fn feed_response(
        &mut self,
        piece: &Piece,
    ) -> Result<(usize, H1ResponseEvent), H1ParseError> {
        let res = self.parser.feed(piece);
        match &res {
            Ok((
                _,
                H1ResponseEvent::Head {
                    keep_alive,
                    end_stream,
                    framing,
                    ..
                },
            )) => {
                if !keep_alive || *framing == ResponseBodyFraming::ReadToClose {
                    self.response_keep_alive = false;
                }
                if *end_stream {
                    self.response_complete = true;
                    self.request_in_flight = false;
                }
            }
            Ok((
                _,
                H1ResponseEvent::BodyPiece {
                    end_stream: true, ..
                },
            ))
            | Ok((_, H1ResponseEvent::Complete { .. })) => {
                self.response_complete = true;
                self.request_in_flight = false;
            }
            Err(_) => {
                self.mark_tainted();
            }
            _ => {}
        }
        res
    }

    /// Signals transport EOF to the response parser and taints the connection.
    pub fn on_eof(&mut self, close_kind: TlsCloseKind) -> Result<H1ResponseEvent, H1ParseError> {
        self.mark_tainted();
        let res = self.parser.eof(close_kind);
        if res.is_ok() {
            self.response_complete = true;
            self.request_in_flight = false;
        }
        res
    }

    /// Returns `true` if and only if this connection is eligible for safe keep-alive pooling:
    /// not tainted, request body finished, response framing completed cleanly, `keep_alive`
    /// negotiated, parser idle, and zero unexpected unread bytes remain in the caller's read buffer.
    #[inline]
    pub fn is_clean_idle(&self, unread_buf_empty: bool) -> bool {
        !self.tainted
            && !self.request_in_flight
            && self.request_body_done
            && self.response_complete
            && self.response_keep_alive
            && self.parser.is_idle()
            && unread_buf_empty
    }
}

#[cfg(test)]
#[path = "../../tests/unit/proto/h1.rs"]
mod tests;
