//! RFC 9113 HTTP/2 binary frame codec: incremental split-invariant parser and zero-copy vectored
//! [`PieceChain`] encoder.
//!
//! [`FrameParser`] operates on immutable [`Piece`] slices, extracts payload slices zero-copy when
//! contiguous, enforces `local_max_frame_size`, skips unknown extension frames outside header
//! blocks, and enforces the modal `CONTINUATION` lock (refusing any interleaved frame type or
//! mismatched `stream_id` with `PROTOCOL_ERROR`, and refusing excess `CONTINUATION` frames or
//! header block bytes).
//!
//! [`FrameEncoder`] writes 9-byte headers and small control payloads into a reusable `BytesMut`
//! scratch buffer and appends body/header payload [`Piece`]s directly to a [`PieceChain`] without
//! copying payload bytes.

use std::error::Error;
use std::fmt;

use bytes::{BufMut, BytesMut};

use crate::error::ProtocolError;
use crate::piece::{BufferPool, Piece, PieceChain};

/// Exact 24-byte HTTP/2 client connection preface (RFC 9113 section 3.4).
pub const CLIENT_PREFACE: &[u8; 24] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";

/// Fixed 9-byte HTTP/2 frame header size.
pub const FRAME_HEADER_LEN: usize = 9;

/// Minimum and default RFC 9113 `SETTINGS_MAX_FRAME_SIZE` (16 KiB).
pub const DEFAULT_MAX_FRAME_SIZE: u32 = 16_384;

/// Maximum RFC 9113 `SETTINGS_MAX_FRAME_SIZE` (`2^24 - 1`).
pub const MAX_MAX_FRAME_SIZE: u32 = 16_777_215;

/// Largest valid 31-bit HTTP/2 stream identifier (`2^31 - 1`).
pub const MAX_STREAM_ID: u32 = (1 << 31) - 1;

/// Default maximum consecutive `CONTINUATION` frames allowed per header block.
pub const DEFAULT_MAX_CONTINUATION_FRAMES: usize = 16;

/// Default maximum accumulated header block bytes across `HEADERS` + `CONTINUATION` frames.
pub const DEFAULT_MAX_HEADER_BLOCK_BYTES: usize = 64 * 1024;

/// Pre-encoded 9-byte `SETTINGS` ACK frame (`length=0, type=0x4, flags=0x1, stream_id=0`).
const SETTINGS_ACK_BYTES: &[u8; 9] = &[0, 0, 0, 0x4, 0x1, 0, 0, 0, 0];

/// Standard RFC 9113 section 6 HTTP/2 frame type identifiers.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FrameType {
    Data = 0x0,
    Headers = 0x1,
    Priority = 0x2,
    RstStream = 0x3,
    Settings = 0x4,
    PushPromise = 0x5,
    Ping = 0x6,
    GoAway = 0x7,
    WindowUpdate = 0x8,
    Continuation = 0x9,
}

impl FrameType {
    /// Decodes a standard RFC 9113 [`FrameType`] from its 8-bit wire type byte.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0x0 => Some(Self::Data),
            0x1 => Some(Self::Headers),
            0x2 => Some(Self::Priority),
            0x3 => Some(Self::RstStream),
            0x4 => Some(Self::Settings),
            0x5 => Some(Self::PushPromise),
            0x6 => Some(Self::Ping),
            0x7 => Some(Self::GoAway),
            0x8 => Some(Self::WindowUpdate),
            0x9 => Some(Self::Continuation),
            _ => None,
        }
    }
}

/// RFC 9113 frame flag bitmask wrapper with named flag constants.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FrameFlags(pub u8);

impl FrameFlags {
    /// No flags set.
    pub const EMPTY: u8 = 0x0;
    /// `END_STREAM` on `DATA` and `HEADERS`.
    pub const END_STREAM: u8 = 0x1;
    /// `ACK` on `SETTINGS` and `PING`.
    pub const ACK: u8 = 0x1;
    /// `END_HEADERS` on `HEADERS`, `PUSH_PROMISE`, and `CONTINUATION`.
    pub const END_HEADERS: u8 = 0x4;
    /// `PADDED` on `DATA`, `HEADERS`, and `PUSH_PROMISE`.
    pub const PADDED: u8 = 0x8;
    /// `PRIORITY` on `HEADERS`.
    pub const PRIORITY: u8 = 0x20;

    /// Returns `true` when all bits in `mask` are set.
    #[inline]
    pub const fn contains(self, mask: u8) -> bool {
        (self.0 & mask) == mask
    }

    /// Returns `true` when `END_STREAM` (`0x1`) is set.
    #[inline]
    pub const fn is_end_stream(self) -> bool {
        self.contains(Self::END_STREAM)
    }

    /// Returns `true` when `ACK` (`0x1`) is set.
    #[inline]
    pub const fn is_ack(self) -> bool {
        self.contains(Self::ACK)
    }

    /// Returns `true` when `END_HEADERS` (`0x4`) is set.
    #[inline]
    pub const fn is_end_headers(self) -> bool {
        self.contains(Self::END_HEADERS)
    }

    /// Returns `true` when `PADDED` (`0x8`) is set.
    #[inline]
    pub const fn is_padded(self) -> bool {
        self.contains(Self::PADDED)
    }

    /// Returns `true` when `PRIORITY` (`0x20`) is set.
    #[inline]
    pub const fn is_priority(self) -> bool {
        self.contains(Self::PRIORITY)
    }
}

/// RFC 9113 section 7 HTTP/2 32-bit error codes.
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H2ErrorCode {
    NoError = 0x0,
    ProtocolError = 0x1,
    InternalError = 0x2,
    FlowControlError = 0x3,
    SettingsTimeout = 0x4,
    StreamClosed = 0x5,
    FrameSizeError = 0x6,
    RefusedStream = 0x7,
    Cancel = 0x8,
    CompressionError = 0x9,
    ConnectError = 0xa,
    EnhanceYourCalm = 0xb,
    InadequateSecurity = 0xc,
    Http11Required = 0xd,
}

impl H2ErrorCode {
    /// Decodes a standard RFC 9113 [`H2ErrorCode`] from its 32-bit wire value.
    #[inline]
    pub const fn from_u32(code: u32) -> Option<Self> {
        match code {
            0x0 => Some(Self::NoError),
            0x1 => Some(Self::ProtocolError),
            0x2 => Some(Self::InternalError),
            0x3 => Some(Self::FlowControlError),
            0x4 => Some(Self::SettingsTimeout),
            0x5 => Some(Self::StreamClosed),
            0x6 => Some(Self::FrameSizeError),
            0x7 => Some(Self::RefusedStream),
            0x8 => Some(Self::Cancel),
            0x9 => Some(Self::CompressionError),
            0xa => Some(Self::ConnectError),
            0xb => Some(Self::EnhanceYourCalm),
            0xc => Some(Self::InadequateSecurity),
            0xd => Some(Self::Http11Required),
            _ => None,
        }
    }

    /// Converts this HTTP/2 wire error code into a crate-level [`ProtocolError`].
    #[inline]
    pub const fn to_protocol_error(self) -> ProtocolError {
        match self {
            Self::NoError => ProtocolError::NoError,
            Self::ProtocolError => ProtocolError::ProtocolViolation,
            Self::InternalError => ProtocolError::InternalError,
            Self::FlowControlError => ProtocolError::FlowControlError,
            Self::SettingsTimeout => ProtocolError::SettingsTimeout,
            Self::StreamClosed => ProtocolError::StreamClosed,
            Self::FrameSizeError => ProtocolError::FrameSizeError,
            Self::RefusedStream => ProtocolError::RefusedStream,
            Self::Cancel => ProtocolError::Canceled,
            Self::CompressionError => ProtocolError::CompressionError,
            Self::ConnectError => ProtocolError::ConnectError,
            Self::EnhanceYourCalm => ProtocolError::EnhanceYourCalm,
            Self::InadequateSecurity => ProtocolError::InadequateSecurity,
            Self::Http11Required => ProtocolError::Http11Required,
        }
    }

    /// Maps a crate-level [`ProtocolError`] to its RFC 9113 [`H2ErrorCode`].
    #[inline]
    pub const fn from_protocol_error(err: ProtocolError) -> Self {
        match Self::from_u32(err.h2_code()) {
            Some(code) => code,
            None => Self::ProtocolError,
        }
    }
}

impl fmt::Display for H2ErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}(0x{:x})", *self as u32)
    }
}

impl Error for H2ErrorCode {}

/// Standard RFC 9113 section 6.5.2 HTTP/2 `SETTINGS` parameter identifiers.
#[repr(u16)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SettingId {
    HeaderTableSize = 0x1,
    EnablePush = 0x2,
    MaxConcurrentStreams = 0x3,
    InitialWindowSize = 0x4,
    MaxFrameSize = 0x5,
    MaxHeaderListSize = 0x6,
}

impl SettingId {
    /// Decodes a standard RFC 9113 [`SettingId`] from its 16-bit wire identifier.
    #[inline]
    pub const fn from_u16(raw: u16) -> Option<Self> {
        match raw {
            0x1 => Some(Self::HeaderTableSize),
            0x2 => Some(Self::EnablePush),
            0x3 => Some(Self::MaxConcurrentStreams),
            0x4 => Some(Self::InitialWindowSize),
            0x5 => Some(Self::MaxFrameSize),
            0x6 => Some(Self::MaxHeaderListSize),
            _ => None,
        }
    }
}

/// One raw 6-byte `(id, value)` entry inside a `SETTINGS` frame.
///
/// Unknown identifiers are preserved here so callers can ignore them per RFC 9113 section 6.5.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Setting {
    pub id: u16,
    pub value: u32,
}

impl Setting {
    /// Constructs a [`Setting`] for a known [`SettingId`].
    #[inline]
    pub const fn known(id: SettingId, value: u32) -> Self {
        Self {
            id: id as u16,
            value,
        }
    }

    /// Returns the decoded [`SettingId`] if this setting is defined in RFC 9113.
    #[inline]
    pub const fn known_id(self) -> Option<SettingId> {
        SettingId::from_u16(self.id)
    }
}

/// Decoded 9-byte HTTP/2 binary frame header (RFC 9113 section 4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHeader {
    /// 24-bit payload length in bytes.
    pub length: u32,
    /// 8-bit frame type byte.
    pub frame_type: u8,
    /// 8-bit flags field.
    pub flags: u8,
    /// 31-bit stream identifier (reserved MSB always cleared).
    pub stream_id: u32,
}

impl FrameHeader {
    /// Decodes a 9-byte big-endian frame header, masking off the reserved MSB of `stream_id`.
    #[inline]
    pub const fn decode(raw: [u8; FRAME_HEADER_LEN]) -> Self {
        let length = ((raw[0] as u32) << 16) | ((raw[1] as u32) << 8) | (raw[2] as u32);
        let frame_type = raw[3];
        let flags = raw[4];
        let stream_id = u32::from_be_bytes([raw[5], raw[6], raw[7], raw[8]]) & MAX_STREAM_ID;
        Self {
            length,
            frame_type,
            flags,
            stream_id,
        }
    }

    /// Encodes this header into its 9-byte big-endian wire representation (clearing the reserved
    /// MSB of `stream_id` and truncating `length` to 24 bits).
    #[inline]
    pub const fn encode(self) -> [u8; FRAME_HEADER_LEN] {
        let sid = (self.stream_id & MAX_STREAM_ID).to_be_bytes();
        [
            ((self.length >> 16) & 0xff) as u8,
            ((self.length >> 8) & 0xff) as u8,
            (self.length & 0xff) as u8,
            self.frame_type,
            self.flags,
            sid[0],
            sid[1],
            sid[2],
            sid[3],
        ]
    }

    /// Returns the standard [`FrameType`], or `None` for an unknown extension frame type.
    #[inline]
    pub const fn kind(self) -> Option<FrameType> {
        FrameType::from_u8(self.frame_type)
    }

    /// Returns the flags wrapped as [`FrameFlags`].
    #[inline]
    pub const fn frame_flags(self) -> FrameFlags {
        FrameFlags(self.flags)
    }
}

/// Deprecated RFC 7540 / RFC 9113 section 6.3 priority fields carried on `PRIORITY` and
/// `HEADERS(PRIORITY)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrioritySpec {
    pub exclusive: bool,
    pub stream_dependency: u32,
    pub weight: u8,
}

impl PrioritySpec {
    /// Decodes 5 bytes of priority metadata.
    #[inline]
    pub const fn decode(raw: [u8; 5]) -> Self {
        let dep_raw = u32::from_be_bytes([raw[0], raw[1], raw[2], raw[3]]);
        Self {
            exclusive: (dep_raw & 0x8000_0000) != 0,
            stream_dependency: dep_raw & MAX_STREAM_ID,
            weight: raw[4],
        }
    }

    /// Encodes this priority metadata into 5 wire bytes.
    #[inline]
    pub const fn encode(self) -> [u8; 5] {
        let dep =
            (self.stream_dependency & MAX_STREAM_ID) | if self.exclusive { 0x8000_0000 } else { 0 };
        let b = dep.to_be_bytes();
        [b[0], b[1], b[2], b[3], self.weight]
    }
}

/// A decoded HTTP/2 wire frame with zero-copy [`Piece`] payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Frame {
    /// `DATA` (0x0). `pad_len` is `Some(p)` when `PADDED` was set (consuming `1 + p` flow-control
    /// bytes in addition to `payload.len()`).
    Data {
        stream_id: u32,
        end_stream: bool,
        pad_len: Option<u8>,
        payload: Piece,
    },
    /// `HEADERS` (0x1).
    Headers {
        stream_id: u32,
        end_stream: bool,
        end_headers: bool,
        priority: Option<PrioritySpec>,
        header_block_fragment: Piece,
    },
    /// `PRIORITY` (0x2).
    Priority { stream_id: u32, spec: PrioritySpec },
    /// `RST_STREAM` (0x3).
    RstStream { stream_id: u32, error_code: u32 },
    /// `SETTINGS` (0x4).
    Settings { ack: bool, entries: Vec<Setting> },
    /// `PUSH_PROMISE` (0x5).
    PushPromise {
        stream_id: u32,
        end_headers: bool,
        promised_stream_id: u32,
        header_block_fragment: Piece,
    },
    /// `PING` (0x6).
    Ping { ack: bool, opaque: [u8; 8] },
    /// `GOAWAY` (0x7).
    GoAway {
        last_stream_id: u32,
        error_code: u32,
        debug_data: Piece,
    },
    /// `WINDOW_UPDATE` (0x8).
    WindowUpdate { stream_id: u32, increment: u32 },
    /// `CONTINUATION` (0x9).
    Continuation {
        stream_id: u32,
        end_headers: bool,
        header_block_fragment: Piece,
    },
    /// Unknown extension frame skipped per RFC 9113 section 4.1 (only outside `CONTINUATION`).
    Unknown { header: FrameHeader },
}

impl Frame {
    /// Returns the total flow-controlled byte count (`payload.len() + padding_bytes`) for a `DATA`
    /// frame, or `0` for non-`DATA` frames.
    #[inline]
    pub fn data_flow_controlled_len(&self) -> u32 {
        match self {
            Self::Data {
                pad_len, payload, ..
            } => {
                let pad_bytes = match pad_len {
                    Some(p) => 1u32 + u32::from(*p),
                    None => 0u32,
                };
                (payload.len() as u32).saturating_add(pad_bytes)
            }
            _ => 0,
        }
    }

    /// Returns the non-payload padding overhead (`1 + pad_len` if `PADDED`, else `0`) for a `DATA`
    /// frame, or `0` for non-`DATA` frames.
    #[inline]
    pub fn data_padding_bytes(&self) -> u32 {
        match self {
            Self::Data {
                pad_len: Some(p), ..
            } => 1u32 + u32::from(*p),
            _ => 0,
        }
    }
}

/// Configuration validation error for [`FrameParserConfig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameConfigError {
    /// `local_max_frame_size` must be in `16_384..=16_777_215`.
    InvalidMaxFrameSize(u32),
    /// `max_header_block_bytes` must be positive.
    ZeroMaxHeaderBlockBytes,
}

impl fmt::Display for FrameConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidMaxFrameSize(v) => write!(
                f,
                "local_max_frame_size must be in {DEFAULT_MAX_FRAME_SIZE}..={MAX_MAX_FRAME_SIZE}, got {v}"
            ),
            Self::ZeroMaxHeaderBlockBytes => {
                f.write_str("max_header_block_bytes must be > 0, got 0")
            }
        }
    }
}

impl Error for FrameConfigError {}

/// Caller-configurable parser limits for [`FrameParser`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameParserConfig {
    /// Maximum accepted frame payload length (`16_384..=16_777_215`).
    pub local_max_frame_size: u32,
    /// Maximum `CONTINUATION` frames allowed following a single `HEADERS` or `PUSH_PROMISE` frame.
    pub max_continuation_frames: usize,
    /// Maximum accumulated header block bytes across a `HEADERS`/`PUSH_PROMISE` + `CONTINUATION`
    /// sequence.
    pub max_header_block_bytes: usize,
}

impl Default for FrameParserConfig {
    fn default() -> Self {
        Self {
            local_max_frame_size: DEFAULT_MAX_FRAME_SIZE,
            max_continuation_frames: DEFAULT_MAX_CONTINUATION_FRAMES,
            max_header_block_bytes: DEFAULT_MAX_HEADER_BLOCK_BYTES,
        }
    }
}

impl FrameParserConfig {
    /// Validates all configuration bounds at entry.
    pub fn validate(&self) -> Result<(), FrameConfigError> {
        if !(DEFAULT_MAX_FRAME_SIZE..=MAX_MAX_FRAME_SIZE).contains(&self.local_max_frame_size) {
            return Err(FrameConfigError::InvalidMaxFrameSize(
                self.local_max_frame_size,
            ));
        }
        if self.max_header_block_bytes == 0 {
            return Err(FrameConfigError::ZeroMaxHeaderBlockBytes);
        }
        Ok(())
    }
}

/// Specific reason [`FrameParser`] rejected a frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameParseErrorKind {
    /// Frame `length` exceeded `local_max_frame_size`.
    FrameTooLarge { length: u32, max: u32 },
    /// Frame required a non-zero `stream_id` but carried `0`.
    ZeroStreamId { frame_type: u8 },
    /// Frame required `stream_id == 0` but carried a non-zero stream ID.
    NonZeroStreamId { frame_type: u8, stream_id: u32 },
    /// Fixed-length or structured frame carried an invalid payload length.
    InvalidFrameSize { frame_type: u8, length: u32 },
    /// Padding length exceeded the available payload bytes.
    PaddingTooLarge { pad_len: u8, available: usize },
    /// Received `CONTINUATION` when no header block was open.
    UnexpectedContinuation { stream_id: u32 },
    /// Received a non-`CONTINUATION` frame while an incomplete header block was open.
    ContinuationExpected {
        expected_stream_id: u32,
        got_type: u8,
    },
    /// Received a `CONTINUATION` frame for a different stream than the open header block.
    ContinuationStreamMismatch { expected: u32, got: u32 },
    /// Exceeded `max_continuation_frames` in a single header block.
    TooManyContinuations { count: usize, max: usize },
    /// Accumulated header block bytes exceeded `max_header_block_bytes`.
    HeaderBlockTooLarge { size: usize, max: usize },
}

/// Error returned by [`FrameParser::next_frame`].
///
/// When `stream_id` is `None`, the error is a connection error and the parser enters a latched
/// failed state. When `stream_id` is `Some(id)` (e.g., RFC 9113 section 6.3 `PRIORITY` with length
/// != 5), the error is scoped to that stream and the parser stays synchronized for subsequent
/// frames.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameParseError {
    pub code: H2ErrorCode,
    pub stream_id: Option<u32>,
    pub kind: FrameParseErrorKind,
}

impl FrameParseError {
    #[inline]
    const fn connection(code: H2ErrorCode, kind: FrameParseErrorKind) -> Self {
        Self {
            code,
            stream_id: None,
            kind,
        }
    }

    #[inline]
    const fn stream(code: H2ErrorCode, stream_id: u32, kind: FrameParseErrorKind) -> Self {
        Self {
            code,
            stream_id: Some(stream_id),
            kind,
        }
    }
}

impl fmt::Display for FrameParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.stream_id {
            Some(sid) => write!(
                f,
                "H2 stream {sid} frame error ({}): {:?}",
                self.code, self.kind
            ),
            None => write!(
                f,
                "H2 connection frame error ({}): {:?}",
                self.code, self.kind
            ),
        }
    }
}

impl Error for FrameParseError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ContinuationLock {
    stream_id: u32,
    count: usize,
    accumulated_bytes: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParserState {
    ReadingHeader {
        buf: [u8; FRAME_HEADER_LEN],
        filled: usize,
    },
    ReadingPayload {
        header: FrameHeader,
        remaining: usize,
    },
    SkippingUnknown {
        header: FrameHeader,
        remaining: usize,
    },
    SkippingBadPriority {
        header: FrameHeader,
        remaining: usize,
    },
    Failed(FrameParseError),
}

/// Incremental, split-invariant, zero-copy RFC 9113 binary frame parser.
///
/// Feeding any valid or malformed byte stream in one contiguous [`Piece`], byte-by-byte, or in
/// arbitrary chunks yields identical [`Frame`] values or the identical [`FrameParseError`] at the
/// exact same [`bytes_consumed`](Self::bytes_consumed) offset.
#[derive(Debug)]
pub struct FrameParser {
    local_max_frame_size: u32,
    max_continuation_frames: usize,
    max_header_block_bytes: usize,
    pending: PieceChain,
    payload_buf: BytesMut,
    state: ParserState,
    continuation: Option<ContinuationLock>,
    bytes_consumed: u64,
}

impl FrameParser {
    /// Constructs a new parser after validating `config`.
    pub fn new(config: FrameParserConfig) -> Result<Self, FrameConfigError> {
        config.validate()?;
        Ok(Self {
            local_max_frame_size: config.local_max_frame_size,
            max_continuation_frames: config.max_continuation_frames,
            max_header_block_bytes: config.max_header_block_bytes,
            pending: PieceChain::empty(),
            payload_buf: BytesMut::new(),
            state: ParserState::ReadingHeader {
                buf: [0u8; FRAME_HEADER_LEN],
                filled: 0,
            },
            continuation: None,
            bytes_consumed: 0,
        })
    }

    /// Updates `local_max_frame_size` after a peer acknowledges a new `SETTINGS_MAX_FRAME_SIZE`.
    pub fn set_local_max_frame_size(&mut self, new_max: u32) -> Result<(), FrameConfigError> {
        if !(DEFAULT_MAX_FRAME_SIZE..=MAX_MAX_FRAME_SIZE).contains(&new_max) {
            return Err(FrameConfigError::InvalidMaxFrameSize(new_max));
        }
        self.local_max_frame_size = new_max;
        Ok(())
    }

    /// Returns the currently active `local_max_frame_size`.
    #[inline]
    pub const fn local_max_frame_size(&self) -> u32 {
        self.local_max_frame_size
    }

    /// Returns the exact number of wire bytes consumed by the parser so far.
    #[inline]
    pub const fn bytes_consumed(&self) -> u64 {
        self.bytes_consumed
    }

    /// Returns `true` when the parser is currently inside an incomplete `HEADERS`/`PUSH_PROMISE`
    /// block awaiting `CONTINUATION` frames.
    #[inline]
    pub const fn is_reading_continuation(&self) -> bool {
        self.continuation.is_some()
    }

    /// Returns the stream ID that currently holds the `CONTINUATION` modal lock, if any.
    #[inline]
    pub const fn continuation_stream_id(&self) -> Option<u32> {
        match self.continuation {
            Some(lock) => Some(lock.stream_id),
            None => None,
        }
    }

    /// Returns the number of unparsed bytes currently buffered in the pending queue.
    #[inline]
    pub const fn pending_bytes(&self) -> usize {
        self.pending.len_bytes()
    }

    /// Appends an incoming wire [`Piece`] to the parser's pending input chain.
    #[inline]
    pub fn push(&mut self, piece: Piece) {
        self.pending.push(piece);
    }

    /// Parses and returns the next complete [`Frame`], or `Ok(None)` if more input bytes are
    /// needed.
    pub fn next_frame(&mut self) -> Result<Option<Frame>, FrameParseError> {
        loop {
            match self.state {
                ParserState::Failed(err) => return Err(err),
                ParserState::ReadingHeader {
                    mut buf,
                    mut filled,
                } => {
                    if self.pending.is_empty() {
                        return Ok(None);
                    }
                    let need = FRAME_HEADER_LEN - filled;
                    let taken = self.copy_from_pending(&mut buf[filled..filled + need]);
                    filled += taken;
                    self.bytes_consumed += taken as u64;
                    if filled < FRAME_HEADER_LEN {
                        self.state = ParserState::ReadingHeader { buf, filled };
                        return Ok(None);
                    }
                    let header = FrameHeader::decode(buf);
                    if let Err(err) = self.validate_header(header) {
                        self.state = ParserState::Failed(err);
                        return Err(err);
                    }
                    let len = header.length as usize;
                    match header.kind() {
                        None => {
                            if len == 0 {
                                self.reset_to_header();
                                return Ok(Some(Frame::Unknown { header }));
                            }
                            self.state = ParserState::SkippingUnknown {
                                header,
                                remaining: len,
                            };
                        }
                        Some(FrameType::Priority) if len != 5 => {
                            if len == 0 {
                                self.reset_to_header();
                                return Err(FrameParseError::stream(
                                    H2ErrorCode::FrameSizeError,
                                    header.stream_id,
                                    FrameParseErrorKind::InvalidFrameSize {
                                        frame_type: header.frame_type,
                                        length: header.length,
                                    },
                                ));
                            }
                            self.state = ParserState::SkippingBadPriority {
                                header,
                                remaining: len,
                            };
                        }
                        Some(_) => {
                            if len == 0 {
                                let frame = self.finish_frame(header, Piece::default())?;
                                return Ok(Some(frame));
                            }
                            self.state = ParserState::ReadingPayload {
                                header,
                                remaining: len,
                            };
                        }
                    }
                }
                ParserState::SkippingUnknown {
                    header,
                    mut remaining,
                } => {
                    let avail = self.pending.len_bytes();
                    if avail == 0 {
                        return Ok(None);
                    }
                    let skip = avail.min(remaining);
                    self.pending.advance(skip);
                    self.bytes_consumed += skip as u64;
                    remaining -= skip;
                    if remaining == 0 {
                        self.reset_to_header();
                        return Ok(Some(Frame::Unknown { header }));
                    }
                    self.state = ParserState::SkippingUnknown { header, remaining };
                    return Ok(None);
                }
                ParserState::SkippingBadPriority {
                    header,
                    mut remaining,
                } => {
                    let avail = self.pending.len_bytes();
                    if avail == 0 {
                        return Ok(None);
                    }
                    let skip = avail.min(remaining);
                    self.pending.advance(skip);
                    self.bytes_consumed += skip as u64;
                    remaining -= skip;
                    if remaining == 0 {
                        self.reset_to_header();
                        return Err(FrameParseError::stream(
                            H2ErrorCode::FrameSizeError,
                            header.stream_id,
                            FrameParseErrorKind::InvalidFrameSize {
                                frame_type: header.frame_type,
                                length: header.length,
                            },
                        ));
                    }
                    self.state = ParserState::SkippingBadPriority { header, remaining };
                    return Ok(None);
                }
                ParserState::ReadingPayload {
                    header,
                    mut remaining,
                } => {
                    if self.pending.is_empty() {
                        return Ok(None);
                    }
                    // Zero-copy fast path: entire payload lies inside the front `Piece`.
                    if self.payload_buf.is_empty()
                        && let Some(front) = self.pending.iter().next()
                        && front.len() >= remaining
                    {
                        let taken = self.pending.take_prefix(remaining);
                        self.bytes_consumed += remaining as u64;
                        let payload = taken
                            .iter()
                            .next()
                            .expect("non-empty prefix must contain a piece")
                            .clone();
                        let frame = self.finish_frame(header, payload)?;
                        return Ok(Some(frame));
                    }

                    // Split path: copy arriving fragments into reusable `payload_buf`.
                    let to_take = self.pending.len_bytes().min(remaining);
                    if self.payload_buf.is_empty() {
                        let _ = self.payload_buf.try_reclaim(header.length as usize);
                        if self.payload_buf.capacity() < header.length as usize {
                            self.payload_buf
                                .reserve(header.length as usize - self.payload_buf.len());
                        }
                    }
                    let prefix = self.pending.take_prefix(to_take);
                    for seg in prefix.iter() {
                        self.payload_buf.put_slice(seg.as_slice());
                    }
                    self.bytes_consumed += to_take as u64;
                    remaining -= to_take;
                    if remaining > 0 {
                        self.state = ParserState::ReadingPayload { header, remaining };
                        return Ok(None);
                    }
                    let payload = Piece::from_bytes(self.payload_buf.split().freeze());
                    let frame = self.finish_frame(header, payload)?;
                    return Ok(Some(frame));
                }
            }
        }
    }

    #[inline]
    fn reset_to_header(&mut self) {
        self.state = ParserState::ReadingHeader {
            buf: [0u8; FRAME_HEADER_LEN],
            filled: 0,
        };
    }

    /// Copies up to `dst.len()` bytes from `self.pending` into `dst`, advancing `self.pending`.
    fn copy_from_pending(&mut self, dst: &mut [u8]) -> usize {
        let to_copy = dst.len().min(self.pending.len_bytes());
        if to_copy == 0 {
            return 0;
        }
        let prefix = self.pending.take_prefix(to_copy);
        let mut offset = 0usize;
        for seg in prefix.iter() {
            let s = seg.as_slice();
            dst[offset..offset + s.len()].copy_from_slice(s);
            offset += s.len();
        }
        to_copy
    }

    /// Validates header-level invariants immediately upon reading the 9th header byte so errors
    /// fire at the exact same wire offset regardless of chunk boundaries.
    fn validate_header(&mut self, header: FrameHeader) -> Result<(), FrameParseError> {
        if header.length > self.local_max_frame_size {
            return Err(FrameParseError::connection(
                H2ErrorCode::FrameSizeError,
                FrameParseErrorKind::FrameTooLarge {
                    length: header.length,
                    max: self.local_max_frame_size,
                },
            ));
        }

        // Enforce modal CONTINUATION lock (RFC 9113 section 6.10).
        if let Some(lock) = &mut self.continuation {
            if header.frame_type != FrameType::Continuation as u8 {
                return Err(FrameParseError::connection(
                    H2ErrorCode::ProtocolError,
                    FrameParseErrorKind::ContinuationExpected {
                        expected_stream_id: lock.stream_id,
                        got_type: header.frame_type,
                    },
                ));
            }
            if header.stream_id != lock.stream_id {
                return Err(FrameParseError::connection(
                    H2ErrorCode::ProtocolError,
                    FrameParseErrorKind::ContinuationStreamMismatch {
                        expected: lock.stream_id,
                        got: header.stream_id,
                    },
                ));
            }
            lock.count += 1;
            if lock.count > self.max_continuation_frames {
                return Err(FrameParseError::connection(
                    H2ErrorCode::EnhanceYourCalm,
                    FrameParseErrorKind::TooManyContinuations {
                        count: lock.count,
                        max: self.max_continuation_frames,
                    },
                ));
            }
            let new_total = lock
                .accumulated_bytes
                .saturating_add(header.length as usize);
            if new_total > self.max_header_block_bytes {
                return Err(FrameParseError::connection(
                    H2ErrorCode::EnhanceYourCalm,
                    FrameParseErrorKind::HeaderBlockTooLarge {
                        size: new_total,
                        max: self.max_header_block_bytes,
                    },
                ));
            }
            lock.accumulated_bytes = new_total;
        } else if header.frame_type == FrameType::Continuation as u8 {
            return Err(FrameParseError::connection(
                H2ErrorCode::ProtocolError,
                FrameParseErrorKind::UnexpectedContinuation {
                    stream_id: header.stream_id,
                },
            ));
        }

        let Some(kind) = header.kind() else {
            return Ok(());
        };
        let flags = header.frame_flags();

        match kind {
            FrameType::Data
            | FrameType::Headers
            | FrameType::Priority
            | FrameType::RstStream
            | FrameType::PushPromise
            | FrameType::Continuation => {
                if header.stream_id == 0 {
                    return Err(FrameParseError::connection(
                        H2ErrorCode::ProtocolError,
                        FrameParseErrorKind::ZeroStreamId {
                            frame_type: header.frame_type,
                        },
                    ));
                }
            }
            FrameType::Settings | FrameType::Ping | FrameType::GoAway => {
                if header.stream_id != 0 {
                    return Err(FrameParseError::connection(
                        H2ErrorCode::ProtocolError,
                        FrameParseErrorKind::NonZeroStreamId {
                            frame_type: header.frame_type,
                            stream_id: header.stream_id,
                        },
                    ));
                }
            }
            FrameType::WindowUpdate => {}
        }

        match kind {
            FrameType::RstStream if header.length != 4 => Err(FrameParseError::connection(
                H2ErrorCode::FrameSizeError,
                FrameParseErrorKind::InvalidFrameSize {
                    frame_type: header.frame_type,
                    length: header.length,
                },
            )),
            FrameType::Settings => {
                if flags.is_ack() && header.length != 0 {
                    return Err(FrameParseError::connection(
                        H2ErrorCode::FrameSizeError,
                        FrameParseErrorKind::InvalidFrameSize {
                            frame_type: header.frame_type,
                            length: header.length,
                        },
                    ));
                }
                if !flags.is_ack() && !header.length.is_multiple_of(6) {
                    return Err(FrameParseError::connection(
                        H2ErrorCode::FrameSizeError,
                        FrameParseErrorKind::InvalidFrameSize {
                            frame_type: header.frame_type,
                            length: header.length,
                        },
                    ));
                }
                Ok(())
            }
            FrameType::Ping if header.length != 8 => Err(FrameParseError::connection(
                H2ErrorCode::FrameSizeError,
                FrameParseErrorKind::InvalidFrameSize {
                    frame_type: header.frame_type,
                    length: header.length,
                },
            )),
            FrameType::GoAway if header.length < 8 => Err(FrameParseError::connection(
                H2ErrorCode::FrameSizeError,
                FrameParseErrorKind::InvalidFrameSize {
                    frame_type: header.frame_type,
                    length: header.length,
                },
            )),
            FrameType::WindowUpdate if header.length != 4 => Err(FrameParseError::connection(
                H2ErrorCode::FrameSizeError,
                FrameParseErrorKind::InvalidFrameSize {
                    frame_type: header.frame_type,
                    length: header.length,
                },
            )),
            _ => Ok(()),
        }
    }

    fn finish_frame(
        &mut self,
        header: FrameHeader,
        payload: Piece,
    ) -> Result<Frame, FrameParseError> {
        self.reset_to_header();
        let parsed = parse_payload(header, payload, self.max_header_block_bytes);
        match parsed {
            Ok(frame) => {
                match &frame {
                    Frame::Headers {
                        stream_id,
                        end_headers,
                        header_block_fragment,
                        ..
                    }
                    | Frame::PushPromise {
                        stream_id,
                        end_headers,
                        header_block_fragment,
                        ..
                    } => {
                        if !*end_headers {
                            self.continuation = Some(ContinuationLock {
                                stream_id: *stream_id,
                                count: 0,
                                accumulated_bytes: header_block_fragment.len(),
                            });
                        }
                    }
                    Frame::Continuation {
                        end_headers: true, ..
                    } => {
                        self.continuation = None;
                    }
                    _ => {}
                }
                Ok(frame)
            }
            Err(err) => {
                if err.stream_id.is_none() {
                    self.state = ParserState::Failed(err);
                }
                Err(err)
            }
        }
    }
}

fn strip_padding(
    header: FrameHeader,
    payload: Piece,
    min_fixed_after_pad_len: usize,
) -> Result<(Option<u8>, Piece), FrameParseError> {
    if !header.frame_flags().is_padded() {
        if payload.len() < min_fixed_after_pad_len {
            return Err(FrameParseError::connection(
                H2ErrorCode::FrameSizeError,
                FrameParseErrorKind::InvalidFrameSize {
                    frame_type: header.frame_type,
                    length: header.length,
                },
            ));
        }
        return Ok((None, payload));
    }

    if payload.is_empty() {
        return Err(FrameParseError::connection(
            H2ErrorCode::ProtocolError,
            FrameParseErrorKind::PaddingTooLarge {
                pad_len: 0,
                available: 0,
            },
        ));
    }

    let pad_len = payload.as_slice()[0];
    let body_available = payload.len() - 1;
    if body_available < min_fixed_after_pad_len {
        return Err(FrameParseError::connection(
            H2ErrorCode::FrameSizeError,
            FrameParseErrorKind::InvalidFrameSize {
                frame_type: header.frame_type,
                length: header.length,
            },
        ));
    }
    let after_fixed = body_available - min_fixed_after_pad_len;
    if (pad_len as usize) > after_fixed {
        return Err(FrameParseError::connection(
            H2ErrorCode::ProtocolError,
            FrameParseErrorKind::PaddingTooLarge {
                pad_len,
                available: after_fixed,
            },
        ));
    }
    let end = payload.len() - (pad_len as usize);
    Ok((Some(pad_len), payload.slice(1..end)))
}

fn parse_payload(
    header: FrameHeader,
    payload: Piece,
    max_header_block_bytes: usize,
) -> Result<Frame, FrameParseError> {
    let flags = header.frame_flags();
    let Some(kind) = header.kind() else {
        return Ok(Frame::Unknown { header });
    };

    match kind {
        FrameType::Data => {
            let (pad_len, data) = strip_padding(header, payload, 0)?;
            Ok(Frame::Data {
                stream_id: header.stream_id,
                end_stream: flags.is_end_stream(),
                pad_len,
                payload: data,
            })
        }
        FrameType::Headers => {
            let fixed = if flags.is_priority() { 5 } else { 0 };
            let (_, mut inner) = strip_padding(header, payload, fixed)?;
            let priority = if flags.is_priority() {
                let raw_prio: [u8; 5] = inner.as_slice()[..5]
                    .try_into()
                    .expect("validated >= 5 bytes");
                let _ = inner.split_to(5);
                Some(PrioritySpec::decode(raw_prio))
            } else {
                None
            };
            if inner.len() > max_header_block_bytes {
                return Err(FrameParseError::connection(
                    H2ErrorCode::EnhanceYourCalm,
                    FrameParseErrorKind::HeaderBlockTooLarge {
                        size: inner.len(),
                        max: max_header_block_bytes,
                    },
                ));
            }
            Ok(Frame::Headers {
                stream_id: header.stream_id,
                end_stream: flags.is_end_stream(),
                end_headers: flags.is_end_headers(),
                priority,
                header_block_fragment: inner,
            })
        }
        FrameType::Priority => {
            let raw: [u8; 5] = payload.as_slice().try_into().map_err(|_| {
                FrameParseError::stream(
                    H2ErrorCode::FrameSizeError,
                    header.stream_id,
                    FrameParseErrorKind::InvalidFrameSize {
                        frame_type: header.frame_type,
                        length: header.length,
                    },
                )
            })?;
            Ok(Frame::Priority {
                stream_id: header.stream_id,
                spec: PrioritySpec::decode(raw),
            })
        }
        FrameType::RstStream => {
            let raw: [u8; 4] = payload.as_slice().try_into().expect("validated 4 bytes");
            Ok(Frame::RstStream {
                stream_id: header.stream_id,
                error_code: u32::from_be_bytes(raw),
            })
        }
        FrameType::Settings => {
            if flags.is_ack() {
                return Ok(Frame::Settings {
                    ack: true,
                    entries: Vec::new(),
                });
            }
            let bytes = payload.as_slice();
            let count = bytes.len() / 6;
            let mut entries = Vec::with_capacity(count);
            for chunk in bytes.as_chunks::<6>().0 {
                let id = u16::from_be_bytes([chunk[0], chunk[1]]);
                let value = u32::from_be_bytes([chunk[2], chunk[3], chunk[4], chunk[5]]);
                entries.push(Setting { id, value });
            }
            Ok(Frame::Settings {
                ack: false,
                entries,
            })
        }
        FrameType::PushPromise => {
            let (_, mut inner) = strip_padding(header, payload, 4)?;
            let raw_id: [u8; 4] = inner.as_slice()[..4]
                .try_into()
                .expect("validated >= 4 bytes");
            let _ = inner.split_to(4);
            let promised_stream_id = u32::from_be_bytes(raw_id) & MAX_STREAM_ID;
            if inner.len() > max_header_block_bytes {
                return Err(FrameParseError::connection(
                    H2ErrorCode::EnhanceYourCalm,
                    FrameParseErrorKind::HeaderBlockTooLarge {
                        size: inner.len(),
                        max: max_header_block_bytes,
                    },
                ));
            }
            Ok(Frame::PushPromise {
                stream_id: header.stream_id,
                end_headers: flags.is_end_headers(),
                promised_stream_id,
                header_block_fragment: inner,
            })
        }
        FrameType::Ping => {
            let opaque: [u8; 8] = payload.as_slice().try_into().expect("validated 8 bytes");
            Ok(Frame::Ping {
                ack: flags.is_ack(),
                opaque,
            })
        }
        FrameType::GoAway => {
            let bytes = payload.as_slice();
            let last_stream_id =
                u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) & MAX_STREAM_ID;
            let error_code = u32::from_be_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
            let debug_data = if bytes.len() > 8 {
                payload.slice(8..)
            } else {
                Piece::default()
            };
            Ok(Frame::GoAway {
                last_stream_id,
                error_code,
                debug_data,
            })
        }
        FrameType::WindowUpdate => {
            let raw: [u8; 4] = payload.as_slice().try_into().expect("validated 4 bytes");
            let increment = u32::from_be_bytes(raw) & MAX_STREAM_ID;
            Ok(Frame::WindowUpdate {
                stream_id: header.stream_id,
                increment,
            })
        }
        FrameType::Continuation => Ok(Frame::Continuation {
            stream_id: header.stream_id,
            end_headers: flags.is_end_headers(),
            header_block_fragment: payload,
        }),
    }
}

/// Refusal returned by [`FrameEncoder`] when a caller passes out-of-range frame parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameEncodeError {
    /// Stream identifier was `0` for a stream-scoped frame or exceeded `2^31 - 1`.
    InvalidStreamId(u32),
    /// Frame payload length exceeded the 24-bit maximum (`16_777_215`) or `max_frame_size`.
    PayloadTooLarge { length: usize, max: usize },
    /// `max_frame_size` argument was outside `16_384..=16_777_215`.
    InvalidMaxFrameSize(u32),
    /// `WINDOW_UPDATE` increment was `0` or exceeded `2^31 - 1`.
    InvalidWindowIncrement(u32),
}

impl fmt::Display for FrameEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidStreamId(id) => write!(f, "invalid HTTP/2 stream_id {id}"),
            Self::PayloadTooLarge { length, max } => {
                write!(f, "HTTP/2 frame payload length {length} exceeds max {max}")
            }
            Self::InvalidMaxFrameSize(v) => write!(
                f,
                "invalid HTTP/2 max_frame_size {v} (expected {DEFAULT_MAX_FRAME_SIZE}..={MAX_MAX_FRAME_SIZE})"
            ),
            Self::InvalidWindowIncrement(inc) => {
                write!(
                    f,
                    "invalid WINDOW_UPDATE increment {inc} (expected 1..={MAX_STREAM_ID})"
                )
            }
        }
    }
}

impl Error for FrameEncodeError {}

/// Zero-copy vectored HTTP/2 frame encoder.
///
/// Writes 9-byte headers and small control frame payloads into a reusable [`BytesMut`] scratch
/// slab and appends caller payload [`Piece`] / [`PieceChain`] segments directly to the output
/// [`PieceChain`] without copying payload bytes.
#[derive(Debug)]
pub struct FrameEncoder {
    scratch: BytesMut,
    scratch_chunk_size: usize,
}

impl Default for FrameEncoder {
    fn default() -> Self {
        Self::new()
    }
}

impl FrameEncoder {
    /// Default scratch slab size in bytes (512 B).
    pub const DEFAULT_SCRATCH_CAPACITY: usize = 512;

    /// Creates a new encoder with the default scratch buffer capacity.
    pub fn new() -> Self {
        Self::with_scratch_capacity(Self::DEFAULT_SCRATCH_CAPACITY)
    }

    /// Creates a new encoder with a caller-configured scratch slab capacity.
    pub fn with_scratch_capacity(capacity: usize) -> Self {
        let cap = capacity.max(64);
        Self {
            scratch: BytesMut::with_capacity(cap),
            scratch_chunk_size: cap,
        }
    }

    /// Appends the 24-byte client connection preface with zero allocation.
    #[inline]
    pub fn encode_preface(&mut self, out: &mut PieceChain) {
        out.push(Piece::from_static(CLIENT_PREFACE));
    }

    /// Appends a `SETTINGS` ACK frame with zero allocation.
    #[inline]
    pub fn encode_settings_ack(&mut self, out: &mut PieceChain) {
        out.push(Piece::from_static(SETTINGS_ACK_BYTES));
    }

    /// Encodes a `DATA` frame around a [`PieceChain`] payload without copying payload bytes.
    pub fn encode_data(
        &mut self,
        stream_id: u32,
        payload: PieceChain,
        end_stream: bool,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        validate_nonzero_stream_id(stream_id)?;
        let len = payload.len_bytes();
        if len > MAX_MAX_FRAME_SIZE as usize {
            return Err(FrameEncodeError::PayloadTooLarge {
                length: len,
                max: MAX_MAX_FRAME_SIZE as usize,
            });
        }
        let header = FrameHeader {
            length: len as u32,
            frame_type: FrameType::Data as u8,
            flags: if end_stream {
                FrameFlags::END_STREAM
            } else {
                FrameFlags::EMPTY
            },
            stream_id,
        };
        self.push_header(header, out);
        out.push_chain(payload);
        Ok(())
    }

    /// Encodes a `DATA` frame around a single [`Piece`] payload without copying payload bytes.
    pub fn encode_data_piece(
        &mut self,
        stream_id: u32,
        payload: Piece,
        end_stream: bool,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        self.encode_data(stream_id, PieceChain::single(payload), end_stream, out)
    }

    /// Encodes a complete HPACK `header_block` as a `HEADERS` frame followed by zero or more
    /// `CONTINUATION` frames of at most `max_frame_size` bytes each, without copying
    /// `header_block` bytes.
    pub fn encode_headers(
        &mut self,
        stream_id: u32,
        mut header_block: Piece,
        end_stream: bool,
        max_frame_size: u32,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        validate_nonzero_stream_id(stream_id)?;
        if !(DEFAULT_MAX_FRAME_SIZE..=MAX_MAX_FRAME_SIZE).contains(&max_frame_size) {
            return Err(FrameEncodeError::InvalidMaxFrameSize(max_frame_size));
        }
        let limit = max_frame_size as usize;
        let first_len = header_block.len().min(limit);
        let first_chunk = header_block.split_to(first_len);
        let is_last = header_block.is_empty();
        let mut flags = FrameFlags::EMPTY;
        if end_stream {
            flags |= FrameFlags::END_STREAM;
        }
        if is_last {
            flags |= FrameFlags::END_HEADERS;
        }
        self.push_header(
            FrameHeader {
                length: first_chunk.len() as u32,
                frame_type: FrameType::Headers as u8,
                flags,
                stream_id,
            },
            out,
        );
        out.push(first_chunk);

        while !header_block.is_empty() {
            let chunk_len = header_block.len().min(limit);
            let chunk = header_block.split_to(chunk_len);
            let end_headers = header_block.is_empty();
            self.push_header(
                FrameHeader {
                    length: chunk.len() as u32,
                    frame_type: FrameType::Continuation as u8,
                    flags: if end_headers {
                        FrameFlags::END_HEADERS
                    } else {
                        FrameFlags::EMPTY
                    },
                    stream_id,
                },
                out,
            );
            out.push(chunk);
        }
        Ok(())
    }

    /// Encodes a single `CONTINUATION` frame without copying `fragment`.
    pub fn encode_continuation(
        &mut self,
        stream_id: u32,
        fragment: Piece,
        end_headers: bool,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        validate_nonzero_stream_id(stream_id)?;
        if fragment.len() > MAX_MAX_FRAME_SIZE as usize {
            return Err(FrameEncodeError::PayloadTooLarge {
                length: fragment.len(),
                max: MAX_MAX_FRAME_SIZE as usize,
            });
        }
        self.push_header(
            FrameHeader {
                length: fragment.len() as u32,
                frame_type: FrameType::Continuation as u8,
                flags: if end_headers {
                    FrameFlags::END_HEADERS
                } else {
                    FrameFlags::EMPTY
                },
                stream_id,
            },
            out,
        );
        out.push(fragment);
        Ok(())
    }

    /// Encodes a `PRIORITY` frame.
    pub fn encode_priority(
        &mut self,
        stream_id: u32,
        spec: PrioritySpec,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        validate_nonzero_stream_id(stream_id)?;
        let total = FRAME_HEADER_LEN + 5;
        self.ensure_scratch(total);
        self.scratch.put_slice(
            &FrameHeader {
                length: 5,
                frame_type: FrameType::Priority as u8,
                flags: FrameFlags::EMPTY,
                stream_id,
            }
            .encode(),
        );
        self.scratch.put_slice(&spec.encode());
        out.push(BufferPool::carve_piece(&mut self.scratch, total));
        Ok(())
    }

    /// Encodes a `RST_STREAM` frame.
    pub fn encode_rst_stream(
        &mut self,
        stream_id: u32,
        error_code: u32,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        validate_nonzero_stream_id(stream_id)?;
        let total = FRAME_HEADER_LEN + 4;
        self.ensure_scratch(total);
        self.scratch.put_slice(
            &FrameHeader {
                length: 4,
                frame_type: FrameType::RstStream as u8,
                flags: FrameFlags::EMPTY,
                stream_id,
            }
            .encode(),
        );
        self.scratch.put_u32(error_code);
        out.push(BufferPool::carve_piece(&mut self.scratch, total));
        Ok(())
    }

    /// Encodes a non-ACK `SETTINGS` frame carrying `settings`.
    pub fn encode_settings(
        &mut self,
        settings: &[Setting],
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        let payload_len =
            settings
                .len()
                .checked_mul(6)
                .ok_or(FrameEncodeError::PayloadTooLarge {
                    length: usize::MAX,
                    max: MAX_MAX_FRAME_SIZE as usize,
                })?;
        if payload_len > MAX_MAX_FRAME_SIZE as usize {
            return Err(FrameEncodeError::PayloadTooLarge {
                length: payload_len,
                max: MAX_MAX_FRAME_SIZE as usize,
            });
        }
        let total = FRAME_HEADER_LEN + payload_len;
        self.ensure_scratch(total);
        self.scratch.put_slice(
            &FrameHeader {
                length: payload_len as u32,
                frame_type: FrameType::Settings as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 0,
            }
            .encode(),
        );
        for setting in settings {
            self.scratch.put_u16(setting.id);
            self.scratch.put_u32(setting.value);
        }
        out.push(BufferPool::carve_piece(&mut self.scratch, total));
        Ok(())
    }

    /// Encodes a `PUSH_PROMISE` frame (primarily for interoperability testing).
    pub fn encode_push_promise(
        &mut self,
        stream_id: u32,
        promised_stream_id: u32,
        fragment: Piece,
        end_headers: bool,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        validate_nonzero_stream_id(stream_id)?;
        validate_nonzero_stream_id(promised_stream_id)?;
        let payload_len = 4usize.saturating_add(fragment.len());
        if payload_len > MAX_MAX_FRAME_SIZE as usize {
            return Err(FrameEncodeError::PayloadTooLarge {
                length: payload_len,
                max: MAX_MAX_FRAME_SIZE as usize,
            });
        }
        let header_and_id = FRAME_HEADER_LEN + 4;
        self.ensure_scratch(header_and_id);
        self.scratch.put_slice(
            &FrameHeader {
                length: payload_len as u32,
                frame_type: FrameType::PushPromise as u8,
                flags: if end_headers {
                    FrameFlags::END_HEADERS
                } else {
                    FrameFlags::EMPTY
                },
                stream_id,
            }
            .encode(),
        );
        self.scratch.put_u32(promised_stream_id & MAX_STREAM_ID);
        out.push(BufferPool::carve_piece(&mut self.scratch, header_and_id));
        out.push(fragment);
        Ok(())
    }

    /// Encodes a `PING` or `PING ACK` frame.
    pub fn encode_ping(&mut self, ack: bool, opaque: [u8; 8], out: &mut PieceChain) {
        let total = FRAME_HEADER_LEN + 8;
        self.ensure_scratch(total);
        self.scratch.put_slice(
            &FrameHeader {
                length: 8,
                frame_type: FrameType::Ping as u8,
                flags: if ack {
                    FrameFlags::ACK
                } else {
                    FrameFlags::EMPTY
                },
                stream_id: 0,
            }
            .encode(),
        );
        self.scratch.put_slice(&opaque);
        out.push(BufferPool::carve_piece(&mut self.scratch, total));
    }

    /// Encodes a `GOAWAY` frame, appending `debug_data` zero-copy.
    pub fn encode_goaway(
        &mut self,
        last_stream_id: u32,
        error_code: u32,
        debug_data: Piece,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        if last_stream_id > MAX_STREAM_ID {
            return Err(FrameEncodeError::InvalidStreamId(last_stream_id));
        }
        let payload_len = 8usize.saturating_add(debug_data.len());
        if payload_len > MAX_MAX_FRAME_SIZE as usize {
            return Err(FrameEncodeError::PayloadTooLarge {
                length: payload_len,
                max: MAX_MAX_FRAME_SIZE as usize,
            });
        }
        let fixed = FRAME_HEADER_LEN + 8;
        self.ensure_scratch(fixed);
        self.scratch.put_slice(
            &FrameHeader {
                length: payload_len as u32,
                frame_type: FrameType::GoAway as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 0,
            }
            .encode(),
        );
        self.scratch.put_u32(last_stream_id & MAX_STREAM_ID);
        self.scratch.put_u32(error_code);
        out.push(BufferPool::carve_piece(&mut self.scratch, fixed));
        out.push(debug_data);
        Ok(())
    }

    /// Encodes a `WINDOW_UPDATE` frame for connection (`stream_id == 0`) or a stream.
    pub fn encode_window_update(
        &mut self,
        stream_id: u32,
        increment: u32,
        out: &mut PieceChain,
    ) -> Result<(), FrameEncodeError> {
        if stream_id > MAX_STREAM_ID {
            return Err(FrameEncodeError::InvalidStreamId(stream_id));
        }
        if increment == 0 || increment > MAX_STREAM_ID {
            return Err(FrameEncodeError::InvalidWindowIncrement(increment));
        }
        let total = FRAME_HEADER_LEN + 4;
        self.ensure_scratch(total);
        self.scratch.put_slice(
            &FrameHeader {
                length: 4,
                frame_type: FrameType::WindowUpdate as u8,
                flags: FrameFlags::EMPTY,
                stream_id,
            }
            .encode(),
        );
        self.scratch.put_u32(increment);
        out.push(BufferPool::carve_piece(&mut self.scratch, total));
        Ok(())
    }

    #[inline]
    fn ensure_scratch(&mut self, needed: usize) {
        if self.scratch.is_empty() && self.scratch.capacity() < self.scratch_chunk_size {
            let _ = self.scratch.try_reclaim(self.scratch_chunk_size);
        }
        if self.scratch.capacity() < needed {
            let _ = self.scratch.try_reclaim(needed);
            if self.scratch.capacity() < needed {
                let target = needed.max(self.scratch_chunk_size);
                self.scratch = BytesMut::with_capacity(target);
            }
        }
    }

    #[inline]
    fn push_header(&mut self, header: FrameHeader, out: &mut PieceChain) {
        self.ensure_scratch(FRAME_HEADER_LEN);
        self.scratch.put_slice(&header.encode());
        out.push(BufferPool::carve_piece(&mut self.scratch, FRAME_HEADER_LEN));
    }
}

#[inline]
const fn validate_nonzero_stream_id(stream_id: u32) -> Result<(), FrameEncodeError> {
    if stream_id == 0 || stream_id > MAX_STREAM_ID {
        return Err(FrameEncodeError::InvalidStreamId(stream_id));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::error::ProtocolError;
    use crate::piece::{Piece, PieceChain};

    use super::{
        CLIENT_PREFACE, DEFAULT_MAX_FRAME_SIZE, FRAME_HEADER_LEN, Frame, FrameConfigError,
        FrameEncodeError, FrameEncoder, FrameFlags, FrameHeader, FrameParseError,
        FrameParseErrorKind, FrameParser, FrameParserConfig, FrameType, H2ErrorCode,
        MAX_MAX_FRAME_SIZE, MAX_STREAM_ID, PrioritySpec, Setting, SettingId,
    };

    fn collect_chain(chain: &PieceChain) -> Vec<u8> {
        let mut out = Vec::with_capacity(chain.len_bytes());
        for seg in chain.iter() {
            out.extend_from_slice(seg.as_slice());
        }
        out
    }

    fn parse_with_chunk_size(
        wire: &[u8],
        config: FrameParserConfig,
        chunk_size: usize,
    ) -> (Vec<Frame>, Option<(FrameParseError, u64)>) {
        let mut parser = FrameParser::new(config).expect("valid config");
        let mut frames = Vec::new();
        let step = if chunk_size == 0 {
            wire.len().max(1)
        } else {
            chunk_size
        };
        for chunk in wire.chunks(step) {
            parser.push(Piece::from(chunk.to_vec()));
            loop {
                match parser.next_frame() {
                    Ok(Some(f)) => frames.push(f),
                    Ok(None) => break,
                    Err(e) => {
                        let offset = parser.bytes_consumed();
                        if e.stream_id.is_none() {
                            return (frames, Some((e, offset)));
                        }
                        return (frames, Some((e, offset)));
                    }
                }
            }
        }
        (frames, None)
    }

    #[test]
    fn frame_type_error_code_and_setting_id_discriminants_round_trip() {
        for raw in 0u8..=9 {
            let ft = FrameType::from_u8(raw).expect("valid frame type");
            assert_eq!(ft as u8, raw);
        }
        assert_eq!(FrameType::from_u8(10), None);
        assert_eq!(FrameType::from_u8(0xff), None);

        for raw in 0u32..=0xd {
            let ec = H2ErrorCode::from_u32(raw).expect("valid H2 error code");
            assert_eq!(ec as u32, raw);
            let pe = ec.to_protocol_error();
            assert_eq!(pe.h2_code(), raw);
            assert_eq!(H2ErrorCode::from_protocol_error(pe), ec);
        }
        assert_eq!(H2ErrorCode::from_u32(0xe), None);
        assert_eq!(
            H2ErrorCode::from_protocol_error(ProtocolError::MessageError),
            H2ErrorCode::ProtocolError
        );

        for raw in 1u16..=6 {
            let sid = SettingId::from_u16(raw).expect("valid setting id");
            assert_eq!(sid as u16, raw);
        }
        assert_eq!(SettingId::from_u16(0), None);
        assert_eq!(SettingId::from_u16(7), None);
    }

    #[test]
    fn client_preface_and_header_reserved_msb_masking() {
        assert_eq!(CLIENT_PREFACE.len(), 24);
        assert_eq!(CLIENT_PREFACE, b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n");

        // Reserved MSB set in wire stream_id must be masked off on decode.
        let raw = [0x00, 0x00, 0x05, 0x00, 0x01, 0x80, 0x00, 0x00, 0x03];
        let hdr = FrameHeader::decode(raw);
        assert_eq!(hdr.length, 5);
        assert_eq!(hdr.frame_type, FrameType::Data as u8);
        assert_eq!(hdr.flags, FrameFlags::END_STREAM);
        assert_eq!(hdr.stream_id, 3);
        let reencoded = hdr.encode();
        assert_eq!(reencoded[5] & 0x80, 0);
        assert_eq!(FrameHeader::decode(reencoded), hdr);
    }

    #[test]
    fn config_validation_rejects_out_of_range_bounds() {
        assert_eq!(
            FrameParser::new(FrameParserConfig {
                local_max_frame_size: DEFAULT_MAX_FRAME_SIZE - 1,
                ..FrameParserConfig::default()
            })
            .unwrap_err(),
            FrameConfigError::InvalidMaxFrameSize(DEFAULT_MAX_FRAME_SIZE - 1)
        );
        assert_eq!(
            FrameParser::new(FrameParserConfig {
                local_max_frame_size: MAX_MAX_FRAME_SIZE + 1,
                ..FrameParserConfig::default()
            })
            .unwrap_err(),
            FrameConfigError::InvalidMaxFrameSize(MAX_MAX_FRAME_SIZE + 1)
        );
        assert_eq!(
            FrameParser::new(FrameParserConfig {
                max_header_block_bytes: 0,
                ..FrameParserConfig::default()
            })
            .unwrap_err(),
            FrameConfigError::ZeroMaxHeaderBlockBytes
        );
    }

    #[test]
    fn encoder_and_parser_round_trip_all_frame_types_split_invariant() {
        let mut enc = FrameEncoder::new();
        let mut chain = PieceChain::empty();

        enc.encode_settings(
            &[
                Setting::known(SettingId::HeaderTableSize, 4096),
                Setting::known(SettingId::EnablePush, 0),
                Setting {
                    id: 0x00ff,
                    value: 42,
                },
            ],
            &mut chain,
        )
        .unwrap();
        enc.encode_settings_ack(&mut chain);
        enc.encode_headers(
            1,
            Piece::from_static(b"header-block-bytes"),
            false,
            DEFAULT_MAX_FRAME_SIZE,
            &mut chain,
        )
        .unwrap();
        let mut data_payload = PieceChain::empty();
        data_payload.push(Piece::from_static(b"hello "));
        data_payload.push(Piece::from_static(b"world"));
        enc.encode_data(1, data_payload, true, &mut chain).unwrap();
        enc.encode_priority(
            1,
            PrioritySpec {
                exclusive: true,
                stream_dependency: 0,
                weight: 15,
            },
            &mut chain,
        )
        .unwrap();
        enc.encode_ping(false, *b"12345678", &mut chain);
        enc.encode_ping(true, *b"abcdefgh", &mut chain);
        enc.encode_window_update(0, 65_535, &mut chain).unwrap();
        enc.encode_window_update(1, 32_768, &mut chain).unwrap();
        enc.encode_rst_stream(3, H2ErrorCode::Cancel as u32, &mut chain)
            .unwrap();
        enc.encode_goaway(
            7,
            H2ErrorCode::NoError as u32,
            Piece::from_static(b"bye"),
            &mut chain,
        )
        .unwrap();
        enc.encode_push_promise(1, 2, Piece::from_static(b"pp-frag"), true, &mut chain)
            .unwrap();

        let mut wire = collect_chain(&chain);
        // Append an unknown extension frame (type 0xfe, 5 bytes payload) that must be skipped.
        wire.extend_from_slice(
            &FrameHeader {
                length: 5,
                frame_type: 0xfe,
                flags: 0x0,
                stream_id: 0,
            }
            .encode(),
        );
        wire.extend_from_slice(b"ext!!");

        let cfg = FrameParserConfig::default();
        let (expected, err) = parse_with_chunk_size(&wire, cfg, 0);
        assert_eq!(err, None);
        assert_eq!(expected.len(), 13);
        assert!(matches!(expected[12], Frame::Unknown { .. }));

        for chunk_size in [1, 7, 31, 127] {
            let (actual, chunk_err) = parse_with_chunk_size(&wire, cfg, chunk_size);
            assert_eq!(chunk_err, None, "chunk_size={chunk_size}");
            assert_eq!(actual, expected, "chunk_size={chunk_size}");
        }
    }

    #[test]
    fn padded_data_and_padded_priority_headers_parse_split_invariant() {
        let mut wire = Vec::new();
        // PADDED DATA: pad_len=3, payload="abc", 3 bytes padding.
        wire.extend_from_slice(
            &FrameHeader {
                length: 7,
                frame_type: FrameType::Data as u8,
                flags: FrameFlags::PADDED | FrameFlags::END_STREAM,
                stream_id: 5,
            }
            .encode(),
        );
        wire.push(3);
        wire.extend_from_slice(b"abc");
        wire.extend_from_slice(&[0, 0, 0]);

        // PADDED + PRIORITY HEADERS: pad_len=2, 5-byte priority, fragment="hdr", 2 bytes padding.
        let prio = PrioritySpec {
            exclusive: false,
            stream_dependency: 1,
            weight: 200,
        };
        wire.extend_from_slice(
            &FrameHeader {
                length: 1 + 5 + 3 + 2,
                frame_type: FrameType::Headers as u8,
                flags: FrameFlags::PADDED | FrameFlags::PRIORITY | FrameFlags::END_HEADERS,
                stream_id: 7,
            }
            .encode(),
        );
        wire.push(2);
        wire.extend_from_slice(&prio.encode());
        wire.extend_from_slice(b"hdr");
        wire.extend_from_slice(&[0, 0]);

        let cfg = FrameParserConfig::default();
        let (expected, err) = parse_with_chunk_size(&wire, cfg, 0);
        assert_eq!(err, None);
        assert_eq!(expected.len(), 2);
        assert_eq!(expected[0].data_padding_bytes(), 4);
        assert_eq!(expected[0].data_flow_controlled_len(), 7);
        assert_eq!(
            expected[0],
            Frame::Data {
                stream_id: 5,
                end_stream: true,
                pad_len: Some(3),
                payload: Piece::from_static(b"abc"),
            }
        );
        assert_eq!(
            expected[1],
            Frame::Headers {
                stream_id: 7,
                end_stream: false,
                end_headers: true,
                priority: Some(prio),
                header_block_fragment: Piece::from_static(b"hdr"),
            }
        );

        for chunk_size in [1, 7, 31, 127] {
            let (actual, chunk_err) = parse_with_chunk_size(&wire, cfg, chunk_size);
            assert_eq!(chunk_err, None);
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn continuation_modal_lock_refuses_interleaving_mismatch_and_flood_split_invariant() {
        // 1. Interleaved PING inside CONTINUATION -> ProtocolError at exact byte offset.
        let mut wire = Vec::new();
        wire.extend_from_slice(
            &FrameHeader {
                length: 2,
                frame_type: FrameType::Headers as u8,
                flags: FrameFlags::EMPTY, // !END_HEADERS
                stream_id: 1,
            }
            .encode(),
        );
        wire.extend_from_slice(b"ab");
        wire.extend_from_slice(
            &FrameHeader {
                length: 8,
                frame_type: FrameType::Ping as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 0,
            }
            .encode(),
        );
        wire.extend_from_slice(&[0u8; 8]);

        let cfg = FrameParserConfig::default();
        let (base_frames, base_err) = parse_with_chunk_size(&wire, cfg, 0);
        assert_eq!(base_frames.len(), 1);
        let (err, offset) = base_err.expect("must reject interleaved PING");
        assert_eq!(err.code, H2ErrorCode::ProtocolError);
        assert_eq!(
            err.kind,
            FrameParseErrorKind::ContinuationExpected {
                expected_stream_id: 1,
                got_type: FrameType::Ping as u8,
            }
        );
        assert_eq!(offset, (FRAME_HEADER_LEN + 2 + FRAME_HEADER_LEN) as u64);

        for chunk_size in [1, 7, 31, 127] {
            let (f, e) = parse_with_chunk_size(&wire, cfg, chunk_size);
            assert_eq!(f, base_frames);
            assert_eq!(e, Some((err, offset)));
        }

        // 2. Interleaved unknown extension frame inside CONTINUATION -> ProtocolError.
        let mut ext_wire = Vec::new();
        ext_wire.extend_from_slice(
            &FrameHeader {
                length: 1,
                frame_type: FrameType::Headers as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 1,
            }
            .encode(),
        );
        ext_wire.push(b'a');
        ext_wire.extend_from_slice(
            &FrameHeader {
                length: 0,
                frame_type: 0xfe,
                flags: FrameFlags::EMPTY,
                stream_id: 0,
            }
            .encode(),
        );
        let (_, ext_err) = parse_with_chunk_size(&ext_wire, cfg, 1);
        assert_eq!(ext_err.unwrap().0.code, H2ErrorCode::ProtocolError);

        // 3. Mismatched stream_id on CONTINUATION -> ProtocolError.
        let mut mis_wire = Vec::new();
        mis_wire.extend_from_slice(
            &FrameHeader {
                length: 1,
                frame_type: FrameType::Headers as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 1,
            }
            .encode(),
        );
        mis_wire.push(b'a');
        mis_wire.extend_from_slice(
            &FrameHeader {
                length: 1,
                frame_type: FrameType::Continuation as u8,
                flags: FrameFlags::END_HEADERS,
                stream_id: 3,
            }
            .encode(),
        );
        mis_wire.push(b'b');
        let (_, mis_err) = parse_with_chunk_size(&mis_wire, cfg, 1);
        assert_eq!(
            mis_err.unwrap().0.kind,
            FrameParseErrorKind::ContinuationStreamMismatch {
                expected: 1,
                got: 3,
            }
        );

        // 4. Exceeding max_continuation_frames -> EnhanceYourCalm.
        let small_cfg = FrameParserConfig {
            max_continuation_frames: 2,
            ..FrameParserConfig::default()
        };
        let mut flood_wire = Vec::new();
        flood_wire.extend_from_slice(
            &FrameHeader {
                length: 1,
                frame_type: FrameType::Headers as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 1,
            }
            .encode(),
        );
        flood_wire.push(b'a');
        for _ in 0..3 {
            flood_wire.extend_from_slice(
                &FrameHeader {
                    length: 1,
                    frame_type: FrameType::Continuation as u8,
                    flags: FrameFlags::EMPTY,
                    stream_id: 1,
                }
                .encode(),
            );
            flood_wire.push(b'b');
        }
        let (_, base_flood) = parse_with_chunk_size(&flood_wire, small_cfg, 0);
        let (flood_err, flood_off) = base_flood.expect("must reject 3rd continuation");
        assert_eq!(flood_err.code, H2ErrorCode::EnhanceYourCalm);
        assert_eq!(
            flood_err.kind,
            FrameParseErrorKind::TooManyContinuations { count: 3, max: 2 }
        );
        for chunk_size in [1, 7, 31, 127] {
            let (_, e) = parse_with_chunk_size(&flood_wire, small_cfg, chunk_size);
            assert_eq!(e, Some((flood_err, flood_off)));
        }
    }

    #[test]
    fn oversize_frame_rejected_at_byte_nine_across_all_splits() {
        let mut wire = Vec::new();
        wire.extend_from_slice(
            &FrameHeader {
                length: DEFAULT_MAX_FRAME_SIZE + 1,
                frame_type: FrameType::Data as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 1,
            }
            .encode(),
        );
        wire.extend_from_slice(&[0u8; 32]);

        let cfg = FrameParserConfig::default();
        for chunk_size in [0, 1, 7, 31] {
            let (frames, err) = parse_with_chunk_size(&wire, cfg, chunk_size);
            assert!(frames.is_empty());
            let (e, offset) = err.expect("oversize frame must fail");
            assert_eq!(e.code, H2ErrorCode::FrameSizeError);
            assert_eq!(offset, FRAME_HEADER_LEN as u64);
        }
    }

    #[test]
    fn encoder_splits_large_header_block_into_headers_plus_continuations() {
        let block = Piece::from(vec![0xab; DEFAULT_MAX_FRAME_SIZE as usize * 2 + 100]);
        let mut enc = FrameEncoder::new();
        let mut chain = PieceChain::empty();
        enc.encode_headers(5, block.clone(), true, DEFAULT_MAX_FRAME_SIZE, &mut chain)
            .unwrap();
        let wire = collect_chain(&chain);
        let (frames, err) = parse_with_chunk_size(&wire, FrameParserConfig::default(), 127);
        assert_eq!(err, None);
        assert_eq!(frames.len(), 3);
        let mut reassembled = Vec::new();
        match &frames[0] {
            Frame::Headers {
                stream_id,
                end_stream,
                end_headers,
                header_block_fragment,
                ..
            } => {
                assert_eq!(*stream_id, 5);
                assert!(*end_stream);
                assert!(!*end_headers);
                reassembled.extend_from_slice(header_block_fragment.as_slice());
            }
            other => panic!("expected Headers, got {other:?}"),
        }
        match &frames[1] {
            Frame::Continuation {
                stream_id,
                end_headers,
                header_block_fragment,
            } => {
                assert_eq!(*stream_id, 5);
                assert!(!*end_headers);
                reassembled.extend_from_slice(header_block_fragment.as_slice());
            }
            other => panic!("expected Continuation, got {other:?}"),
        }
        match &frames[2] {
            Frame::Continuation {
                stream_id,
                end_headers,
                header_block_fragment,
            } => {
                assert_eq!(*stream_id, 5);
                assert!(*end_headers);
                reassembled.extend_from_slice(header_block_fragment.as_slice());
            }
            other => panic!("expected final Continuation, got {other:?}"),
        }
        assert_eq!(reassembled, block.as_slice());
    }

    #[test]
    fn encoder_validates_invalid_arguments_without_mutating_output() {
        let mut enc = FrameEncoder::new();
        let mut out = PieceChain::empty();
        assert_eq!(
            enc.encode_data(0, PieceChain::empty(), false, &mut out),
            Err(FrameEncodeError::InvalidStreamId(0))
        );
        assert_eq!(
            enc.encode_window_update(0, 0, &mut out),
            Err(FrameEncodeError::InvalidWindowIncrement(0))
        );
        assert_eq!(
            enc.encode_window_update(0, MAX_STREAM_ID + 1, &mut out),
            Err(FrameEncodeError::InvalidWindowIncrement(MAX_STREAM_ID + 1))
        );
        assert!(out.is_empty());
    }

    #[test]
    fn encoder_appends_payload_pieces_zero_copy() {
        let payload = Piece::from(vec![0x5a; 256]);
        let orig_ptr = payload.as_slice().as_ptr();
        let mut enc = FrameEncoder::new();
        let mut out = PieceChain::empty();
        enc.encode_data_piece(1, payload, true, &mut out).unwrap();
        assert_eq!(out.segment_count(), 2);
        let segs: Vec<&Piece> = out.iter().collect();
        assert_eq!(segs[0].len(), FRAME_HEADER_LEN);
        assert_eq!(segs[1].as_slice().as_ptr(), orig_ptr);
    }

    #[test]
    fn header_block_size_limit_and_frame_validation_errors_are_split_invariant() {
        // Accumulated CONTINUATION bytes exceeding max_header_block_bytes -> EnhanceYourCalm.
        let cfg = FrameParserConfig {
            max_header_block_bytes: 10,
            ..FrameParserConfig::default()
        };
        let mut wire = Vec::new();
        wire.extend_from_slice(
            &FrameHeader {
                length: 6,
                frame_type: FrameType::Headers as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 1,
            }
            .encode(),
        );
        wire.extend_from_slice(b"123456");
        wire.extend_from_slice(
            &FrameHeader {
                length: 5,
                frame_type: FrameType::Continuation as u8,
                flags: FrameFlags::END_HEADERS,
                stream_id: 1,
            }
            .encode(),
        );
        wire.extend_from_slice(b"78901");

        let (_, base) = parse_with_chunk_size(&wire, cfg, 0);
        let (err, offset) = base.expect("must reject header block > 10 bytes");
        assert_eq!(err.code, H2ErrorCode::EnhanceYourCalm);
        assert_eq!(
            err.kind,
            FrameParseErrorKind::HeaderBlockTooLarge { size: 11, max: 10 }
        );
        for chunk in [1, 7, 31] {
            let (_, e) = parse_with_chunk_size(&wire, cfg, chunk);
            assert_eq!(e, Some((err, offset)));
        }

        // Unexpected CONTINUATION when idle -> ProtocolError.
        let unexp = FrameHeader {
            length: 0,
            frame_type: FrameType::Continuation as u8,
            flags: FrameFlags::END_HEADERS,
            stream_id: 1,
        }
        .encode();
        let (_, e) = parse_with_chunk_size(&unexp, FrameParserConfig::default(), 1);
        assert_eq!(e.unwrap().0.code, H2ErrorCode::ProtocolError);

        // SETTINGS ACK with non-zero length -> FrameSizeError.
        let mut bad_ack = FrameHeader {
            length: 6,
            frame_type: FrameType::Settings as u8,
            flags: FrameFlags::ACK,
            stream_id: 0,
        }
        .encode()
        .to_vec();
        bad_ack.extend_from_slice(&[0u8; 6]);
        let (_, e) = parse_with_chunk_size(&bad_ack, FrameParserConfig::default(), 1);
        assert_eq!(e.unwrap().0.code, H2ErrorCode::FrameSizeError);

        // DATA padding exceeding available bytes -> ProtocolError.
        let mut bad_pad = FrameHeader {
            length: 3,
            frame_type: FrameType::Data as u8,
            flags: FrameFlags::PADDED,
            stream_id: 1,
        }
        .encode()
        .to_vec();
        bad_pad.extend_from_slice(&[5, b'a', b'b']);
        let (_, e) = parse_with_chunk_size(&bad_pad, FrameParserConfig::default(), 1);
        assert_eq!(e.unwrap().0.code, H2ErrorCode::ProtocolError);

        // PRIORITY with length != 5 produces stream-scoped FrameSizeError and stays synchronized.
        let mut prio_then_ping = Vec::new();
        prio_then_ping.extend_from_slice(
            &FrameHeader {
                length: 3,
                frame_type: FrameType::Priority as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 9,
            }
            .encode(),
        );
        prio_then_ping.extend_from_slice(&[1, 2, 3]);
        prio_then_ping.extend_from_slice(
            &FrameHeader {
                length: 8,
                frame_type: FrameType::Ping as u8,
                flags: FrameFlags::EMPTY,
                stream_id: 0,
            }
            .encode(),
        );
        prio_then_ping.extend_from_slice(b"12345678");

        let mut parser = FrameParser::new(FrameParserConfig::default()).unwrap();
        parser.push(Piece::from(prio_then_ping));
        let first_err = parser.next_frame().unwrap_err();
        assert_eq!(first_err.code, H2ErrorCode::FrameSizeError);
        assert_eq!(first_err.stream_id, Some(9));
        let second = parser
            .next_frame()
            .unwrap()
            .expect("ping after bad priority");
        assert_eq!(
            second,
            Frame::Ping {
                ack: false,
                opaque: *b"12345678",
            }
        );
    }
}
